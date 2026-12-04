import Noon.Select

/-
Policy rules and their general row-at-a-time meaning, as the test oracle
(`src/emit/oracle.rs`) decides them: rule conditions are two-valued
expressions evaluated one row at a time, `allow` and `forbid` combine with
`forbid` dominating, `for: Viewer` rules do not apply to a public request,
and a scoped entity first asks its scope. The schema facts the database
enforces are stated as hypotheses on a database.
-/
namespace Noon

/-- The signed-in user's id, or `none` for a public request. -/
abbrev Viewer := Option Bytes

/-- The viewer id as a statement bind: `NULL` for a public request. -/
def Viewer.bind : Viewer → Val
  | none => .null
  | some s => .text s

inductive Action where
  | read | insert | update | delete
  deriving DecidableEq, Repr

inductive Effect where
  | allow | forbid
  deriving DecidableEq, Repr

inductive Audience where
  | viewer | pub
  deriving DecidableEq, Repr

/-- A Noon scalar expression inside a rule condition. Variables are the
    rows in scope (rule row, predicate parameters, `.any?` rows),
    outermost first. -/
inductive NT where
  | col (v : Nat) (c : Col)
  | viewerId
  | lit (x : Val)
  deriving DecidableEq, Repr

/-- A predicate argument: a row in scope, or a row known only by its id. -/
inductive NArg where
  | row (v : Nat)
  | idOf (t : NT)
  deriving DecidableEq, Repr

/-- A Noon rule condition. -/
inductive NE where
  | tt
  | ff
  | eq (a b : NT)
  | ne (a b : NT)
  | and (a b : NE)
  | or (a b : NE)
  | not (a : NE)
  /-- `row.has?(Tag)`: `a` is the row's id. -/
  | has (tag : Table) (a : NT)
  /-- `T.all.where do |r| c end.any?`: binds the next variable. -/
  | any (t : Table) (c : NE)
  /-- A call to a non-recursive predicate: the body sees only its arguments. -/
  | call (args : List NArg) (body : NE)
  deriving Repr

def NT.eval (rows : List Row) (v : Viewer) : NT → Val
  | .col x c => (rows.getD x []).col c
  | .viewerId => v.bind
  | .lit x => x

def NArg.eval (rows : List Row) (v : Viewer) : NArg → Row
  | .row x => rows.getD x []
  | .idOf t => [t.eval rows v]

/-- Row-at-a-time evaluation with Noon's two-valued `==`. -/
def NE.eval (db : DB) (v : Viewer) : NE → List Row → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq a b, rows => a.eval rows v = b.eval rows v
  | .ne a b, rows => a.eval rows v ≠ b.eval rows v
  | .and a b, rows => a.eval db v rows && b.eval db v rows
  | .or a b, rows => a.eval db v rows || b.eval db v rows
  | .not a, rows => !a.eval db v rows
  | .has tag a, rows => (db tag).any (fun r => (Val.eq3 (r.col 0) (a.eval rows v)).isTrue)
  | .any t c, rows => (db t).any (fun r => c.eval db v (rows ++ [r]))
  | .call args body, rows => body.eval db v (args.map (·.eval rows v))

structure Rule where
  effect : Effect
  actions : List Action
  audience : Audience
  /-- `none` is a rule without a block. The rule's row is variable 0. -/
  cond : Option NE

abbrev Policy := List Rule

def Rule.fires (db : DB) (v : Viewer) (a : Action) (row : Row) (r : Rule) : Bool :=
  r.actions.contains a
    && (r.audience = .pub || v.isSome)
    && (match r.cond with
        | none => true
        | some c => c.eval db v [row])

/-- A policy's own rules: allowed by some `allow` and by no `forbid`. -/
def own (db : DB) (v : Viewer) (pol : Policy) (a : Action) (row : Row) : Bool :=
  pol.any (fun r => r.effect = .allow && r.fires db v a row)
    && !pol.any (fun r => r.effect = .forbid && r.fires db v a row)

/-- The action a child asks of its parent. -/
def parentAction : Action → Action
  | .read => .read
  | _ => .update

/-- `SELECT * FROM t WHERE id = ?`, first row. -/
def getRow (db : DB) (t : Table) (id : Val) : Option Row :=
  (db t).find? (fun r => (Val.eq3 (r.col 0) id).isTrue)

/-- The question on a row of a scoped entity: the scope row must exist and
    allow the parent action; then the entity's own policy, when it has one. -/
def scopedQ (db : DB) (v : Viewer) (scopeTbl : Table) (scopeCol : Col) (scopePol : Policy)
    (ownPol : Option Policy) (a : Action) (row : Row) : Bool :=
  match getRow db scopeTbl (row.col scopeCol) with
  | none => false
  | some p =>
    own db v scopePol (parentAction a) p
      && (match ownPol with
          | none => true
          | some pol => own db v pol a row)

/-- A question about a stored row by id (the oracle's `row` hook). -/
def rowQ (db : DB) (t : Table) (id : Val) (q : Row → Bool) : Bool :=
  match getRow db t id with
  | none => false
  | some r => q r

/-! ## Schema invariants the database enforces -/

/-- `PRIMARY KEY`: ids are non-`NULL` and distinct. -/
def PK (db : DB) (t : Table) : Prop :=
  (∀ r ∈ db t, r.col 0 ≠ .null) ∧ (db t).Pairwise (fun r s => r.col 0 ≠ s.col 0)

/-- `c TEXT NOT NULL REFERENCES parent(id)`. -/
def FK (db : DB) (child : Table) (c : Col) (parent : Table) : Prop :=
  ∀ r ∈ db child, r.col c ≠ .null ∧ ∃ p ∈ db parent, p.col 0 = r.col c

/-- `UNIQUE (c₁, c₂)`. -/
def Unique2 (db : DB) (t : Table) (c₁ c₂ : Col) : Prop :=
  (db t).Pairwise (fun r s => ¬(r.col c₁ = s.col c₁ ∧ r.col c₂ = s.col c₂))

/-- Which columns are `NOT NULL`. -/
structure Schema where
  notNull : Table → Col → Bool

/-- `NOT NULL` columns hold no `NULL`. -/
def Schema.WF (S : Schema) (db : DB) : Prop :=
  ∀ t r, r ∈ db t → ∀ c, S.notNull t c = true → r.col c ≠ .null

theorem getRow_some {db : DB} {t : Table} {id : Val} {r : Row} (h : getRow db t id = some r) :
    r ∈ db t ∧ r.col 0 = id ∧ id ≠ .null := by
  unfold getRow at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h1, h2.2, by rw [← h2.2]; simpa using h2.1⟩

theorem getRow_none {db : DB} {t : Table} {id : Val} (h : getRow db t id = none) :
    ∀ r ∈ db t, ¬(r.col 0 ≠ .null ∧ r.col 0 = id) := by
  unfold getRow at h
  intro r hr
  have := List.find?_eq_none.mp h r hr
  simpa using this

/-- A foreign key always finds its parent row. -/
theorem getRow_of_fk {db : DB} {child parent : Table} {c : Col} (h : FK db child c parent)
    {r : Row} (hr : r ∈ db child) :
    ∃ p, getRow db parent (r.col c) = some p ∧ p ∈ db parent ∧ p.col 0 = r.col c := by
  obtain ⟨hnn, p, hp, hpc⟩ := h r hr
  cases hg : getRow db parent (r.col c) with
  | none => exact absurd ⟨by rw [hpc]; exact hnn, hpc⟩ (getRow_none hg p hp)
  | some q => exact ⟨q, rfl, (getRow_some hg).1, (getRow_some hg).2.1⟩

end Noon
