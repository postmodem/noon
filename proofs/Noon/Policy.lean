import Noon.Value

/-
The schema, the policy rules, and the general row-at-a-time meaning of a
policy question, as the test oracle (`src/emit/oracle.rs`) decides it: rule
conditions are two-valued expressions evaluated one row at a time, `allow`
and `forbid` combine with `forbid` dominating, `for: Viewer` rules do not
apply to a public request, and scoped entities, components, and tags first
ask their parent. `WF` states what the DDL makes SQLite enforce.
-/
namespace Noon

/-! ## Schema -/

/-- What a column holds. `int` is `Int` and `Instant`; `text` is `String`
and `OrderKey`; `id` is `Id<T>`; `ref` is an entity or scope reference. -/
inductive ColKind where
  | int
  | real
  | bool
  | text
  | id
  | ref (t : Table)
  /-- A unit enum: its variant names, sorted. -/
  | enum (variants : List Bytes)
  deriving DecidableEq, Repr

structure Column where
  name : Col
  kind : ColKind
  notNull : Bool
  /-- A `server` column. -/
  server : Bool
  stamped : Bool
  deriving DecidableEq, Repr

inductive TableKind where
  | scope
  /-- An entity, with its scope when it is `in:` one. -/
  | entity (scope : Option Table)
  | component (target : Table)
  | tag (target : Table)
  deriving DecidableEq, Repr

structure Index where
  name : Name
  unique : Bool
  /-- The SQL columns, with `_scope` first for a scoped entity. -/
  cols : List Col
  deriving DecidableEq, Repr

structure TableDef where
  name : Table
  kind : TableKind
  /-- A `server` entity or component. -/
  server : Bool
  /-- The declared columns, without `id`, `_scope`, and `entity_id`. -/
  cols : List Column
  indexes : List Index
  deriving DecidableEq, Repr

/-- A named constant, bound as a statement parameter. -/
structure ConstDef where
  name : Name
  kind : ColKind
  nullable : Bool
  deriving DecidableEq, Repr

structure Schema where
  /-- The names `id`, `entity_id`, and `_scope`. -/
  idCol : Col
  entityIdCol : Col
  scopeCol : Col
  /-- The tables in DDL order. -/
  tables : List TableDef
  /-- The `auth` entity. -/
  authUser : Option Table
  consts : List ConstDef
  deriving Repr

def Schema.table? (S : Schema) (t : Table) : Option TableDef :=
  S.tables.find? (fun td => td.name == t)

/-- The primary key column of a table. -/
def Schema.pk (S : Schema) (td : TableDef) : Col :=
  match td.kind with
  | .component _ | .tag _ => S.entityIdCol
  | _ => S.idCol

/-- Whether a column of a table is `NOT NULL`, and its kind: the primary key,
`_scope` of a scoped entity, or a declared column. -/
def Schema.colInfo (S : Schema) (t : Table) (c : Col) : Option (Bool × ColKind) :=
  match S.table? t with
  | none => none
  | some td =>
    match td.kind with
    | .component target | .tag target =>
      if c = S.entityIdCol then some (true, .ref target)
      else (td.cols.find? (fun col => col.name == c)).map fun col => (col.notNull, col.kind)
    | .entity (some s) =>
      if c = S.idCol then some (true, .id)
      else if c = S.scopeCol then some (true, .ref s)
      else (td.cols.find? (fun col => col.name == c)).map fun col => (col.notNull, col.kind)
    | _ =>
      if c = S.idCol then some (true, .id)
      else (td.cols.find? (fun col => col.name == c)).map fun col => (col.notNull, col.kind)

/-- The table a column refers to: `_scope`, `entity_id`, or a reference column. -/
def Schema.refOf (S : Schema) (t : Table) (c : Col) : Option Table :=
  match S.colInfo t c with
  | some (_, .ref target) => some target
  | _ => none

/-- Whether a list has no duplicate elements. -/
def listNodup {α} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodup xs

/-- Structural well-formedness of a schema: distinct reserved column names,
unique table names, unique declared column names not colliding with implicit
key/scope columns, valid table references, and valid index columns. -/
def Schema.wfCheck (S : Schema) : Bool :=
  let hasTable (t : Table) : Bool := (S.table? t).isSome
  decide (S.idCol ≠ S.entityIdCol)
    && decide (S.idCol ≠ S.scopeCol)
    && decide (S.entityIdCol ≠ S.scopeCol)
    && listNodup (S.tables.map (·.name))
    && (match S.authUser with
        | some u => hasTable u
        | none => true)
    && S.tables.all fun td =>
      let implicitCols :=
        match td.kind with
        | .component _ | .tag _ => [S.entityIdCol]
        | .entity (some _) => [S.idCol, S.scopeCol]
        | _ => [S.idCol]
      let kindOK :=
        match td.kind with
        | .scope | .entity none => true
        | .entity (some s) => hasTable s
        | .component target | .tag target => hasTable target
      kindOK
        && listNodup (implicitCols ++ td.cols.map (·.name))
        && td.cols.all (fun col =>
            match col.kind with
            | .ref target => hasTable target
            | _ => true)
        && td.indexes.all (fun idx =>
            !idx.cols.isEmpty && idx.cols.all (fun c => (S.colInfo td.name c).isSome))

/-- The row of a scope or entity with id `id`: `SELECT * FROM t WHERE id = ?`. -/
def getRow (S : Schema) (db : DB) (t : Table) (id : Val) : Option Row :=
  (db t).find? (fun r => (Val.eq3 (r.col S.idCol) id).isTrue)

/-- What the column constraints of table `t` say about one row: `NOT NULL`
columns hold no `NULL`, and every non-`NULL` `_scope`, `entity_id`, and
reference value is the id of an existing row. -/
def Schema.RowOK (S : Schema) (db : DB) (t : Table) (r : Row) : Prop :=
  (∀ c k, S.colInfo t c = some (true, k) → r.col c ≠ .null) ∧
  (∀ c target, S.refOf t c = some target → r.col c ≠ .null →
    ∃ p ∈ db target, p.col S.idCol = r.col c)

/-- A database satisfying the DDL: `NOT NULL` columns hold no `NULL`; primary
keys are unique and not `NULL`; rows agreeing on every column of a unique
index, with none of those columns `NULL`, are the same row; every non-`NULL`
`_scope` and `REFERENCES` value is the id of an existing row. -/
structure Schema.WF (S : Schema) (db : DB) : Prop where
  rows : ∀ td ∈ S.tables, ∀ r ∈ db td.name, S.RowOK db td.name r
  pk : ∀ td ∈ S.tables,
    (db td.name).Pairwise fun r s => (r.col (S.pk td)).same (s.col (S.pk td)) = false
  unique : ∀ td ∈ S.tables, ∀ idx ∈ td.indexes, idx.unique = true →
    (db td.name).Pairwise fun r s =>
      ¬ ∀ c ∈ idx.cols, r.col c ≠ .null ∧ (r.col c).same (s.col c) = true

/-! ## Viewers and constants -/

/-- The signed-in user's row, or `none` for a public request. -/
abbrev Viewer := Option Row

/-- The viewer id as a statement bind: `NULL` for a public request. -/
def Viewer.id (S : Schema) : Viewer → Val
  | none => .null
  | some u => u.col S.idCol

/-- The viewer's columns: all `NULL` for a public request. -/
def Viewer.row : Viewer → Row
  | none => []
  | some u => u

/-- A signed-in viewer is a row of the `auth` entity with an id. -/
def Schema.ViewerOK (S : Schema) (db : DB) (v : Viewer) : Prop :=
  ∀ u, v = some u → u.col S.idCol ≠ .null ∧ ∃ t, S.authUser = some t ∧ u ∈ db t

/-- A constant that is not an `Option` is not `NULL`. -/
def Schema.ConstsOK (S : Schema) (consts : Nat → Val) : Prop :=
  ∀ i d, S.consts[i]? = some d → d.nullable = false → consts i ≠ .null

/-! ## Rules -/

inductive Action where
  | read | insert | update | delete
  deriving DecidableEq, Repr

inductive Effect where
  | allow | forbid
  deriving DecidableEq, Repr

inductive Audience where
  | viewer | pub
  deriving DecidableEq, Repr

/-- A scalar expression of a rule condition. Row variables are the rule's
row, the arguments of an inlined predicate, and the rows of `.any?` chains,
outermost first. -/
inductive NT where
  /-- `row.col`; a row used as a value is its `id` column. -/
  | col (v : Nat) (c : Col)
  | viewerId
  | viewerCol (c : Col)
  | lit (x : Lit)
  | const (i : Nat)
  deriving DecidableEq, Repr

/-- A predicate argument: a row in scope, or a row of table `tbl` known only
by its id. -/
inductive NArg where
  | row (v : Nat)
  | idOf (t : NT) (tbl : Table)
  deriving DecidableEq, Repr

/-- A rule condition. -/
inductive NE where
  | tt
  | ff
  /-- `a == b`, `a != b`, `a < b`, …: two-valued. -/
  | cmp (op : CmpOp) (a b : NT)
  /-- `a == None`, or `a != None` when `neg`. -/
  | isNone (a : NT) (neg : Bool)
  /-- A `Bool` scalar used as a condition. -/
  | truthy (a : NT)
  | and (a b : NE)
  | or (a b : NE)
  | not (a : NE)
  /-- `row.has?(Tag)`: `a` is the row's id. -/
  | has (tag : Table) (a : NT)
  /-- `row.get(Component) != None`: `a` is the row's id. -/
  | present (comp : Table) (a : NT)
  /-- `T.all.where do |r| c end.any?`: binds the next variable. A scope
  argument and `with`/`without` filters are conjuncts of `c`. -/
  | any (t : Table) (c : NE)
  /-- A call to a non-recursive predicate, inlined: the body sees only its
  arguments. -/
  | call (args : List NArg) (body : NE)
  /-- A condition outside this fragment (a `def` call, a string function). -/
  | other (i : Nat)
  deriving Repr

structure Rule where
  effect : Effect
  actions : List Action
  audience : Audience
  /-- `none` is a rule without a block. The rule's row is variable 0. -/
  cond : Option NE
  deriving Repr

/-- The `policy` block of a table. -/
structure PolicyDef where
  table : Table
  rules : List Rule
  deriving Repr

abbrev Rules := List PolicyDef

def Rules.policy? (R : Rules) (t : Table) : Option PolicyDef :=
  R.find? (fun p => p.table == t)

/-- A policy question: an action on a row of a table. `own` asks the table's
own rules only, without the parent's question. The row of a tag question is
the tagged row. -/
structure Question where
  table : Table
  action : Action
  own : Bool
  deriving DecidableEq, Repr

/-! ## Meaning -/

/-- What a rule sees besides its rows. `opq` decides the conditions outside
the fragment. -/
structure World where
  db : DB
  viewer : Viewer
  consts : Nat → Val
  opq : Nat → List Row → Bool

def NT.eval (S : Schema) (w : World) (rows : List Row) : NT → Val
  | .col v c => (rows.getD v []).col c
  | .viewerId => w.viewer.id S
  | .viewerCol c => w.viewer.row.col c
  | .lit x => x.val
  | .const i => w.consts i

def NArg.eval (S : Schema) (w : World) (rows : List Row) : NArg → Row
  | .row v => rows.getD v []
  | .idOf t tbl => (getRow S w.db tbl (t.eval S w rows)).getD []

/-- Whether a tag or component row is attached to the row with id `id`. -/
def attached (S : Schema) (db : DB) (member : Table) (id : Val) : Bool :=
  (db member).any (fun r => (Val.eq3 (r.col S.entityIdCol) id).isTrue)

def NE.eval (S : Schema) (w : World) : NE → List Row → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .cmp op a b, rows => op.holds (a.eval S w rows) (b.eval S w rows)
  | .isNone a neg, rows => decide (a.eval S w rows = .null) != neg
  | .truthy a, rows => (a.eval S w rows).same (.int 1)
  | .and a b, rows => a.eval S w rows && b.eval S w rows
  | .or a b, rows => a.eval S w rows || b.eval S w rows
  | .not a, rows => !a.eval S w rows
  | .has tag a, rows => attached S w.db tag (a.eval S w rows)
  | .present comp a, rows => attached S w.db comp (a.eval S w rows)
  | .any t c, rows => (w.db t).any (fun r => c.eval S w (rows ++ [r]))
  | .call args body, rows => body.eval S w (args.map (·.eval S w rows))
  | .other i, rows => w.opq i rows

/-- Whether a rule's condition holds on a row; a rule without a block holds. -/
def Rule.holds (S : Schema) (w : World) (row : Row) (r : Rule) : Bool :=
  match r.cond with
  | none => true
  | some c => c.eval S w [row]

def Rule.fires (S : Schema) (w : World) (a : Action) (row : Row) (r : Rule) : Bool :=
  r.actions.contains a
    && (r.audience = .pub || w.viewer.isSome)
    && r.holds S w row

/-- A policy's own rules: allowed by some `allow` and by no `forbid`. -/
def PolicyDef.allows (S : Schema) (w : World) (p : PolicyDef) (a : Action) (row : Row) : Bool :=
  p.rules.any (fun r => r.effect = .allow && r.fires S w a row)
    && !p.rules.any (fun r => r.effect = .forbid && r.fires S w a row)

/-- The own rules of table `t`; a table without a policy allows nothing. -/
def own (S : Schema) (R : Rules) (w : World) (t : Table) (a : Action) (row : Row) : Bool :=
  match R.policy? t with
  | none => false
  | some p => p.allows S w a row

/-- The own rules of a table that inherits its parent's question: a table
without a policy adds nothing. -/
def ownOrInherit (S : Schema) (R : Rules) (w : World) (t : Table) (a : Action) (row : Row) :
    Bool :=
  match R.policy? t with
  | none => true
  | some p => p.allows S w a row

/-- The action a child asks of its parent: `read` for `read`, else `update`. -/
def parentAction : Action → Action
  | .read => .read
  | _ => .update

/-- The question on a row of a scope or an entity. A scoped entity asks its
scope row first, which must exist. -/
def tableQ (S : Schema) (R : Rules) (w : World) (t : Table) (a : Action) (row : Row) : Bool :=
  match S.table? t with
  | none => false
  | some td =>
    match td.kind with
    | .entity (some s) =>
      (match getRow S w.db s (row.col S.scopeCol) with
       | none => false
       | some p => own S R w s (parentAction a) p)
        && ownOrInherit S R w t a row
    | _ => own S R w t a row

/-- The general row-at-a-time answer to a question. A component asks the row
it is attached to, and a tag asks the tagged row, read again by id. -/
def meaning (S : Schema) (R : Rules) (w : World) (q : Question) (row : Row) : Bool :=
  if q.own then own S R w q.table q.action row
  else
    match S.table? q.table with
    | none => false
    | some td =>
      match td.kind with
      | .component target =>
        (match getRow S w.db target (row.col S.entityIdCol) with
         | none => false
         | some p => tableQ S R w target (parentAction q.action) p)
          && ownOrInherit S R w q.table q.action row
      | .tag target =>
        (match getRow S w.db target (row.col S.idCol) with
         | none => false
         | some p => tableQ S R w target (parentAction q.action) p)
          && ownOrInherit S R w q.table q.action row
      | _ => tableQ S R w q.table q.action row

/-- A question about a stored row of a scope or entity by id: the row must
exist. -/
def rowQ (S : Schema) (db : DB) (t : Table) (id : Val) (q : Row → Bool) : Bool :=
  match getRow S db t id with
  | none => false
  | some r => q r

/-! ## Facts about `getRow` -/

theorem getRow_some {S : Schema} {db : DB} {t : Table} {id : Val} {r : Row}
    (h : getRow S db t id = some r) :
    r ∈ db t ∧ r.col S.idCol ≠ .null ∧ (r.col S.idCol).same id = true := by
  unfold getRow at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem getRow_none {S : Schema} {db : DB} {t : Table} {id : Val}
    (h : getRow S db t id = none) :
    ∀ r ∈ db t, ¬(r.col S.idCol ≠ .null ∧ (r.col S.idCol).same id = true) := by
  unfold getRow at h
  intro r hr
  have := List.find?_eq_none.mp h r hr
  simpa using this

theorem Schema.WF.rowOK {S : Schema} {db : DB} (hwf : S.WF db) {t : Table} {td : TableDef}
    (htd : S.table? t = some td) {r : Row} (hr : r ∈ db t) : S.RowOK db t r := by
  have hmem : td ∈ S.tables := List.mem_of_find?_eq_some htd
  have hname : td.name = t := by
    have := List.find?_some htd
    simpa using this
  subst hname
  exact hwf.rows td hmem r hr

end Noon
