import Noon.Policy

/-
The reference lowering from policy rules to SQL booleans, following
`src/policy_sql.rs`: rule conditions as SQL, the `? IS NOT NULL` viewer guard
and its elision, `allow`/`forbid` combination, and scope inheritance by id.
`check` compares a lowered boolean with an emitted one up to a normal form
(`AND`/`OR` association, identity elimination, `IN` as an `OR` chain,
`IS NULL` as `IS` with `NULL`).
-/
namespace Noon

/-- How a rule's row variable appears in SQL. -/
inductive VBind where
  /-- The row under a SQL alias, of a known table. -/
  | row (alias : Nat) (t : Table)
  /-- A row known only by its id, a SQL term (`nn`: known non-`NULL`). -/
  | id (term : Term) (nn : Bool)
  deriving DecidableEq, Repr

def NT.usesViewer : NT → Bool
  | .viewerId => true
  | _ => false

def NArg.usesViewer : NArg → Bool
  | .row _ => false
  | .idOf t => t.usesViewer

def NE.usesViewer : NE → Bool
  | .tt | .ff => false
  | .eq a b | .ne a b => a.usesViewer || b.usesViewer
  | .and a b | .or a b => a.usesViewer || b.usesViewer
  | .not a => a.usesViewer
  | .has _ a => a.usesViewer
  | .any _ c => c.usesViewer
  | .call args body => args.any (·.usesViewer) || body.usesViewer

/-- A scalar as a SQL term, and whether it is known non-`NULL`. -/
def trT (S : Schema) (σ : List VBind) : NT → Option (Term × Bool)
  | .col v c =>
    match σ[v]? with
    | some (.row a t) => some (.col a c, S.notNull t c)
    | some (.id term nn) => if c = 0 then some (term, nn) else none
    | none => none
  | .viewerId => some (.viewer, true)
  | .lit x => some (.lit x, decide (x ≠ .null))

def trArg (S : Schema) (σ : List VBind) : NArg → Option VBind
  | .row v => σ[v]?
  | .idOf t =>
    match trT S σ t with
    | some (term, nn) => some (.id term nn)
    | none => none

def trArgs (S : Schema) (σ : List VBind) : List NArg → Option (List VBind)
  | [] => some []
  | a :: as =>
    match trArg S σ a, trArgs S σ as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- A rule condition as SQL; `d` is the next free alias. Equality with a
    possibly-`NULL` side is `IS`. -/
def tr (S : Schema) : NE → List VBind → Nat → Option SqlB
  | .tt, _, _ => some .tt
  | .ff, _, _ => some .ff
  | .eq a b, σ, _ =>
    match trT S σ a, trT S σ b with
    | some (a', na), some (b', nb) => some (.cmp a' (if na && nb then .eq else .is) b')
    | _, _ => none
  | .ne a b, σ, _ =>
    match trT S σ a, trT S σ b with
    | some (a', na), some (b', nb) => some (.cmp a' (if na && nb then .ne else .isNot) b')
    | _, _ => none
  | .and a b, σ, d =>
    match tr S a σ d, tr S b σ d with
    | some a', some b' => some (.and a' b')
    | _, _ => none
  | .or a b, σ, d =>
    match tr S a σ d, tr S b σ d with
    | some a', some b' => some (.or a' b')
    | _, _ => none
  | .not a, σ, d =>
    match tr S a σ d with
    | some a' => some (.not a')
    | none => none
  | .has tag a, σ, d =>
    match trT S σ a with
    | some (a', _) => some (.exist tag (.cmp (.col d 0) .eq a'))
    | none => none
  | .any t c, σ, d =>
    match tr S c (σ ++ [.row d t]) (d + 1) with
    | some c' => some (.exist t c')
    | none => none
  | .call args body, σ, d =>
    match trArgs S σ args with
    | some σ' => tr S body σ' d
    | none => none

def Term.isViewer : Term → Bool
  | .viewer => true
  | _ => false

/-- A conjunction that is not true when the viewer id is `NULL`. -/
def rejects : SqlB → Bool
  | .cmp a op b => decide (op = .eq) && (a.isViewer || b.isViewer)
  | .and a b => rejects a || rejects b
  | _ => false

/-- One `EXISTS` comparing a column with the viewer id. -/
def viewerNullRejecting : SqlB → Bool
  | .exist _ c => rejects c
  | _ => false

/-- A rule's guarded body. -/
def ruleSql (S : Schema) (r : Rule) (σ : List VBind) (d : Nat) : Option SqlB :=
  match r.cond with
  | none => some (if r.audience = .viewer then .viewerPresent else .tt)
  | some c =>
    if r.audience = .pub && c.usesViewer then none
    else
      match tr S c σ d with
      | none => none
      | some body =>
        some (if r.audience = .viewer && !viewerNullRejecting body
              then .and .viewerPresent body else body)

def orAll : List SqlB → SqlB
  | [] => .ff
  | [x] => x
  | x :: xs => .or x (orAll xs)

/-- The guarded bodies of the rules with effect `eff` that name action `a`. -/
def rulesSql (S : Schema) (eff : Effect) (a : Action) (σ : List VBind) (d : Nat) :
    Policy → Option (List SqlB)
  | [] => some []
  | r :: rs =>
    if r.effect = eff && r.actions.contains a then
      match ruleSql S r σ d, rulesSql S eff a σ d rs with
      | some q, some qs => some (q :: qs)
      | _, _ => none
    else rulesSql S eff a σ d rs

/-- `(allow₁ OR …) AND NOT (forbid₁ OR …)`. -/
def ownSql (S : Schema) (pol : Policy) (a : Action) (σ : List VBind) (d : Nat) : Option SqlB :=
  match rulesSql S .allow a σ d pol, rulesSql S .forbid a σ d pol with
  | some al, some fb =>
    some (if fb.isEmpty then orAll al else .and (orAll al) (.not (orAll fb)))
  | _, _ => none

/-- A question on a scope row under alias 0. -/
def scopeSql (S : Schema) (tbl : Table) (pol : Policy) (a : Action) : Option SqlB :=
  ownSql S pol a [.row 0 tbl] 1

/-- A question on a scoped entity's row under alias 0: the scope's question
    asked of `t._scope`, then the entity's own rules. -/
def scopedSql (S : Schema) (tbl : Table) (scopeCol : Col) (scopePol : Policy)
    (ownPol : Option Policy) (a : Action) : Option SqlB :=
  match ownSql S scopePol (parentAction a) [.id (.col 0 scopeCol) true] 1, ownPol with
  | some p, none => some p
  | some p, some pol =>
    match ownSql S pol a [.row 0 tbl] 1 with
    | some q => some (.and p q)
    | none => none
  | none, _ => none

/-! ## Normal form -/

def andApp : SqlB → SqlB → SqlB
  | .and x y, z => .and x (andApp y z)
  | .tt, z => z
  | x, z => .and x z

def orApp : SqlB → SqlB → SqlB
  | .or x y, z => .or x (orApp y z)
  | .ff, z => z
  | x, z => .or x z

def inChain (x : Term) : List Term → SqlB
  | [] => .ff
  | [y] => .cmp x .eq y
  | y :: ys => .or (.cmp x .eq y) (inChain x ys)

/-- Right-associates `AND` and `OR`, drops a leading identity, writes `IN`
    lists as `OR` chains and `IS [NOT] NULL` as `IS [NOT]` with `NULL`. -/
def norm : SqlB → SqlB
  | .and a b => andApp (norm a) (norm b)
  | .or a b => orApp (norm a) (norm b)
  | .not a => .not (norm a)
  | .exist t c => .exist t (norm c)
  | .inList x ys => inChain x ys
  | .isNull a neg => .cmp a (if neg then .isNot else .is) (.lit .null)
  | b => b

/-- Whether the emitted SQL is the translation, up to the normal form. -/
def check (generated : Option SqlB) (emitted : SqlB) : Bool :=
  match generated with
  | some g => decide (norm g = norm emitted)
  | none => false

end Noon
