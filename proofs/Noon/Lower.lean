import Noon.Select

/-
The reference lowering from policy rules to SQL booleans, following
`src/policy_sql.rs`: rule conditions as SQL with `IS`/`IS NOT` for nullable
sides, inlined predicates, tags and components as `EXISTS`, the
`? IS NOT NULL` viewer guard and its elision, `allow`/`forbid` combination,
and the parent's question asked by id, substituted when it reads only the id
and wrapped in an `EXISTS` on the parent otherwise. A question with a rule
outside this fragment lowers to `residual`. `check` compares a lowered boolean
with an emitted one up to a normal form.
-/
namespace Noon

/-! ## The normal form -/

/-- The conjuncts of a normalized boolean. -/
def SqlB.conj : SqlB → List SqlB
  | .and a b => a.conj ++ b.conj
  | .tt => []
  | b => [b]

def SqlB.disj : SqlB → List SqlB
  | .or a b => a.disj ++ b.disj
  | .ff => []
  | b => [b]

def andList : List SqlB → SqlB
  | [] => .tt
  | [x] => x
  | x :: xs => .and x (andList xs)

def orList : List SqlB → SqlB
  | [] => .ff
  | [x] => x
  | x :: xs => .or x (orList xs)

/-- `a AND b`, right-nested, without `TRUE`, and `FALSE` when a conjunct is. -/
def mkAnd (a b : SqlB) : SqlB :=
  let cs := a.conj ++ b.conj
  if cs.contains .ff then .ff else andList cs

/-- `a OR b`, right-nested, without `FALSE`, and `TRUE` when a disjunct is. -/
def mkOr (a b : SqlB) : SqlB :=
  let ds := a.disj ++ b.disj
  if ds.contains .tt then .tt else orList ds

def mkNot : SqlB → SqlB
  | .tt => .ff
  | .ff => .tt
  | .not a => a
  | a => .not a

/-- The normal form `check` compares in: `AND` and `OR` right-nested with
their identities dropped and their absorbing constants applied, double
negation removed, an `EXISTS` with a false condition `FALSE`, and `IN` as an
`OR` chain of equalities. -/
def norm : SqlB → SqlB
  | .and a b => mkAnd (norm a) (norm b)
  | .or a b => mkOr (norm a) (norm b)
  | .not a => mkNot (norm a)
  | .exist t c =>
    match norm c with
    | .ff => .ff
    | c' => .exist t c'
  | .inList x ys => orList (ys.map (fun y => .cmp x .eq y))
  | b => b

/-- The boolean with the viewer known to be present: the form the viewer
statement holds. -/
def assumeViewer : SqlB → SqlB
  | .viewerPresent => .tt
  | .and a b => .and (assumeViewer a) (assumeViewer b)
  | .or a b => .or (assumeViewer a) (assumeViewer b)
  | .not a => .not (assumeViewer a)
  | .exist t c => .exist t (assumeViewer c)
  | b => b

/-! ## Scalars -/

/-- A row a boolean reads: the subject or a local row. -/
inductive RowRef where
  | subj
  | loc (k : Nat)
  deriving DecidableEq, Repr

def RowRef.col : RowRef → Col → Term
  | .subj, c => .subj c
  | .loc k, c => .loc k c

/-- How a rule's row variable appears in SQL. -/
inductive VBind where
  /-- A row of table `t`. -/
  | row (r : RowRef) (t : Table)
  /-- A row of table `t` known only by its id, a SQL term (`nn`: known
  non-`NULL`). -/
  | id (term : Term) (nn : Bool) (t : Table)
  deriving DecidableEq, Repr

def VBind.table : VBind → Table
  | .row _ t => t
  | .id _ _ t => t

/-- Whether a table is a synced tag (`wantTag`) or a synced component. -/
def Schema.isMember (S : Schema) (m : Table) (wantTag : Bool) : Bool :=
  match S.table? m with
  | some td =>
    !td.server
      && (match td.kind with
          | .tag _ => wantTag
          | .component _ => !wantTag
          | _ => false)
  | none => false

/-- Whether a table is a scope or an entity: its rows have an `id`. -/
def Schema.isRowTable (S : Schema) (t : Table) : Bool :=
  match S.table? t with
  | some td =>
    match td.kind with
    | .scope | .entity _ => true
    | _ => false
  | none => false

def ColKind.isRow : ColKind → Bool
  | .id | .ref _ => true
  | _ => false

def ColKind.isBool : ColKind → Bool
  | .bool => true
  | _ => false

def ColKind.isReal : ColKind → Bool
  | .real => true
  | _ => false

def Lit.kind : Lit → ColKind
  | .str _ => .text
  | .int _ => .int
  | .bool _ => .bool

def NT.usesViewer : NT → Bool
  | .viewerId | .viewerCol _ => true
  | _ => false

def NArg.usesViewer : NArg → Bool
  | .row _ => false
  | .idOf t _ => t.usesViewer

def NE.usesViewer : NE → Bool
  | .tt | .ff | .other _ => false
  | .cmp _ a b => a.usesViewer || b.usesViewer
  | .isNone a _ | .truthy a | .has _ a | .present _ a => a.usesViewer
  | .and a b | .or a b => a.usesViewer || b.usesViewer
  | .not a => a.usesViewer
  | .any _ c => c.usesViewer
  | .call args body => args.any (·.usesViewer) || body.usesViewer

/-- A scalar as a SQL term, whether it is known non-`NULL`, and its kind. -/
def trT (S : Schema) (σ : List VBind) : NT → Option (Term × Bool × ColKind)
  | .col v c =>
    match σ[v]? with
    | some (.row r t) => (S.colInfo t c).map fun p => (r.col c, p.1, p.2)
    | some (.id term nn t) => if c = S.idCol then some (term, nn, .ref t) else none
    | none => none
  | .viewerId => some (.viewer, true, .id)
  | .viewerCol c =>
    match S.authUser with
    | some u => (S.colInfo u c).map fun p => (.viewerCol c, p.1, p.2)
    | none => none
  | .lit x => some (.lit x, true, x.kind)
  | .const i =>
    match S.consts[i]? with
    | some d =>
      match d.kind with
      | .ref _ => none
      | _ => some (.const i, !d.nullable, d.kind)
    | none => none

def trArg (S : Schema) (σ : List VBind) : NArg → Option VBind
  | .row v => σ[v]?
  | .idOf t tbl =>
    match trT S σ t with
    | some (term, true, .ref target) =>
      if target = tbl && S.isRowTable tbl then some (.id term true tbl) else none
    | _ => none

def trArgs (S : Schema) (σ : List VBind) : List NArg → Option (List VBind)
  | [] => some []
  | a :: as =>
    match trArg S σ a, trArgs S σ as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- `EXISTS` on a synced tag (`wantTag`) or component attached to the row
with id `a`. -/
def memberSql (S : Schema) (σ : List VBind) (m : Table) (wantTag : Bool) (a : NT) (d : Nat) :
    Option SqlB :=
  match trT S σ a with
  | some (a', true, k) =>
    if k.isRow && S.isMember m wantTag
    then some (.exist m (.cmp (.loc d S.entityIdCol) .eq a'))
    else none
  | _ => none

/-- A comparison of two lowered scalars: `IS`/`IS NOT` when a side may be
`NULL`; an ordered comparison needs both sides non-`NULL` and not `REAL`. -/
def cmpSql (op : CmpOp) (a' : Term) (na : Bool) (ka : ColKind) (b' : Term) (nb : Bool)
    (kb : ColKind) : Option SqlB :=
  match op with
  | .eq => some (.cmp a' (if na && nb then .eq else .is) b')
  | .ne => some (.cmp a' (if na && nb then .ne else .isNot) b')
  | .is => none
  | .isNot => none
  | .lt => if na && nb && !ka.isReal && !kb.isReal then some (.cmp a' .lt b') else none
  | .le => if na && nb && !ka.isReal && !kb.isReal then some (.cmp a' .le b') else none
  | .gt => if na && nb && !ka.isReal && !kb.isReal then some (.cmp a' .gt b') else none
  | .ge => if na && nb && !ka.isReal && !kb.isReal then some (.cmp a' .ge b') else none

/-- A rule condition as SQL; `d` is the number of enclosing `EXISTS`.
Equality with a possibly-`NULL` side is `IS`; an ordered comparison needs
both sides non-`NULL` and not `REAL`. -/
def tr (S : Schema) : NE → List VBind → Nat → Option SqlB
  | .tt, _, _ => some .tt
  | .ff, _, _ => some .ff
  | .cmp op a b, σ, _ =>
    match trT S σ a, trT S σ b with
    | some (a', na, ka), some (b', nb, kb) => cmpSql op a' na ka b' nb kb
    | _, _ => none
  | .isNone a neg, σ, _ =>
    match trT S σ a with
    | some (a', _, _) => some (.isNull a' neg)
    | none => none
  | .truthy a, σ, _ =>
    match trT S σ a with
    | some (a', true, k) => if k.isBool then some (.truthy a') else none
    | _ => none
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
  | .has tag a, σ, d => memberSql S σ tag true a d
  | .present comp a, σ, d => memberSql S σ comp false a d
  | .any t c, σ, d =>
    if S.isRowTable t then
      match tr S c (σ ++ [.row (.loc d) t]) (d + 1) with
      | some c' => some (.exist t c')
      | none => none
    else none
  | .call args body, σ, d =>
    match trArgs S σ args with
    | some σ' => tr S body σ' d
    | none => none
  | .other _, _, _ => none

/-! ## Rules and questions -/

def Term.isViewer : Term → Bool
  | .viewer => true
  | _ => false

/-- A conjunction that is not true when the viewer id is `NULL`: a conjunct
compares with it by `=`. -/
def rejects : SqlB → Bool
  | .cmp a op b => decide (op = .eq) && (a.isViewer || b.isViewer)
  | .and a b => rejects a || rejects b
  | _ => false

/-- One `EXISTS` comparing a column with the viewer id: false for a public
request without a guard. -/
def viewerNullRejecting : SqlB → Bool
  | .exist _ c => rejects c
  | _ => false

/-- A rule's body over the bound row, guarded with `? IS NOT NULL` for a
`for: Viewer` rule unless the body rejects a missing viewer itself. -/
def ruleSql (S : Schema) (r : Rule) (b : VBind) (d : Nat) : Option SqlB :=
  match r.cond with
  | none => some (if r.audience = .viewer then .viewerPresent else .tt)
  | some c =>
    if r.audience = .pub && c.usesViewer then none
    else
      match tr S c [b] d with
      | none => none
      | some body =>
        let body := norm body
        some (if r.audience = .viewer && !viewerNullRejecting body
              then .and .viewerPresent body else body)

/-- The guarded bodies of the rules with effect `eff` that name action `a`. -/
def rulesSql (S : Schema) (eff : Effect) (a : Action) (b : VBind) (d : Nat) :
    List Rule → Option (List SqlB)
  | [] => some []
  | r :: rs =>
    if r.effect = eff && r.actions.contains a then
      match ruleSql S r b d, rulesSql S eff a b d rs with
      | some q, some qs => some (q :: qs)
      | _, _ => none
    else rulesSql S eff a b d rs

/-- The own rules of table `t`: `(allow₁ OR …) AND NOT (forbid₁ OR …)`, and
`FALSE` for a table without a policy. -/
def ownSql (S : Schema) (R : Rules) (t : Table) (a : Action) (b : VBind) (d : Nat) :
    Option SqlB :=
  match R.policy? t with
  | none => some .ff
  | some p =>
    match rulesSql S .allow a b d p.rules, rulesSql S .forbid a b d p.rules with
    | some al, some fb =>
      some (if fb.isEmpty then orList al else .and (orList al) (.not (orList fb)))
    | _, _ => none

/-- Whether a term reads of local row `d` only column `c`. -/
def Term.onlyId (d : Nat) (c : Col) : Term → Bool
  | .loc k c' => decide (k ≠ d) || decide (c' = c)
  | _ => true

/-- Whether a boolean reads of local row `d` only column `c`. -/
def SqlB.onlyId (d : Nat) (c : Col) : SqlB → Bool
  | .tt | .ff | .viewerPresent => true
  | .cmp a _ b => a.onlyId d c && b.onlyId d c
  | .inList a xs => a.onlyId d c && xs.all (·.onlyId d c)
  | .truthy a | .isNull a _ => a.onlyId d c
  | .exist _ b => b.onlyId d c
  | .and a b | .or a b => a.onlyId d c && b.onlyId d c
  | .not a => a.onlyId d c

/-- A term with local row `d` removed: its reads become the term `id`, and
the local rows after it move down by one. -/
def Term.substId (t : Term) (d : Nat) (id : Term) : Term :=
  match t with
  | .loc k c => if k = d then id else if d < k then .loc (k - 1) c else .loc k c
  | t => t

def SqlB.substId (d : Nat) (id : Term) : SqlB → SqlB
  | .cmp a op b => .cmp (a.substId d id) op (b.substId d id)
  | .inList a xs => .inList (a.substId d id) (xs.map (·.substId d id))
  | .truthy a => .truthy (a.substId d id)
  | .isNull a neg => .isNull (a.substId d id) neg
  | .exist t b => .exist t (b.substId d id)
  | .and a b => .and (a.substId d id) (b.substId d id)
  | .or a b => .or (a.substId d id) (b.substId d id)
  | .not a => .not (a.substId d id)
  | b => b

/-- A question `q` asked of the row of `t` whose id is the term `id`: `q` on
a row known by id when it reads only the id; `q` on the row with the id put
in its place when the normal form of `q` reads only the id; and otherwise
`EXISTS (SELECT 1 FROM t AS pN WHERE pN.id = id AND q LIMIT 1)`. -/
def byId (S : Schema) (t : Table) (q : VBind → Nat → Option SqlB) (id : Term) (d : Nat) :
    Option SqlB :=
  if S.isRowTable t then
    match q (.id id true t) d with
    | some b => some b
    | none =>
      match q (.row (.loc d) t) (d + 1) with
      | some b =>
        let nb := norm b
        if nb.onlyId d S.idCol then some (nb.substId d id)
        else some (.exist t (.and (.cmp (.loc d S.idCol) .eq id) b))
      | none => none
  else none

/-- A parent's answer with a table's own rules, when it has a policy. -/
def withOwn (S : Schema) (R : Rules) (t : Table) (a : Action) (b : VBind) (d : Nat)
    (parent : SqlB) : Option SqlB :=
  match R.policy? t with
  | none => some parent
  | some _ => (ownSql S R t a b d).map (fun own => .and parent own)

/-- The question on a row of a scope or an entity: a scoped entity asks its
scope by `_scope` first. -/
def tableSql (S : Schema) (R : Rules) (t : Table) (a : Action) (b : VBind) (d : Nat) :
    Option SqlB :=
  match S.table? t with
  | none => none
  | some td =>
    match td.kind with
    | .entity (some s) =>
      match b with
      | .row r _ =>
        if S.scopeCol = S.idCol then none
        else
          match byId S s (ownSql S R s (parentAction a)) (r.col S.scopeCol) d with
          | none => none
          | some parent => withOwn S R t a b d parent
      | .id _ _ _ => none
    | .scope => ownSql S R t a b d
    | .entity none => ownSql S R t a b d
    | _ => none

/-- The table whose row a question is about: the tagged table for a tag. -/
def Schema.rowTable (S : Schema) (t : Table) : Table :=
  match S.table? t with
  | some td =>
    match td.kind with
    | .tag target => target
    | _ => t
  | none => t

/-- A question on the subject row. -/
def questionSql (S : Schema) (R : Rules) (q : Question) : Option SqlB :=
  match S.table? q.table with
  | none => none
  | some td =>
    let b : VBind := .row .subj (S.rowTable q.table)
    if q.own then ownSql S R q.table q.action b 0
    else
      match td.kind with
      | .component target =>
        match byId S target (tableSql S R target (parentAction q.action))
            (.subj S.entityIdCol) 0 with
        | none => none
        | some parent => withOwn S R q.table q.action b 0 parent
      | .tag target =>
        match tableSql S R target (parentAction q.action) b 0 with
        | none => none
        | some parent => withOwn S R q.table q.action b 0 parent
      | _ => tableSql S R q.table q.action b 0

/-- What a question lowers to: a SQL boolean about the subject row, or
`residual` when it is decided row by row. -/
inductive Lowered where
  | sql (b : SqlB)
  | residual
  deriving DecidableEq, Repr

def lower (S : Schema) (R : Rules) (q : Question) : Lowered :=
  match questionSql S R q with
  | some b => .sql b
  | none => .residual

/-- A question on a scope or entity asked of the row whose id the subject
holds in column `c`: its own `id` for an image of the row, `_scope` for a
row of an entity in the scope. -/
def lowerById (S : Schema) (R : Rules) (q : Question) (c : Col) : Lowered :=
  match byId S q.table
      (if q.own then ownSql S R q.table q.action else tableSql S R q.table q.action)
      (.subj c) 0 with
  | some b => .sql b
  | none => .residual

/-- Whether an emitted boolean is the lowering, up to the normal form. -/
def check (l : Lowered) (emitted : SqlB) : Bool :=
  match l with
  | .sql g => decide (norm g = norm emitted)
  | .residual => false

/-- `check` for the viewer statement, whose booleans have the viewer present. -/
def checkViewer (l : Lowered) (emitted : SqlB) : Bool :=
  match l with
  | .sql g => decide (norm (assumeViewer g) = norm emitted)
  | .residual => false

/-- A term as it reads with `n` more local rows before its own. -/
def Term.lift (t : Term) (n : Nat) : Term :=
  match t with
  | .loc k c => .loc (k + n) c
  | t => t

/-- A boolean as it reads with `n` more local rows before its own. -/
def SqlB.lift (n : Nat) : SqlB → SqlB
  | .cmp a op b => .cmp (a.lift n) op (b.lift n)
  | .inList a xs => .inList (a.lift n) (xs.map (·.lift n))
  | .truthy a => .truthy (a.lift n)
  | .isNull a neg => .isNull (a.lift n) neg
  | .exist t b => .exist t (b.lift n)
  | .and a b => .and (a.lift n) (b.lift n)
  | .or a b => .or (a.lift n) (b.lift n)
  | .not a => .not (a.lift n)
  | b => b

/-- `check` for a boolean of a statement that has `n` local rows of its
own, as the policy row of a join slice: the lowering with its local rows
after them. -/
def checkLift (l : Lowered) (n : Nat) (emitted : SqlB) : Bool :=
  match l with
  | .sql g => decide (norm (g.lift n) = norm emitted)
  | .residual => false

end Noon
