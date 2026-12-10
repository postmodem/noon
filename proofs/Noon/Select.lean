import Noon.Stmt

/-
What statements return: evaluation of policy booleans with correlated
`EXISTS`, of relational filters, and of `SELECT` (joins, `WHERE`, `ORDER BY`,
`LIMIT`, `OFFSET`, projections, `COUNT`), and of the guard, image, and viewer
statements.
-/
namespace Noon

/-- What a policy boolean reads: the subject row, the rows of the enclosing
`EXISTS` (outermost first), the viewer id (`NULL` for a public request), the
viewer's columns, and the constants. -/
structure BEnv where
  subj : Row
  locals : List Row
  viewerId : Val
  viewerRow : Row
  consts : Nat → Val

def BEnv.push (ρ : BEnv) (r : Row) : BEnv := { ρ with locals := ρ.locals ++ [r] }

def Term.eval (ρ : BEnv) : Term → Val
  | .subj c => ρ.subj.col c
  | .loc k c => (ρ.locals.getD k []).col c
  | .viewer => ρ.viewerId
  | .viewerCol c => ρ.viewerRow.col c
  | .lit x => x.val
  | .const i => ρ.consts i

def SqlB.eval (db : DB) : SqlB → BEnv → TV
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .cmp a op b, ρ => op.eval (a.eval ρ) (b.eval ρ)
  | .inList a xs, ρ => Val.in3 (a.eval ρ) (xs.map (·.eval ρ))
  | .truthy a, ρ => Val.eq3 (a.eval ρ) (.int 1)
  | .isNull a neg, ρ => .ofBool (decide (a.eval ρ = .null) != neg)
  | .exist t c, ρ =>
    -- the subquery returns at most one row (`LIMIT 1`); `EXISTS` asks whether it returned any
    .ofBool (!(((db t).filter (fun r => (c.eval db (ρ.push r)).isTrue)).take 1).isEmpty)
  | .viewerPresent, ρ => .ofBool (decide (ρ.viewerId ≠ .null))
  | .and a b, ρ => (a.eval db ρ).and (b.eval db ρ)
  | .or a b, ρ => (a.eval db ρ).or (b.eval db ρ)
  | .not a, ρ => (a.eval db ρ).not

/-- A boolean as a result column: `1`, `0`, or `NULL`. -/
def TV.toVal : TV → Val
  | .tt => .int 1
  | .ff => .int 0
  | .unk => .null

/-! ## Statements -/

/-- What a statement runs with: its parameters, the viewer binds, the
constants, and, for an image statement, the row its binds describe. -/
structure QEnv where
  params : List Val
  viewerId : Val
  viewerRow : Row
  consts : Nat → Val
  image : Row

def QEnv.benv (env : QEnv) (subj : Row) (locals : List Row) : BEnv :=
  { subj, locals, viewerId := env.viewerId, viewerRow := env.viewerRow, consts := env.consts }

def PVal.val (params : List Val) : PVal → Val
  | .bind i => params.getD i .null
  | .lit x => x.val

/-- A relational filter over one row per source. The subquery of `IN
(SELECT …)` returns its key column of the rows of its table that pass its
own filter. A relational `EXISTS` asks whether a row of its table, as the
next source, passes its filter and, as the subject, its policy boolean; the
subquery returns at most one row (`LIMIT 1`), and `EXISTS` is never
unknown. -/
def SqlPredicate.eval (db : DB) (env : QEnv) : SqlPredicate → List Row → TV
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .cmp src c op v, srcs => op.eval ((srcs.getD src []).col c) (v.val env.params)
  | .inList src c vs, srcs => Val.in3 ((srcs.getD src []).col c) (vs.map (·.val env.params))
  | .isNull src c neg, srcs => .ofBool (decide ((srcs.getD src []).col c = .null) != neg)
  | .inSelect src c tbl key p, srcs =>
    Val.in3 ((srcs.getD src []).col c)
      (((db tbl).filter fun r => (p.eval db env [r]).isTrue).map (·.col key))
  | .and a b, srcs => (a.eval db env srcs).and (b.eval db env srcs)
  | .or a b, srcs => (a.eval db env srcs).or (b.eval db env srcs)
  | .cmpCol s1 c1 op s2 c2, srcs => op.eval ((srcs.getD s1 []).col c1) ((srcs.getD s2 []).col c2)
  | .exists tbl p pol neg, srcs =>
    .ofBool ((!(((db tbl).filter fun r =>
        (p.eval db env (srcs ++ [r])).isTrue && (pol.eval db (env.benv r [])).isTrue).take 1).isEmpty)
      != neg)

/-- One join: each tuple with every matching row of the joined table, or,
for a `LEFT JOIN` without a match, with an all-`NULL` row. -/
def joinStep (db : DB) (j : Join) (tups : List (List Row)) : List (List Row) :=
  tups.flatMap fun tup =>
    let ms := (db j.tbl).filter fun r =>
      (Val.eq3 (r.col j.col) ((tup.getD j.onSrc []).col j.onCol)).isTrue
    if j.left && ms.isEmpty then [tup ++ [[]]] else ms.map (fun r => tup ++ [r])

/-- The joined rows of a `SELECT`, one row per source, in nested-loop order.
A `SELECT` without `FROM` has one empty tuple. -/
def Select.tuples (db : DB) (sel : Select) : List (List Row) :=
  sel.joins.foldl (fun tups j => joinStep db j tups)
    (match sel.source with
     | none => [[]]
     | some s => (db s.tbl).map (fun r => [r]))

def Select.benv (sel : Select) (env : QEnv) (subj : Nat) (tup : List Row) : BEnv :=
  env.benv (tup.getD subj []) (sel.locals.map (fun k => tup.getD k []))

def WherePart.holds (db : DB) (env : QEnv) (sel : Select) (tup : List Row) : WherePart → Bool
  | .predicate p => (p.eval db env tup).isTrue
  | .policy b => (b.eval db (sel.benv env sel.subj tup)).isTrue

/-- The tuples the `WHERE` keeps. -/
def Select.kept (db : DB) (env : QEnv) (sel : Select) : List (List Row) :=
  (sel.tuples db).filter fun tup => sel.wheres.all (·.holds db env sel tup)

/-- One `ORDER BY` key on two values: `NULL` sorts first under `ASC` and last
under `DESC` unless `NULLS FIRST` or `NULLS LAST` says otherwise. -/
def OrderKey.cmp (k : OrderKey) (a b : Val) : Ordering :=
  let nullsFirst := k.nulls.getD (!k.desc)
  match decide (a = .null), decide (b = .null) with
  | true, true => .eq
  | true, false => if nullsFirst then .lt else .gt
  | false, true => if nullsFirst then .gt else .lt
  | false, false =>
    let o := if a.lt b then Ordering.lt else if b.lt a then Ordering.gt else Ordering.eq
    if k.desc then o.swap else o

/-- Whether tuple `x` sorts at or before tuple `y`. -/
def orderLe : List OrderKey → List Row → List Row → Bool
  | [], _, _ => true
  | k :: ks, x, y =>
    match k.cmp ((x.getD k.src []).col k.col) ((y.getD k.src []).col k.col) with
    | .lt => true
    | .gt => false
    | .eq => orderLe ks x y

/-- The number of a `LIMIT` or `OFFSET`: a literal or a bind holding a
non-negative whole number. A negative one, as in `LIMIT -1`, is no count. -/
def Lim.count (params : List Val) : Lim → Option Nat
  | .lit n => if 0 ≤ n then some n.toNat else none
  | .bind i =>
    match (params.getD i .null).key with
    | .num d => if 0 ≤ d.e ∧ 0 ≤ d.m then some (d.m.toNat * 2 ^ d.e.toNat) else none
    | _ => none

/-- `LIMIT` and `OFFSET`; a bind that is not a count leaves the rows as they are. -/
def Select.window {α} (sel : Select) (params : List Val) (rows : List α) : List α :=
  let rows :=
    match sel.offset.bind (·.count params) with
    | some n => rows.drop n
    | none => rows
  match sel.limit.bind (·.count params) with
  | some n => rows.take n
  | none => rows

def Proj.eval (db : DB) (env : QEnv) (sel : Select) (tup : List Row) : Proj → Val
  | .col src c | .colAs src c _ => (tup.getD src []).col c
  | .present src c subj b _ =>
    ((TV.ofBool (decide ((tup.getD src []).col c ≠ .null))).and
      (b.eval db (sel.benv env subj tup))).toVal
  | .named b _ => (b.eval db (sel.benv env sel.subj tup)).toVal
  | .one _ => .int 1
  | .count _ => .null

def Proj.isCount : Proj → Bool
  | .count _ => true
  | _ => false

/-- The elements of a list with one per key, the first of each, in order;
`seen` holds the keys already kept. -/
def dedupBy {α β} [DecidableEq β] (k : α → β) : List β → List α → List α
  | _, [] => []
  | seen, x :: xs =>
    if seen.contains (k x) then dedupBy k seen xs else x :: dedupBy k (k x :: seen) xs

/-- What `SELECT DISTINCT` compares of a tuple: the key of each projected
value, so `NULL` equals `NULL` and numbers compare by value. -/
def Select.rowKey (db : DB) (env : QEnv) (sel : Select) (tup : List Row) : List Key :=
  sel.projs.map fun p => (p.eval db env sel tup).key

/-- The kept tuples of a `SELECT DISTINCT` with one per distinct projected
tuple, the first in table order; of any other `SELECT`, all of them. -/
def Select.dedup (db : DB) (env : QEnv) (sel : Select) (tups : List (List Row)) :
    List (List Row) :=
  if sel.distinct then dedupBy (sel.rowKey db env) [] tups else tups

/-- The tuples a `SELECT` returns rows of, before `LIMIT` and `OFFSET`: kept,
made distinct, and sorted. -/
def Select.sorted (db : DB) (env : QEnv) (sel : Select) : List (List Row) :=
  (sel.dedup db env (sel.kept db env)).mergeSort (orderLe sel.order)

/-- The result rows of a `SELECT`. `COUNT(*)` returns one row holding the
number of kept tuples. -/
def Select.eval (db : DB) (env : QEnv) (sel : Select) : List (List Val) :=
  if sel.projs.any Proj.isCount then
    sel.window env.params [[.int (sel.kept db env).length]]
  else
    (sel.window env.params (sel.sorted db env)).map fun tup =>
      sel.projs.map (·.eval db env sel tup)

/-- The `ok` of a guard statement: whether a row with the bound id passes `b`. -/
def guardEval (db : DB) (env : QEnv) (tbl : Table) (key : Col) (b : SqlB) : Val :=
  (TV.ofBool ((db tbl).any fun r =>
    (Val.eq3 (r.col key) (env.params.getD 0 .null)).isTrue
      && (b.eval db (env.benv r [])).isTrue)).toVal

/-- The columns of an image statement. -/
def imageEval (db : DB) (env : QEnv) (cols : List (SqlB × Name)) : List Val :=
  cols.map fun p => (p.1.eval db (env.benv env.image [])).toVal

/-- The policy columns of the viewer statement for the session's user row
`u`: the subject and the viewer are both `u`. -/
def ViewerStmt.extraVals (db : DB) (consts : Nat → Val) (v : ViewerStmt) (u : Row) : List Val :=
  v.extra.map fun p =>
    (p.1.eval db { subj := u, locals := [], viewerId := u.col v.idCol, viewerRow := u,
                   consts }).toVal

/-- The result rows of the statements that answer policy questions and load
rows. The viewer statement and the runtime's statements read the runtime's
tables and are not evaluated here. -/
def Stmt.rows (db : DB) (env : QEnv) : Stmt → Option (List (List Val))
  | .select s => some (s.eval db env)
  | .guard tbl key b _ => some [[guardEval db env tbl key b]]
  | .image _ cols => some [imageEval db env cols]
  | _ => none

/-! ## Evaluation equations -/

/-- `LIMIT 1` does not change `EXISTS`. -/
theorem exists_limit_one {α} (l : List α) (p : α → Bool) :
    (!((l.filter p).take 1).isEmpty) = l.any p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x
    · simp [List.filter, h]
    · simpa [List.filter, h] using ih

section
variable (db : DB) (ρ : BEnv)
@[simp] theorem SqlB.eval_tt : SqlB.tt.eval db ρ = .tt := rfl
@[simp] theorem SqlB.eval_ff : SqlB.ff.eval db ρ = .ff := rfl
@[simp] theorem SqlB.eval_cmp (a b : Term) (op : CmpOp) :
    (SqlB.cmp a op b).eval db ρ = op.eval (a.eval ρ) (b.eval ρ) := rfl
@[simp] theorem SqlB.eval_inList (a : Term) (xs : List Term) :
    (SqlB.inList a xs).eval db ρ = Val.in3 (a.eval ρ) (xs.map (·.eval ρ)) := rfl
@[simp] theorem SqlB.eval_truthy (a : Term) :
    (SqlB.truthy a).eval db ρ = Val.eq3 (a.eval ρ) (.int 1) := rfl
@[simp] theorem SqlB.eval_isNull (a : Term) (neg : Bool) :
    (SqlB.isNull a neg).eval db ρ = .ofBool (decide (a.eval ρ = .null) != neg) := rfl
@[simp] theorem SqlB.eval_exist (t : Table) (c : SqlB) :
    (SqlB.exist t c).eval db ρ
      = .ofBool ((db t).any (fun r => (c.eval db (ρ.push r)).isTrue)) := by
  simp only [SqlB.eval]
  rw [exists_limit_one]
@[simp] theorem SqlB.eval_viewerPresent :
    SqlB.viewerPresent.eval db ρ = .ofBool (decide (ρ.viewerId ≠ .null)) := rfl
@[simp] theorem SqlB.eval_and (a b : SqlB) :
    (SqlB.and a b).eval db ρ = (a.eval db ρ).and (b.eval db ρ) := rfl
@[simp] theorem SqlB.eval_or (a b : SqlB) :
    (SqlB.or a b).eval db ρ = (a.eval db ρ).or (b.eval db ρ) := rfl
@[simp] theorem SqlB.eval_not (a : SqlB) : (SqlB.not a).eval db ρ = (a.eval db ρ).not := rfl
end

/-- A relational `EXISTS` asks whether any row of its table passes its filter
and its policy boolean. -/
theorem SqlPredicate.eval_exists (db : DB) (env : QEnv) (tbl : Table) (p : SqlPredicate) (pol : SqlB)
    (neg : Bool) (srcs : List Row) :
    (SqlPredicate.exists tbl p pol neg).eval db env srcs
      = .ofBool (((db tbl).any fun r =>
          (p.eval db env (srcs ++ [r])).isTrue && (pol.eval db (env.benv r [])).isTrue) != neg) := by
  simp only [SqlPredicate.eval]
  rw [exists_limit_one]

/-! ## Pages -/

/-- `LIMIT l OFFSET o` of a result list. -/
def window {α} (o l : Nat) (xs : List α) : List α := (xs.drop o).take l

/-- With both counts, `Select.window` is `window`. -/
theorem Select.window_eq {α} (sel : Select) (params : List Val) (rows : List α) {o l : Nat}
    (ho : sel.offset.bind (·.count params) = some o)
    (hl : sel.limit.bind (·.count params) = some l) :
    sel.window params rows = Noon.window o l rows := by
  simp [Select.window, ho, hl, Noon.window]

/-- A page holds at most `LIMIT` rows. -/
theorem window_length_le {α} (o l : Nat) (xs : List α) : (window o l xs).length ≤ l := by
  simp only [window, List.length_take]
  omega

/-- Every row of a page is a row of the list. -/
theorem window_subset {α} {o l : Nat} {xs : List α} {x : α} (h : x ∈ window o l xs) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- A page of a sorted list is sorted. -/
theorem window_sorted {α} {r : α → α → Prop} {o l : Nat} {xs : List α} (h : xs.Pairwise r) :
    (window o l xs).Pairwise r :=
  (h.sublist (List.drop_sublist o xs)).sublist (List.take_sublist l _)

/-- Pages `0, 1, …, k - 1` of `n` rows each, one after another, are the
first `k * n` rows of the list. -/
theorem window_pages_partition {α} (n : Nat) (xs : List α) :
    ∀ k : Nat, (List.range k).flatMap (fun p => window (p * n) n xs) = xs.take (k * n)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, window_pages_partition n xs k]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, window]
    rw [Nat.succ_mul, List.take_add]

/-- Every row `Select.window` returns is a row of its list. -/
theorem Select.mem_window {α} {sel : Select} {params : List Val} {rows : List α} {x : α}
    (h : x ∈ sel.window params rows) : x ∈ rows := by
  simp only [Select.window] at h
  split at h <;> split at h <;>
    first
    | exact h
    | exact List.mem_of_mem_take h
    | exact List.mem_of_mem_drop h
    | exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem mem_dedupBy {α β} [DecidableEq β] {k : α → β} :
    ∀ {l : List α} {seen : List β} {x : α}, x ∈ dedupBy k seen l → x ∈ l
  | [], _, _, h => by simp [dedupBy] at h
  | y :: ys, seen, x, h => by
    simp only [dedupBy] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupBy h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupBy h)

/-- Every tuple a `SELECT` returns rows of is a kept tuple. -/
theorem Select.mem_sorted {db : DB} {env : QEnv} {sel : Select} {tup : List Row}
    (h : tup ∈ sel.sorted db env) : tup ∈ sel.kept db env := by
  simp only [Select.sorted, List.mem_mergeSort, Select.dedup] at h
  split at h
  · exact mem_dedupBy h
  · exact h

@[simp] theorem TV.toVal_ofBool (b : Bool) : (TV.ofBool b).toVal = .int (if b then 1 else 0) := by
  cases b <;> rfl

end Noon
