import Noon.Stmt

/-
Evaluation of scalar terms, SQL booleans with correlated
`EXISTS (SELECT 1 FROM t AS a WHERE … LIMIT 1)`, and the statement shapes a
policy boolean appears in: a standalone guard, a fused point check, the
policy-join slice, and the filter slice.
-/
namespace Noon

/-- A positional row: column 0 is `id` (or `entity_id`). -/
abbrev Row := List Val

/-- A finite database: each table is a list of rows. -/
abbrev DB := Table → List Row

def Row.col (r : Row) (c : Col) : Val := r.getD c .null

/-- What a statement can see: the rows bound by enclosing `FROM` clauses
(outermost first; alias `k` is `rows[k]`), the viewer id bind (`NULL` for a
public request), and the other binds. -/
structure SEnv where
  rows : List Row
  viewer : Val
  params : List Val

def SEnv.push (ρ : SEnv) (r : Row) : SEnv := { ρ with rows := ρ.rows ++ [r] }

def Term.eval (ρ : SEnv) : Term → Val
  | .col a c => (ρ.rows.getD a []).col c
  | .viewer => ρ.viewer
  | .param i => ρ.params.getD i .null
  | .lit x => x

def CmpOp.eval (op : CmpOp) (a b : Val) : TV :=
  match op with
  | .eq => Val.eq3 a b
  | .ne => (Val.eq3 a b).not
  | .is => .ofBool (a = b)
  | .isNot => .ofBool (a ≠ b)
  | .lt => Val.lt3 a b
  | .le => (Val.lt3 b a).not
  | .gt => Val.lt3 b a
  | .ge => (Val.lt3 a b).not

/-- `x IN (a, b, …)` is `x = a OR x = b OR …`. -/
def inEval (x : Val) : List Val → TV
  | [] => .ff
  | y :: ys => (Val.eq3 x y).or (inEval x ys)

def SqlB.eval (db : DB) : SqlB → SEnv → TV
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .cmp a op b, ρ => op.eval (a.eval ρ) (b.eval ρ)
  | .inList a xs, ρ => inEval (a.eval ρ) (xs.map (·.eval ρ))
  | .isNull a neg, ρ => .ofBool ((a.eval ρ = .null) != neg)
  | .truthy a, ρ => Val.eq3 (a.eval ρ) (.int 1)
  | .viewerPresent, ρ => .ofBool (ρ.viewer ≠ .null)
  | .exist t c, ρ =>
    -- the subquery returns at most one row (`LIMIT 1`); `EXISTS` asks whether it returned any
    .ofBool (!(((db t).filter (fun r => (c.eval db (ρ.push r)).isTrue)).take 1).isEmpty)
  | .and a b, ρ => (a.eval db ρ).and (b.eval db ρ)
  | .or a b, ρ => (a.eval db ρ).or (b.eval db ρ)
  | .not a, ρ => (a.eval db ρ).not

/-! ## Statement shapes -/

/-- `SELECT <b> AS ok` with no `FROM`: a standalone guard. -/
def guardSelect (db : DB) (b : SqlB) (viewer : Val) (params : List Val) : TV :=
  b.eval db ⟨[], viewer, params⟩

/-- `SELECT t.*, <b₁> AS …, <b₂> AS … FROM tbl AS t WHERE t.id = ?`: the fused
point check. Each returned row carries one truth value per question. -/
def pointSelect (db : DB) (tbl : Table) (id : Val) (qs : List SqlB) (viewer : Val) :
    List (Row × List TV) :=
  ((db tbl).filter (fun r => (Val.eq3 (r.col 0) id).isTrue)).map
    (fun r => (r, qs.map (fun q => q.eval db ⟨[r], viewer, []⟩)))

/-- `SELECT t.* FROM pt AS p1 JOIN tbl AS t ON t.<sc> = p1.<jc> WHERE <w>`: the
policy-join slice, as the bag of `t` rows in nested-loop order (`p1` is alias
0 and `t` is alias 1 in `w`). `ORDER BY` is applied afterwards. -/
def joinSelect (db : DB) (pt tbl : Table) (jc sc : Col) (w : SqlB) (viewer : Val) : List Row :=
  (db pt).flatMap (fun p =>
    (db tbl).filter (fun t =>
      (Val.eq3 (t.col sc) (p.col jc)).isTrue && (w.eval db ⟨[p, t], viewer, []⟩).isTrue))

/-- `SELECT t.* FROM tbl AS t WHERE <w>`: the correlated-`EXISTS` slice. -/
def filterSelect (db : DB) (tbl : Table) (w : SqlB) (viewer : Val) : List Row :=
  (db tbl).filter (fun t => (w.eval db ⟨[t], viewer, []⟩).isTrue)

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

@[simp] theorem SqlB.eval_exist (db : DB) (t : Table) (c : SqlB) (ρ : SEnv) :
    (SqlB.exist t c).eval db ρ
      = .ofBool ((db t).any (fun r => (c.eval db (ρ.push r)).isTrue)) := by
  simp only [SqlB.eval]
  rw [exists_limit_one]

/-- `x IN (…)` is true exactly when `x` is non-`NULL` and equal to a member. -/
@[simp] theorem isTrue_inEval (x : Val) (ys : List Val) :
    (inEval x ys).isTrue = (x ≠ .null && ys.contains x) := by
  induction ys with
  | nil => simp [inEval]
  | cons y ys ih =>
    simp only [inEval, TV.isTrue_or, ih, Val.isTrue_eq3, List.contains_cons]
    by_cases hx : x = Val.null <;> by_cases hxy : x = y <;> simp_all

section
variable (db : DB) (ρ : SEnv)
@[simp] theorem SqlB.eval_tt : SqlB.tt.eval db ρ = .tt := rfl
@[simp] theorem SqlB.eval_ff : SqlB.ff.eval db ρ = .ff := rfl
@[simp] theorem SqlB.eval_cmp (a b : Term) (op : CmpOp) :
    (SqlB.cmp a op b).eval db ρ = op.eval (a.eval ρ) (b.eval ρ) := rfl
@[simp] theorem SqlB.eval_inList (a : Term) (xs : List Term) :
    (SqlB.inList a xs).eval db ρ = inEval (a.eval ρ) (xs.map (·.eval ρ)) := rfl
@[simp] theorem SqlB.eval_isNull (a : Term) (neg : Bool) :
    (SqlB.isNull a neg).eval db ρ = .ofBool ((a.eval ρ = .null) != neg) := rfl
@[simp] theorem SqlB.eval_truthy (a : Term) :
    (SqlB.truthy a).eval db ρ = Val.eq3 (a.eval ρ) (.int 1) := rfl
@[simp] theorem SqlB.eval_viewerPresent :
    SqlB.viewerPresent.eval db ρ = .ofBool (ρ.viewer ≠ .null) := rfl
@[simp] theorem SqlB.eval_and (a b : SqlB) :
    (SqlB.and a b).eval db ρ = (a.eval db ρ).and (b.eval db ρ) := rfl
@[simp] theorem SqlB.eval_or (a b : SqlB) :
    (SqlB.or a b).eval db ρ = (a.eval db ρ).or (b.eval db ρ) := rfl
@[simp] theorem SqlB.eval_not (a : SqlB) : (SqlB.not a).eval db ρ = (a.eval db ρ).not := rfl
end

end Noon
