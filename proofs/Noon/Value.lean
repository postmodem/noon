import Noon.Bytes

/-
SQL values as SQLite stores them in `STRICT` tables and receives them as
binds, three-valued logic, and comparison: `NULL`, then `INTEGER` and `REAL`
compared numerically with each other, then `TEXT` in byte order.
-/
namespace Noon

/-- An exact `REAL`: `m * 2 ^ e`. Every finite double is one. -/
structure Dyadic where
  m : Int
  e : Int
  deriving DecidableEq, Repr, Inhabited

namespace Dyadic

def ofInt (n : Int) : Dyadic := ⟨n, 0⟩

def normAux : Nat → Int → Int → Dyadic
  | 0, m, e => ⟨m, e⟩
  | fuel + 1, m, e => if m % 2 = 0 then normAux fuel (m / 2) (e + 1) else ⟨m, e⟩

/-- The one representation of a number: an odd mantissa, or `0 * 2 ^ 0`, so
`-0.0` and `0.0` are the same value. -/
def norm (d : Dyadic) : Dyadic :=
  if d.m = 0 then ⟨0, 0⟩ else normAux d.m.natAbs d.m d.e

/-- `d * 2 ^ (-k)` as an integer, for `k ≤ d.e`. -/
def scaled (d : Dyadic) (k : Int) : Int := d.m * 2 ^ (d.e - k).toNat

/-- Numeric `<`, on a common exponent. -/
def lt (a b : Dyadic) : Bool :=
  let k := min a.e b.e
  decide (a.scaled k < b.scaled k)

end Dyadic

/-- A SQLite value: `NULL`, `INTEGER`, `REAL`, or `TEXT` as its UTF-8 bytes.
`Bool` columns hold the integers 0 and 1 and `Instant` columns hold
milliseconds. -/
inductive Val where
  | null
  | int (i : Int)
  | real (d : Dyadic)
  | text (s : Bytes)
  deriving DecidableEq, Repr, Inhabited

/-- What comparison sees of a value: numbers by their numeric value, whatever
their storage class. -/
inductive Key where
  | null
  | num (d : Dyadic)
  | text (s : Bytes)
  deriving DecidableEq, Repr

/-- SQL truth values. -/
inductive TV where
  | tt
  | ff
  | unk
  deriving DecidableEq, Repr

namespace TV

def and : TV → TV → TV
  | ff, _ => ff
  | _, ff => ff
  | tt, tt => tt
  | _, _ => unk

def or : TV → TV → TV
  | tt, _ => tt
  | _, tt => tt
  | ff, ff => ff
  | _, _ => unk

def not : TV → TV
  | tt => ff
  | ff => tt
  | unk => unk

def ofBool (b : Bool) : TV := if b then tt else ff

/-- What a `WHERE` clause keeps, and what a result column reads as `1`. -/
def isTrue : TV → Bool
  | tt => true
  | _ => false

end TV

namespace Val

def key : Val → Key
  | null => .null
  | int i => .num (Dyadic.norm ⟨i, 0⟩)
  | real d => .num d.norm
  | text s => .text s

/-- `a IS b`: both `NULL`, or equal numbers, or equal `TEXT`. -/
def same (a b : Val) : Bool := decide (a.key = b.key)

/-- SQLite's order: `NULL`, then numbers, then `TEXT` by the bytes of UTF-8
(`COLLATE BINARY`). -/
def lt (a b : Val) : Bool :=
  match a.key, b.key with
  | .null, .null => false
  | .null, _ => true
  | _, .null => false
  | .num x, .num y => x.lt y
  | .num _, .text _ => true
  | .text _, .num _ => false
  | .text x, .text y => decide (x < y)

/-- The value `node:sqlite` binds for an integer argument: a `REAL`. -/
def bindInt (n : Int) : Val := .real (Dyadic.ofInt n)

end Val

inductive CmpOp where
  | eq | ne | is | isNot | lt | le | gt | ge
  deriving DecidableEq, Repr

namespace CmpOp

/-- The comparison on two values, two-valued: what `IS`, `IS NOT`, and the
ordered operators on non-`NULL` values answer. -/
def holds (op : CmpOp) (a b : Val) : Bool :=
  match op with
  | .eq | .is => a.same b
  | .ne | .isNot => !a.same b
  | .lt => a.lt b
  | .le => !b.lt a
  | .gt => b.lt a
  | .ge => !a.lt b

/-- The comparison as SQL evaluates it: `IS` and `IS NOT` are two-valued, and
the others are unknown when a side is `NULL`. -/
def eval (op : CmpOp) (a b : Val) : TV :=
  match op with
  | .is | .isNot => .ofBool (op.holds a b)
  | _ => if a = .null ∨ b = .null then .unk else .ofBool (op.holds a b)

end CmpOp

namespace Val

/-- `a = b`. -/
def eq3 (a b : Val) : TV := CmpOp.eq.eval a b

/-- `x IN (a, b, …)` is `x = a OR x = b OR …`. -/
def in3 (x : Val) : List Val → TV
  | [] => .ff
  | y :: ys => (eq3 x y).or (in3 x ys)

end Val

namespace TV

@[simp] theorem ofBool_true : ofBool true = tt := rfl
@[simp] theorem ofBool_false : ofBool false = ff := rfl
@[simp] theorem isTrue_tt : tt.isTrue = true := rfl
@[simp] theorem isTrue_ff : ff.isTrue = false := rfl
@[simp] theorem isTrue_unk : unk.isTrue = false := rfl
@[simp] theorem isTrue_ofBool (b : Bool) : (ofBool b).isTrue = b := by cases b <;> rfl
@[simp] theorem ofBool_ne_unk (b : Bool) : ofBool b ≠ unk := by cases b <;> simp [ofBool]
@[simp] theorem ofBool_inj (a b : Bool) : (ofBool a = ofBool b) ↔ a = b := by
  cases a <;> cases b <;> simp [ofBool]
@[simp] theorem ofBool_eq_tt (a : Bool) : (ofBool a = tt) ↔ a = true := by
  cases a <;> simp [ofBool]
@[simp] theorem ofBool_eq_ff (a : Bool) : (ofBool a = ff) ↔ a = false := by
  cases a <;> simp [ofBool]
@[simp] theorem and_ofBool (a b : Bool) : (ofBool a).and (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem or_ofBool (a b : Bool) : (ofBool a).or (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem not_ofBool (a : Bool) : (ofBool a).not = ofBool (!a) := by cases a <;> rfl
@[simp] theorem ff_and (a : TV) : ff.and a = ff := by cases a <;> rfl
@[simp] theorem and_ff (a : TV) : a.and ff = ff := by cases a <;> rfl
@[simp] theorem tt_and (a : TV) : tt.and a = a := by cases a <;> rfl
@[simp] theorem and_tt (a : TV) : a.and tt = a := by cases a <;> rfl
@[simp] theorem ff_or (a : TV) : ff.or a = a := by cases a <;> rfl
@[simp] theorem or_ff (a : TV) : a.or ff = a := by cases a <;> rfl
@[simp] theorem tt_or (a : TV) : tt.or a = tt := by cases a <;> rfl
@[simp] theorem or_tt (a : TV) : a.or tt = tt := by cases a <;> rfl
@[simp] theorem not_not (a : TV) : a.not.not = a := by cases a <;> rfl
theorem and_assoc (a b c : TV) : (a.and b).and c = a.and (b.and c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem or_assoc (a b c : TV) : (a.or b).or c = a.or (b.or c) := by
  cases a <;> cases b <;> cases c <;> rfl
@[simp] theorem isTrue_and (a b : TV) : (a.and b).isTrue = (a.isTrue && b.isTrue) := by
  cases a <;> cases b <;> rfl
@[simp] theorem isTrue_or (a b : TV) : (a.or b).isTrue = (a.isTrue || b.isTrue) := by
  cases a <;> cases b <;> rfl

end TV

namespace Val

@[simp] theorem key_eq_null {a : Val} : a.key = .null ↔ a = null := by
  cases a <;> simp [key]

@[simp] theorem same_refl (a : Val) : a.same a = true := by simp [same]

theorem same_symm (a b : Val) : a.same b = b.same a := by
  simp only [same]
  exact decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

theorem same_trans {a b c : Val} (h1 : a.same b = true) (h2 : b.same c = true) :
    a.same c = true := by
  simp only [same, decide_eq_true_eq] at *
  exact h1.trans h2

@[simp] theorem same_null_right (a : Val) : a.same null = decide (a = null) := by
  have h : (null : Val).key = Key.null := rfl
  simp only [same, h]
  exact decide_eq_decide.mpr key_eq_null

@[simp] theorem same_null_left (a : Val) : null.same a = decide (a = null) := by
  rw [same_symm, same_null_right]

theorem ne_null_of_same {a b : Val} (h : a.same b = true) (ha : a ≠ null) : b ≠ null := by
  intro hb
  subst hb
  simp at h
  exact ha h

@[simp] theorem eq3_null_right (a : Val) : eq3 a null = .unk := by
  simp [eq3, CmpOp.eval]

@[simp] theorem eq3_null_left (a : Val) : eq3 null a = .unk := by
  simp [eq3, CmpOp.eval]

theorem eq3_of_ne_null {a b : Val} (ha : a ≠ null) (hb : b ≠ null) :
    eq3 a b = .ofBool (a.same b) := by
  simp [eq3, CmpOp.eval, CmpOp.holds, ha, hb]

/-- `a = b` is true exactly when `a` is not `NULL` and the two are the same. -/
@[simp] theorem isTrue_eq3 (a b : Val) :
    (eq3 a b).isTrue = (decide (a ≠ null) && a.same b) := by
  by_cases ha : a = null
  · subst ha
    simp
  · by_cases hb : b = null
    · subst hb
      simp [ha]
    · simp [eq3_of_ne_null ha hb, ha]

/-- `x IN (…)` is true exactly when `x` is not `NULL` and the same as a member. -/
@[simp] theorem isTrue_in3 (x : Val) (ys : List Val) :
    (in3 x ys).isTrue = (decide (x ≠ null) && ys.any (x.same ·)) := by
  induction ys with
  | nil => simp [in3]
  | cons y ys ih =>
    simp only [in3, TV.isTrue_or, ih, isTrue_eq3, List.any_cons]
    cases decide (x ≠ null) <;> simp

end Val

namespace CmpOp

theorem eval_of_ne_null {op : CmpOp} {a b : Val} (ha : a ≠ .null) (hb : b ≠ .null) :
    op.eval a b = .ofBool (op.holds a b) := by
  cases op <;> simp [eval, ha, hb]

@[simp] theorem eval_is (a b : Val) : CmpOp.is.eval a b = .ofBool (a.same b) := rfl
@[simp] theorem eval_isNot (a b : Val) : CmpOp.isNot.eval a b = .ofBool (!a.same b) := rfl

end CmpOp

/-- A literal: a string or unit enum variant, an integer, or a `Bool`. -/
inductive Lit where
  | str (s : Bytes)
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

def Lit.val : Lit → Val
  | .str s => .text s
  | .int n => .int n
  | .bool b => .int (if b then 1 else 0)

theorem Lit.val_ne_null (x : Lit) : x.val ≠ .null := by
  cases x <;> simp [Lit.val]

/-- A table, as an interned name. -/
abbrev Table := Name

/-- A column, as an interned name. -/
abbrev Col := Name

/-- A row: its columns by name. A column the row does not list is `NULL`. -/
abbrev Row := List (Col × Val)

def Row.col (r : Row) (c : Col) : Val :=
  match r.find? (fun p => p.1 == c) with
  | some p => p.2
  | none => .null

/-- A finite database: each table is a list of rows. -/
abbrev DB := Table → List Row

@[simp] theorem Row.col_nil (c : Col) : Row.col [] c = .null := rfl

end Noon
