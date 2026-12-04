import Noon.Bytes

/-
SQL values, three-valued logic, and comparison under `COLLATE BINARY`.
-/
namespace Noon

/-- A SQLite value of a `STRICT` table: `NULL`, `INTEGER`, or `TEXT`. `Bool`
columns are the integers 0 and 1, and `TEXT` is its UTF-8 bytes. -/
inductive Val where
  | null
  | int (i : Int)
  | text (s : Bytes)
  deriving DecidableEq, Repr, Inhabited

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

/-- What a `WHERE` clause keeps. -/
def isTrue : TV → Bool
  | tt => true
  | _ => false

end TV

namespace Val

/-- `a = b`: unknown when either side is `NULL`, otherwise equality of the
stored values. `TEXT` compares bytewise. -/
def eq3 (a b : Val) : TV :=
  match a, b with
  | null, _ => .unk
  | _, null => .unk
  | a, b => .ofBool (a = b)

/-- SQLite's storage-class order: `INTEGER` sorts before `TEXT`, and `TEXT`
compares by the byte order of UTF-8. -/
def lt (a b : Val) : Bool :=
  match a, b with
  | int x, int y => x < y
  | int _, text _ => true
  | text x, text y => x < y
  | _, _ => false

/-- `a < b`: unknown when either side is `NULL`. -/
def lt3 (a b : Val) : TV :=
  match a, b with
  | null, _ => .unk
  | _, null => .unk
  | a, b => .ofBool (lt a b)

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
@[simp] theorem isTrue_not_ofBool (a : Bool) : (ofBool a).not.isTrue = !a := by
  cases a <;> rfl
@[simp] theorem ff_and (a : TV) : ff.and a = ff := by cases a <;> rfl
@[simp] theorem and_ff (a : TV) : a.and ff = ff := by cases a <;> rfl
@[simp] theorem tt_and (a : TV) : tt.and a = a := by cases a <;> rfl
@[simp] theorem and_tt (a : TV) : a.and tt = a := by cases a <;> rfl
@[simp] theorem ff_or (a : TV) : ff.or a = a := by cases a <;> rfl
@[simp] theorem or_ff (a : TV) : a.or ff = a := by cases a <;> rfl
@[simp] theorem tt_or (a : TV) : tt.or a = tt := by cases a <;> rfl
@[simp] theorem or_tt (a : TV) : a.or tt = tt := by cases a <;> rfl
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

@[simp] theorem eq3_null_right (a : Val) : eq3 a null = .unk := by cases a <;> rfl
@[simp] theorem eq3_null_left (a : Val) : eq3 null a = .unk := rfl

theorem eq3_of_ne_null {a b : Val} (ha : a ≠ null) (hb : b ≠ null) :
    eq3 a b = .ofBool (a = b) := by
  cases a <;> cases b <;> simp_all [eq3]

/-- `a = b` is true exactly when both sides are non-`NULL` and equal. -/
@[simp] theorem isTrue_eq3 (a b : Val) : (eq3 a b).isTrue = (a ≠ null && a = b) := by
  cases a <;> cases b <;> simp [eq3, TV.isTrue, TV.ofBool]
  all_goals (split <;> simp_all)

end Val

end Noon
