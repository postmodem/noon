/-
Byte strings and interned names. A per-app module holds its statement texts,
DDL text, and literals as UTF-8 byte lists and its identifiers as indices
into a name table, so kernel evaluation never reduces a `String`.
-/
namespace Noon

/-- A UTF-8 byte string. -/
abbrev Bytes := List UInt8

/-- An interned name: an index into a program's name table. -/
abbrev Name := Nat

/-- The name table of a program, in chunks of 64: the UTF-8 text of name `n`
is entry `n % 64` of chunk `n / 64`, so a lookup walks at most `n / 64 + 64`
list cells. -/
abbrev Names := List (List Bytes)

/-- The text of an interned name. A name outside the table has no text. -/
def Names.text (names : Names) (n : Name) : Bytes :=
  (names.getD (n / 64) []).getD (n % 64) []

/-- The UTF-8 bytes of a string. -/
def Bytes.ofString (s : String) : Bytes := s.toUTF8.toList

/-- `b!"text"` is the byte list of a string literal, written out when the
file is elaborated. -/
macro:max "b!" s:str : term => do
  let elems ← s.getString.toUTF8.toList.toArray.mapM fun b =>
    `(($(Lean.quote b.toNat) : UInt8))
  `(([$elems,*] : Bytes))

def decimalAux : Nat → Nat → Bytes → Bytes
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 10 then (48 + n).toUInt8 :: acc
    else decimalAux fuel (n / 10) ((48 + n % 10).toUInt8 :: acc)

/-- The decimal digits of `n` followed by `acc`. -/
def Bytes.natInto (n : Nat) (acc : Bytes) : Bytes := decimalAux (n + 1) n acc

/-- The decimal form of `i` followed by `acc`. -/
def Bytes.intInto (i : Int) (acc : Bytes) : Bytes :=
  match i with
  | .ofNat n => Bytes.natInto n acc
  | .negSucc n => 45 :: Bytes.natInto (n + 1) acc

/-- `sep`-separated concatenation of `f x` for each `x`, followed by `acc`. -/
def Bytes.joinInto {α} (sep : Bytes) (f : α → Bytes → Bytes) : List α → Bytes → Bytes
  | [], acc => acc
  | [x], acc => f x acc
  | x :: xs, acc => f x (sep ++ Bytes.joinInto sep f xs acc)

/-- Tail-recursive byte-list equality, avoiding O(L)-deep `decide` proof terms
in kernel evaluation. -/
def Bytes.eqb : Bytes → Bytes → Bool
  | [], [] => true
  | x :: xs, y :: ys => if x == y then Bytes.eqb xs ys else false
  | _, _ => false

theorem Bytes.eqb_iff_eq : ∀ (a b : Bytes), Bytes.eqb a b = true ↔ a = b
  | [], [] => by simp [Bytes.eqb]
  | [], _ :: _ => by simp [Bytes.eqb]
  | _ :: _, [] => by simp [Bytes.eqb]
  | x :: xs, y :: ys => by
    simp only [Bytes.eqb]
    by_cases h : (x == y) = true
    · have hxy : x = y := beq_iff_eq.mp h
      subst hxy
      simp [eqb_iff_eq]
    · have hne : x ≠ y := fun heq => h (beq_iff_eq.mpr heq)
      simp [h, hne]

/-- Tail-recursive equality of an optional byte list with an expected one. -/
def Bytes.optEqb : Option Bytes → Bytes → Bool
  | some a, b => Bytes.eqb a b
  | none, _ => false

theorem Bytes.optEqb_iff {o : Option Bytes} {b : Bytes} :
    Bytes.optEqb o b = true ↔ o = some b := by
  cases o with
  | none => simp [Bytes.optEqb]
  | some a => simp [Bytes.optEqb, Bytes.eqb_iff_eq]

end Noon
