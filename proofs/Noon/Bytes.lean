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

end Noon
