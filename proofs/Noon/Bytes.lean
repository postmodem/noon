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

end Noon
