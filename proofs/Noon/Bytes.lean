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

/-- The name table of a program: entry `i` is the UTF-8 text of name `i`. -/
abbrev Names := List Bytes

/-- The text of an interned name. A name outside the table has no text. -/
def Names.text (names : Names) (n : Name) : Bytes := names.getD n []

/-- The UTF-8 bytes of a string. -/
def Bytes.ofString (s : String) : Bytes := s.toUTF8.toList

end Noon
