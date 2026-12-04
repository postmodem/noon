import Noon.Value

/-
Statement terms: scalar terms and the SQL booleans of policy positions.
Tables and columns are interned names, and a row alias is its depth in the
enclosing `FROM` clauses.
-/
namespace Noon

/-- A table, as an interned name. -/
abbrev Table := Nat

/-- A column, as its position in the table's rows; column 0 is `id` (or
`entity_id`). -/
abbrev Col := Nat

/-- A scalar term. -/
inductive Term where
  /-- A column of the row under an alias. -/
  | col (alias : Nat) (c : Col)
  /-- The viewer id bind, `NULL` for a public request. -/
  | viewer
  | param (i : Nat)
  | lit (x : Val)
  deriving DecidableEq, Repr

inductive CmpOp where
  | eq | ne | is | isNot | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- A SQL boolean. -/
inductive SqlB where
  | tt
  | ff
  | cmp (a : Term) (op : CmpOp) (b : Term)
  | inList (a : Term) (xs : List Term)
  /-- `a IS NULL`, or `a IS NOT NULL` when `neg`. -/
  | isNull (a : Term) (neg : Bool)
  /-- A `Bool` term that is true. -/
  | truthy (a : Term)
  /-- `? IS NOT NULL` on the viewer id. -/
  | viewerPresent
  /-- `EXISTS (SELECT 1 FROM t AS p WHERE c LIMIT 1)`; `p` is the next alias. -/
  | exist (t : Table) (c : SqlB)
  | and (a b : SqlB)
  | or (a b : SqlB)
  | not (a : SqlB)
  deriving DecidableEq, Repr

end Noon
