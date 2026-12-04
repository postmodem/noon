/-
The model of `OrderKey` (`src/order_key.rs`, `runtime/core.mjs`): base-62
keys with a variable-length integer head, compared by code point. `D` holds
the algorithm over digit lists, and the string functions decode, call it,
and encode.
-/
namespace Noon
namespace OrderKey

/-- A trap raised by `OrderKey` functions. -/
inductive Trap where
  /-- An argument is empty or has a character outside `0-9A-Za-z`. -/
  | invalidOrderKey
  /-- No key lies in the requested range. -/
  | invalidOrderKeyRange
  deriving DecidableEq, Repr

/-- The trap name as the runtime reports it. -/
def Trap.name : Trap → String
  | .invalidOrderKey => "InvalidOrderKey"
  | .invalidOrderKeyRange => "InvalidOrderKeyRange"

/-- A key as base-62 digit values, most significant first. -/
abbrev Digits := List Nat

namespace D

/-- Digits a head announces: `0`..`9` none, `A`..`Z` 26..1, `a`..`z` 1..26. -/
def headDigits (h : Nat) : Nat :=
  if h ≤ 9 then 0 else if h ≤ 35 then 36 - h else h - 35

structure Split where
  int : Digits
  frac : Digits
  padded : Bool
  deriving Repr, DecidableEq

/-- Splits a key into its integer part (right-padded with `0` when the key is
short) and fraction. -/
def split (k : Digits) : Split :=
  let len := 1 + headDigits (k.headD 0)
  if k.length < len then
    { int := k ++ List.replicate (len - k.length) 0, frac := [], padded := true }
  else
    { int := k.take len, frac := k.drop len, padded := false }

/-- Increments a digit string with carry, or `none` when every digit is `z`. -/
def incDigits : Digits → Option Digits
  | [] => none
  | d :: ds =>
    match incDigits ds with
    | some ds' => some (d :: ds')
    | none => if d = 61 then none else some ((d + 1) :: List.replicate ds.length 0)

/-- Decrements a digit string with borrow, or `none` when every digit is `0`. -/
def decDigits : Digits → Option Digits
  | [] => none
  | d :: ds =>
    match decDigits ds with
    | some ds' => some (d :: ds')
    | none => if d = 0 then none else some ((d - 1) :: List.replicate ds.length 61)

/-- Next integer part, or `none` after `z` followed by 26 `z`. -/
def succ : Digits → Option Digits
  | [] => none
  | h :: t =>
    if h ≤ 9 then
      some (if h < 9 then [h + 1] else 10 :: List.replicate 26 0)
    else
      match incDigits t with
      | some t' => some (h :: t')
      | none =>
        if h ≥ 36 then
          if h = 61 then none else some ((h + 1) :: List.replicate (t.length + 1) 0)
        else if h = 35 then some [36, 0]
        else some ((h + 1) :: List.replicate (t.length + 1 - 2) 0)

/-- Previous integer part, or `none` below `0`. -/
def pred : Digits → Option Digits
  | [] => none
  | h :: t =>
    if h ≤ 9 then
      if h > 0 then some [h - 1] else none
    else
      match decDigits t with
      | some t' => some (h :: t')
      | none =>
        if h ≤ 35 then
          if h = 10 then some [9] else some ((h - 1) :: List.replicate (t.length + 1) 61)
        else if h = 36 then some [35, 61]
        else some ((h - 1) :: List.replicate (t.length + 1 - 2) 61)

/-- Shortest digit string above `lo`, formed digit by digit at the midpoint
(`mid_frac(lo, None)`). -/
def midOpen : Digits → Digits
  | [] => [31]
  | d :: rest => if 62 > d + 1 then [(d + 62) / 2] else d :: midOpen rest

/-- Shortest digit string strictly between `lo` and `hi`, formed digit by
digit at the midpoint (`mid_frac(lo, Some(hi))`). Running off the end of `hi`
traps as the index lookup does. -/
def midBounded : Digits → Digits → Except Trap Digits
  | _, [] => .error .invalidOrderKey
  | lo, dh :: hi =>
    let dl := lo.headD 0
    if dh > dl + 1 then .ok [(dl + dh) / 2]
    else if dh = dl then
      match midBounded lo.tail hi with
      | .ok m => .ok (dl :: m)
      | .error e => .error e
    else if hi ≠ [] then .ok [dh]
    else .ok (dl :: midOpen lo.tail)

def allZeros (l : Digits) : Bool := l.all (· == 0)

/-- `OrderKey.after(a)` on digits. -/
def after (a : Digits) : Digits :=
  match succ (split a).int with
  | some next => next
  | none => a ++ [31]

/-- `OrderKey.before(b)` on digits. -/
def before (b : Digits) : Except Trap Digits :=
  let pb := split b
  if pb.frac ≠ [] ∧ pb.padded = false then .ok pb.int
  else
    match pred pb.int with
    | some prev => .ok prev
    | none => .error .invalidOrderKeyRange

/-- `OrderKey.between(a, b)` on digits. -/
def between (a b : Digits) : Except Trap Digits :=
  if ¬ a < b then .error .invalidOrderKeyRange
  else if a.isPrefixOf b ∧ allZeros (b.drop a.length) then .error .invalidOrderKeyRange
  else
    let pa := split a
    let pb := split b
    if pa.int ≠ pb.int then
      match succ pa.int with
      | some next => if next < b then .ok next else .ok (pa.int ++ midOpen pa.frac)
      | none => .ok (pa.int ++ midOpen pa.frac)
    else
      match midBounded pa.frac pb.frac with
      | .ok m => .ok (pa.int ++ m)
      | .error e => .error e

end D

/- `OrderKey` on strings: base-62 ASCII keys compared by code point. -/

/-- The base-62 value of a character, or `none` outside `0-9A-Za-z`. -/
def b62Index (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 61)
  else none

/-- The character of a base-62 value. -/
def b62Char (i : Nat) : Char :=
  if i ≤ 9 then Char.ofNat (i + 48)
  else if i ≤ 35 then Char.ofNat (i + 55)
  else Char.ofNat (i + 61)

/-- The digits of a string of base-62 characters. -/
def digitsOf : List Char → Option Digits
  | [] => some []
  | c :: cs =>
    match b62Index c, digitsOf cs with
    | some d, some ds => some (d :: ds)
    | _, _ => none

/-- Validates a key and reads its digits. -/
def decode (k : String) : Except Trap Digits :=
  match digitsOf k.toList with
  | some (d :: ds) => .ok (d :: ds)
  | _ => .error .invalidOrderKey

def encode (ds : Digits) : String :=
  String.ofList (ds.map b62Char)

/-- `OrderKey.first`. -/
def first : String := "a0"

/-- `OrderKey.after(a)`. -/
def after (a : String) : Except Trap String :=
  match decode a with
  | .ok da => .ok (encode (D.after da))
  | .error e => .error e

/-- `OrderKey.before(b)`. -/
def before (b : String) : Except Trap String :=
  match decode b with
  | .ok db =>
    match D.before db with
    | .ok m => .ok (encode m)
    | .error e => .error e
  | .error e => .error e

/-- `OrderKey.between(a, b)`. -/
def between (a b : String) : Except Trap String :=
  match decode a with
  | .error e => .error e
  | .ok da =>
    match decode b with
    | .error e => .error e
    | .ok db =>
      match D.between da db with
      | .ok m => .ok (encode m)
      | .error e => .error e

def render (r : Except Trap String) : String :=
  match r with
  | .ok k => k
  | .error t => "!" ++ t.name

end OrderKey

end Noon
