import Noon.Bytes

/-
The model of the route URL codec (`src/query_codec.rs`, `runtime/core.mjs`):
RFC 3986 percent-encoding, strict percent-decoding (`+` is a space in query
keys and values and stays `+` in path segments; the result is strict UTF-8
with no NUL), kebab-case wire names of unit `enum` variants, scalar wire
forms, and the parsing and formatting of a route's query parameters.
-/
namespace Noon
namespace QueryCodec

/-- RFC 3986 unreserved bytes: `A-Z`, `a-z`, `0-9`, `-`, `_`, `.`, `~`. -/
def isUnreserved (b : UInt8) : Bool :=
  decide (65 ≤ b.toNat ∧ b.toNat ≤ 90) || decide (97 ≤ b.toNat ∧ b.toNat ≤ 122) ||
    decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) || decide (b.toNat = 45) || decide (b.toNat = 95) ||
    decide (b.toNat = 46) || decide (b.toNat = 126)

/-- The uppercase hex digit of `n < 16`. -/
def hexDigit (n : Nat) : UInt8 :=
  if n < 10 then (48 + n).toUInt8 else (55 + n).toUInt8

/-- One byte percent-encoded: itself when unreserved, else `%XX`. -/
def encByte (b : UInt8) : Bytes :=
  if isUnreserved b then [b] else [37, hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- Percent-encodes every byte that is not unreserved. -/
def percentEncode : Bytes → Bytes
  | [] => []
  | b :: bs => encByte b ++ percentEncode bs

/-- The value of a hex digit (`0-9`, `a-f`, `A-F`). -/
def hexVal (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

/-- Byte-level percent-decoding: `%XX` with two hex digits is its byte, `+` is
a space when `plus` holds, and every other byte stands for itself. A truncated
or non-hex escape fails. -/
def rawDecode (plus : Bool) : Bytes → Option Bytes
  | [] => some []
  | b :: rest =>
    if b = 37 then
      match rest with
      | h :: l :: rest' =>
        match hexVal h, hexVal l with
        | some hi, some lo => (rawDecode plus rest').map fun t => (hi * 16 + lo).toUInt8 :: t
        | _, _ => none
      | _ => none
    else if plus = true ∧ b = 43 then (rawDecode plus rest).map fun t => 32 :: t
    else (rawDecode plus rest).map fun t => b :: t

/-- A UTF-8 continuation byte. -/
def isCont (b : UInt8) : Bool := decide (0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF)

/-- Whether `b` lies in `[lo, hi]`. -/
def inRange (b : UInt8) (lo hi : Nat) : Bool := decide (lo ≤ b.toNat ∧ b.toNat ≤ hi)

/-- Strict UTF-8 (Unicode Table 3-7): no overlong forms, no surrogates, no
code point above `U+10FFFF`. -/
def utf8Ok : Bytes → Bool
  | [] => true
  | b :: rest =>
    if b.toNat < 0x80 then utf8Ok rest
    else if inRange b 0xC2 0xDF then
      match rest with
      | c :: r => isCont c && utf8Ok r
      | _ => false
    else if inRange b 0xE0 0xEF then
      match rest with
      | c1 :: c2 :: r =>
        (if b.toNat = 0xE0 then inRange c1 0xA0 0xBF
         else if b.toNat = 0xED then inRange c1 0x80 0x9F
         else isCont c1) && isCont c2 && utf8Ok r
      | _ => false
    else if inRange b 0xF0 0xF4 then
      match rest with
      | c1 :: c2 :: c3 :: r =>
        (if b.toNat = 0xF0 then inRange c1 0x90 0xBF
         else if b.toNat = 0xF4 then inRange c1 0x80 0x8F
         else isCont c1) && isCont c2 && isCont c3 && utf8Ok r
      | _ => false
    else false

/-- Whether `bs` is strict UTF-8 with no NUL byte. -/
def textOk (bs : Bytes) : Bool := utf8Ok bs && bs.all fun b => b != 0

/-- Percent-decodes and then requires strict UTF-8 with no NUL. -/
def percentDecode (plus : Bool) (raw : Bytes) : Option Bytes :=
  match rawDecode plus raw with
  | some bs => if textOk bs then some bs else none
  | none => none

def isUpper (b : UInt8) : Bool := inRange b 65 90
def isLowerOrDigit (b : UInt8) : Bool := inRange b 97 122 || inRange b 48 57

/-- Kebab-case after the byte `prev` (if any). -/
def kebabAux : Option UInt8 → Bytes → Bytes
  | _, [] => []
  | prev, b :: bs =>
    if isUpper b then
      (match prev with
       | some p => if isLowerOrDigit p then [45] else []
       | none => []) ++ (b + 32) :: kebabAux (some b) bs
    else b :: kebabAux (some b) bs

/-- The kebab-case wire name of a unit `enum` variant name. -/
def toKebab (name : Bytes) : Bytes := kebabAux none name

/-- The scalar type of a parameter's wire form. -/
inductive Scalar where
  | str
  | int
  | bool
  /-- A unit `enum`: its variants' wire names in declaration order. -/
  | enum (wires : List Bytes)
  /-- An `Id<E>`: a non-empty string. -/
  | id

/-- A parameter value: a scalar, or `none` for an absent `Option`. -/
inductive QVal where
  | str (b : Bytes)
  | int (i : Int)
  | bool (b : Bool)
  | enum (i : Nat)
  | none
  deriving DecidableEq, Repr

/-- A declared query parameter. -/
structure QParam where
  name : Bytes
  scalar : Scalar
  opt : Bool
  dflt : QVal

abbrev QuerySchema := List QParam

/-- `2^53 - 1`, the largest magnitude of an `Int` wire value. -/
def intMax : Nat := 9007199254740991

def isDigit (b : UInt8) : Bool := inRange b 48 57

def digitVal (b : UInt8) : Nat := b.toNat - 48

/-- The value of a digit string, most significant digit first. -/
def digitsNat (bs : Bytes) : Nat := bs.foldl (fun acc d => acc * 10 + digitVal d) 0

/-- A canonical natural: `0`, or digits with no leading `0`. -/
def parseNatStrict (bs : Bytes) : Option Nat :=
  match bs with
  | [] => none
  | d :: rest =>
    if !bs.all isDigit then none
    else if d = 48 ∧ rest ≠ [] then none
    else some (digitsNat bs)

/-- A canonical `Int` wire value: `0` or `-?[1-9][0-9]*` within
`[-(2^53 - 1), 2^53 - 1]`. -/
def parseInt (bs : Bytes) : Option Int :=
  match bs with
  | [] => none
  | b :: rest =>
    if b = 45 then
      match parseNatStrict rest with
      | some n => if 0 < n ∧ n ≤ intMax then some (-(n : Int)) else none
      | none => none
    else
      match parseNatStrict bs with
      | some n => if n ≤ intMax then some (n : Int) else none
      | none => none

/-- The decimal digits of `n`. -/
def natDigits (n : Nat) : Bytes :=
  if n < 10 then [(48 + n).toUInt8] else natDigits (n / 10) ++ [(48 + n % 10).toUInt8]
termination_by n
decreasing_by omega

/-- The canonical decimal form of `i`. -/
def intDec (i : Int) : Bytes :=
  if i < 0 then 45 :: natDigits i.natAbs else natDigits i.natAbs

/-- The index of the first wire name equal to `t`. -/
def indexOf? (t : Bytes) : List Bytes → Option Nat
  | [] => none
  | w :: ws => if w = t then some 0 else (indexOf? t ws).map (· + 1)

def trueBytes : Bytes := [116, 114, 117, 101]
def falseBytes : Bytes := [102, 97, 108, 115, 101]

/-- Parses the decoded wire text of one scalar. -/
def parseScalar : Scalar → Bytes → Option QVal
  | .str, t => some (.str t)
  | .id, t => if t = [] then none else some (.str t)
  | .int, t => (parseInt t).map .int
  | .bool, t => if t = trueBytes then some (.bool true) else if t = falseBytes then some (.bool false) else none
  | .enum ws, t => (indexOf? t ws).map .enum

/-- The wire text of one scalar value, before percent-encoding. -/
def formatScalar : Scalar → QVal → Bytes
  | _, .str b => b
  | _, .int i => intDec i
  | _, .bool true => trueBytes
  | _, .bool false => falseBytes
  | .enum ws, .enum i => ws.getD i []
  | _, _ => []

/-- Splits at every `sep` byte. -/
def splitBy (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    if b = sep then [] :: splitBy sep bs
    else match splitBy sep bs with
      | s :: ss => (b :: s) :: ss
      | [] => [[b]]

/-- Splits at the first `=`: the key and the value (empty without `=`). -/
def splitEq : Bytes → Bytes × Bytes
  | [] => ([], [])
  | b :: bs => if b = 61 then ([], bs) else ((b :: (splitEq bs).1), (splitEq bs).2)

/-- Drops one leading `?`. -/
def stripQ : Bytes → Bytes
  | b :: rest => if b = 63 then rest else b :: rest
  | [] => []

/-- The decoded key of a segment with its raw value, if its key decodes. -/
def pairOf (seg : Bytes) : Option (Bytes × Bytes) :=
  (percentDecode true (splitEq seg).1).map fun k => (k, (splitEq seg).2)

/-- The `(decoded key, raw value)` pairs of a raw query: `&`-separated
non-empty segments, each split at its first `=`; segments whose key does not
decode are dropped. -/
def splitQueryPairs (raw : Bytes) : List (Bytes × Bytes) :=
  ((splitBy 38 (stripQ raw)).filter (fun s => !s.isEmpty)).filterMap pairOf

/-- One parameter's value: the first pair with its key, decoded and parsed,
or its default. -/
def parseOne (p : QParam) (pairs : List (Bytes × Bytes)) : QVal :=
  match pairs.find? (fun kv => kv.1 == p.name) with
  | none => p.dflt
  | some kv =>
    match percentDecode true kv.2 with
    | none => p.dflt
    | some t => (parseScalar p.scalar t).getD p.dflt

/-- Parses a route's query parameters from a raw query. -/
def parseQuery (s : QuerySchema) (raw : Bytes) : List QVal :=
  s.map fun p => parseOne p (splitQueryPairs raw)

/-- `&`-joined byte strings. -/
def joinAmp : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: xs => x ++ 38 :: joinAmp xs

/-- The `name=value` segment of a parameter whose value is not its default. -/
def segOf (p : QParam) (v : QVal) : Option Bytes :=
  if v = p.dflt then none
  else some (percentEncode p.name ++ 61 :: percentEncode (formatScalar p.scalar v))

/-- The emitted segments in declared order. -/
def segs : QuerySchema → List QVal → List Bytes
  | p :: s, v :: vs =>
    match segOf p v with
    | some x => x :: segs s vs
    | none => segs s vs
  | _, _ => []

/-- Formats a route's query parameter values: empty, or `?` followed by the
`&`-joined segments of the values that differ from their defaults. -/
def formatQuery (s : QuerySchema) (vals : List QVal) : Bytes :=
  match segs s vals with
  | [] => []
  | xs => 63 :: joinAmp xs

end QueryCodec
end Noon
