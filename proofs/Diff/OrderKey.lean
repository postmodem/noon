import Noon.OrderKey

/-
The Lean side of the `OrderKey` differential test.

  orderkey-diff corpus      prints the key pairs, one `a b` per line
  orderkey-diff run CORPUS  prints, per pair, `first`, `between a b`,
                            `between b a`, `after a`, `before a`, `before b`

The Rust and JavaScript harnesses in `Diff/orderkey/` print the same lines
from `src/order_key.rs` and `runtime/core.mjs`.
-/
open Noon OrderKey

namespace Diff

def b62 : Array Char :=
  "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz".toList.toArray

def digitChar (i : Nat) : Char := b62.getD i '0'

def digitIndex (c : Char) : Nat := (b62.idxOf? c).getD 0

def str (cs : List Char) : String := String.ofList cs

/-- The xorshift32 generator of the `v07_order_key` suite test. -/
abbrev Rnd := StateM UInt32

def next (n : UInt32) : Rnd Nat :=
  modifyGet fun (s : UInt32) =>
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    let s := s ^^^ (s <<< 5)
    ((s % n).toNat, s)

def digits : Nat → Rnd (List Char)
  | 0 => pure []
  | n + 1 => do
    let d ← next 62
    let rest ← digits n
    pure (digitChar d :: rest)

def trimZeros (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '0')).reverse

/-- Any non-empty base-62 string. -/
def existingKey : Rnd (List Char) := do
  let n ← next 6
  digits (1 + n)

/-- A key with a whole integer part and, one time in three, a fraction. -/
def newKey : Rnd (List Char) := do
  let h ← next 62
  let int ← digits (D.headDigits h)
  let key := digitChar h :: int
  if (← next 3) == 0 then
    let n ← next 4
    let f ← digits (1 + n)
    pure (key ++ trimZeros f)
  else
    pure key

/-- A key next to `a`. -/
def near (a : List Char) : Rnd (List Char) := do
  match ← next 6 with
  | 0 =>
    let n ← next 3
    pure (a ++ List.replicate (1 + n) '0')
  | 1 =>
    let d ← next 62
    pure (a ++ [digitChar d])
  | 2 => pure (render (after (str a))).toList
  | 3 => if a == ['0'] then pure ['1'] else pure (render (before (str a))).toList
  | 4 =>
    let last := digitIndex (a.getLast?.getD '0')
    pure (a.dropLast ++ [digitChar (min (last + 1) 61)])
  | _ => pure a

def pair : Rnd String := do
  let a ← if (← next 2) == 0 then existingKey else newKey
  let b ←
    if (← next 2) == 0 then
      if (← next 2) == 0 then existingKey else newKey
    else near a
  pure (str a ++ "\t" ++ str b ++ "\n")

/-- Writes `count` pairs drawn from `seed`. -/
def seeded (out : IO.FS.Stream) (seed : UInt32) (count : Nat) : IO Unit := do
  let mut state := seed
  let mut buf := ""
  for i in [0:count] do
    let (line, s) := pair.run state
    state := s
    buf := buf ++ line
    if i % 4096 == 4095 then
      out.putStr buf
      buf := ""
  out.putStr buf

/-- Writes every ordered pair of `keys`. -/
def allPairs (out : IO.FS.Stream) (keys : List String) : IO Unit := do
  for a in keys do
    let mut buf := ""
    for b in keys do
      buf := buf ++ a ++ "\t" ++ b ++ "\n"
    out.putStr buf

/-- Every string of length 1 to `len` over `alphabet`, shorter strings before
their extensions. -/
def upTo (alphabet : List String) : Nat → List String
  | 0 => []
  | len + 1 =>
    alphabet.flatMap fun x => x :: (upTo alphabet len).map (x ++ ·)

def suiteSeed : UInt32 := 0x9e3779b9

def furtherSeeds : List UInt32 :=
  [0x1, 0x2545f491, 0xdeadbeef, 0x0badc0de, 0x12345678, 0x9abcdef0, 0x0f0f0f0f, 0x7fffffff,
   0xc0ffee11, 0x5eed5eed]

/-- Boundary digits of the three base-62 ranges. -/
def smallAlphabet : List String := ["0", "1", "9", "A", "Y", "Z", "a", "z"]

/-- Characters on each side of the three base-62 ranges, one non-ASCII
character, and valid digits. -/
def edgeAlphabet : List String :=
  ["/", ":", "@", "[", "`", "{", "-", "é", "0", "9", "A", "Z", "a", "z"]

/-- Empty/whitespace invalid inputs, maximum 27-`z` overflow, and minimum
`A`+26-`0` head boundary keys. -/
def boundaryKeys : List String :=
  ["", " ", "a b", "0", "00",
   "A00000000000000000000000000", "A00000000000000000000000001",
   "zzzzzzzzzzzzzzzzzzzzzzzzzzz", "zzzzzzzzzzzzzzzzzzzzzzzzzzzV",
   "zzzzzzzzzzzzzzzzzzzzzzzzzzz0", "a0", "Z9"]

def corpus (out : IO.FS.Stream) : IO Unit := do
  seeded out suiteSeed 100000
  for seed in furtherSeeds do
    seeded out seed 100000
  allPairs out (upTo smallAlphabet 3)
  allPairs out (upTo edgeAlphabet 2)
  allPairs out boundaryKeys

def run (out : IO.FS.Stream) (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let mut buf := ""
  let mut n := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [a, b] =>
      buf := buf ++ " ".intercalate
        [first, render (between a b), render (between b a), render (after a),
         render (before a), render (before b)] ++ "\n"
      n := n + 1
      if n % 4096 == 0 then
        out.putStr buf
        buf := ""
    | _ =>
      IO.eprintln s!"bad line: {line}"
      return 1
  out.putStr buf
  return 0

end Diff

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["corpus"] =>
    Diff.corpus out
    return 0
  | ["run", path] => Diff.run out path
  | _ =>
    IO.eprintln "usage: orderkey-diff corpus | run CORPUS"
    return 2
