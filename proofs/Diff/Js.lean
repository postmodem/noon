import Noon.Js

/-
The Lean side of the JavaScript differential test: generated row images,
viewers, constants, and decisions, each printed with its rendered expression
and the value the model computes. `Diff/js/check.mjs` evaluates the same
expression in Node with the runtime's `idOf` and compares.

  js-diff CASES   prints one JSON object per line

Integer literals stay within ±(2^53 − 1), as `Int` values do.
-/
open Noon

namespace Diff.Js

def nameList : List String :=
  ["id", "entity_id", "_scope", "owner", "flag", "n", "score", "name", "role", "is_admin",
   "level", "LIMIT_N", "DEFAULT_ROLE", "ENABLED", "NICK"]

def names : Names := [nameList.map Bytes.ofString]

def nm (s : String) : Name := (nameList.idxOf? s).getD 0

/-- The kinds of the image's fields, the viewer's fields, and the constants. -/
def imgCols : List (String × JsKind) :=
  [("id", .str), ("owner", .ref), ("flag", .bool), ("n", .num), ("score", .num),
   ("name", .str), ("role", .str)]

def userCols : List (String × JsKind) := [("is_admin", .bool), ("level", .num), ("name", .str)]

def constKinds : List (String × JsKind) :=
  [("LIMIT_N", .num), ("DEFAULT_ROLE", .str), ("ENABLED", .bool), ("NICK", .str)]

def schema : Schema where
  idCol := nm "id"
  entityIdCol := nm "entity_id"
  scopeCol := nm "_scope"
  tables := []
  authUser := none
  consts := constKinds.map fun p => ⟨nm p.1, .text, true⟩

instance : Inhabited SqlB := ⟨.tt⟩
instance : Inhabited Noon.Dyadic := ⟨⟨0, 0⟩⟩
instance : Inhabited JsVal := ⟨.null⟩
instance : Inhabited JsKind := ⟨.num⟩
instance : Inhabited CmpOp := ⟨.eq⟩

abbrev Rnd := StateM UInt32

def next (n : Nat) : Rnd Nat :=
  modifyGet fun (s : UInt32) =>
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    let s := s ^^^ (s <<< 5)
    (s.toNat % n, s)

def pick {α} [Inhabited α] (xs : Array α) : Rnd α := do
  let i ← next xs.size
  pure (xs.getD i default)

def chance (num den : Nat) : Rnd Bool := do
  let i ← next den
  pure (decide (i < num))

def ints : Array Int := #[0, 1, -1, 2, 3, 42, 9007199254740991, -9007199254740991]

/-- `⟨0, 1⟩` stands for `-0`. -/
def nums : Array Noon.Dyadic :=
  #[⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨42, 0⟩, ⟨1, -1⟩, ⟨-1, 0⟩, ⟨9007199254740991, 0⟩]

def texts : Array String :=
  #["", "a", "b", "Owner", "Writer", "é", "😀", "it's", "\"q\"", "back\\slash", "line\nbreak",
    "tab\there", "\u0001"]

def genJs (k : JsKind) : Rnd JsVal := do
  if (← chance 1 6) then return .null
  match k with
  | .bool => return .bool (← chance 1 2)
  | .num => return .num (← pick nums)
  | .str => return .str (Bytes.ofString (← pick texts))
  | .ref =>
    let s := Bytes.ofString (← pick texts)
    if (← chance 1 2) then return .row s else return .str s

structure Inputs where
  img : List (String × JsVal)
  viewer : Option (JsVal × List (String × JsVal))
  consts : List (String × JsVal)

def lookup (xs : List (String × JsVal)) (c : Col) : JsVal :=
  match xs.find? (fun p => nm p.1 == c) with
  | some p => p.2
  | none => .null

def Inputs.env (i : Inputs) : JsEnv where
  img := lookup i.img
  viewer := i.viewer.map fun v => ⟨v.1, lookup v.2⟩
  consts := fun k => (i.consts.getD k ("", JsVal.null)).2

def genInputs : Rnd Inputs := do
  let mut img := []
  for (c, k) in imgCols do
    img := img ++ [(c, ← genJs k)]
  let mut consts := []
  for (c, k) in constKinds do
    consts := consts ++ [(c, ← genJs k)]
  let viewer ← (do
    if (← chance 1 3) then pure none
    else
      let mut user := []
      for (c, k) in userCols do
        user := user ++ [(c, ← genJs k)]
      pure (some (JsVal.str (Bytes.ofString (← pick texts)), user)))
  return ⟨img, viewer, consts⟩

def colsOfKind (xs : List (String × JsKind)) (k : JsKind) : Array String :=
  (xs.filter (fun p => p.2 == k)).map (·.1) |>.toArray

/-- A term whose value compares with kind `k`: for `.str`, a string or a
reference when `refs`. -/
def genTerm (k : JsKind) (refs : Bool) : Rnd Term := do
  let r ← next 8
  if r < 3 then
    let kind := if k == .str && refs && (← chance 1 2) then JsKind.ref else k
    let cs := colsOfKind imgCols kind
    if cs.size > 0 then return .subj (nm (← pick cs))
  if r == 3 && k == .str && refs then return .viewer
  if r == 4 then
    let cs := colsOfKind userCols k
    if cs.size > 0 then return .viewerCol (nm (← pick cs))
  if r == 5 then
    let cs := (List.range constKinds.length).filter fun i =>
      (constKinds.getD i ("", JsKind.num)).2 == k
    if !cs.isEmpty then return .const (cs.getD (← next cs.length) 0)
  match k with
  | .bool => return .lit (.bool (← chance 1 2))
  | .num => return .lit (.int (← pick ints))
  | _ => return .lit (.str (Bytes.ofString (← pick texts)))

def genKind : Rnd JsKind := do
  pick #[JsKind.bool, JsKind.num, JsKind.str]

partial def genB (depth : Nat) : Rnd SqlB := do
  let r ← next (if depth == 0 then 7 else 11)
  match r with
  | 0 => return (if (← chance 1 2) then .tt else .ff)
  | 1 | 2 =>
    let k ← genKind
    let op ← pick #[CmpOp.eq, CmpOp.ne, CmpOp.is, CmpOp.isNot]
    return .cmp (← genTerm k true) op (← genTerm k true)
  | 3 =>
    let k ← genKind
    let n ← next 4
    let mut xs := []
    for _ in [0:n] do xs := xs ++ [← genTerm k false]
    return .inList (← genTerm k false) xs
  | 4 => return .truthy (← genTerm .bool false)
  | 5 => return .isNull (← genTerm (← genKind) true) (← chance 1 2)
  | 6 => return .viewerPresent
  | 7 | 8 => return .and (← genB (depth - 1)) (← genB (depth - 1))
  | 9 => return .or (← genB (depth - 1)) (← genB (depth - 1))
  | _ => return .not (← genB (depth - 1))

def str (b : Bytes) : String := String.fromUTF8! (ByteArray.mk b.toArray)

def jsonStr (b : Bytes) : String := str (34 :: jsonInto b [])

def valJson : JsVal → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num d =>
    if d.m == 0 && d.e == 1 then "{\"r\":\"-0\"}"
    else "{\"r\":[\"" ++ toString d.m ++ "\"," ++ toString d.e ++ "]}"
  | .str s => jsonStr s
  | .row id => "{\"row\":" ++ jsonStr id ++ "}"

def objJson (xs : List (String × JsVal)) : String :=
  "{" ++ ",".intercalate (xs.map fun p => "\"" ++ p.1 ++ "\":" ++ valJson p.2) ++ "}"

def caseJson (i : Inputs) (b : SqlB) : String :=
  let expr := (renderJs names schema (Bytes.ofString "img") b).getD []
  "{\"expr\":" ++ jsonStr expr
    ++ ",\"img\":" ++ objJson i.img
    ++ ",\"viewer\":" ++ (match i.viewer with
        | none => "null"
        | some v => "{\"id\":" ++ valJson v.1 ++ ",\"user\":" ++ objJson v.2 ++ "}")
    ++ ",\"consts\":" ++ objJson i.consts
    ++ ",\"result\":" ++ (if b.evalJs i.env then "true" else "false") ++ "}"

def run (cases : Nat) : IO Unit := do
  let out ← IO.getStdout
  let mut state : UInt32 := 0x9e3779b9
  let mut buf := ""
  for k in [0:cases] do
    let (i, s) := genInputs.run state
    let (b, s) := (genB 3).run s
    state := s
    buf := buf ++ caseJson i b ++ "\n"
    if k % 512 == 511 then
      out.putStr buf
      buf := ""
  out.putStr buf

end Diff.Js

def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some cases] =>
    Diff.Js.run cases
    return 0
  | _ =>
    IO.eprintln "usage: js-diff CASES"
    return 2
