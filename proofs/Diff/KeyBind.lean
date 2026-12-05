import Noon.KeyBind

/-
The Lean side of the `KeyBind` 2-way differential test: generates an exhaustive
matrix across dialog stacks, active element kinds, suppression flags, keys,
modifiers, and binding orders, plus a seeded random corpus, printing one JSON
case per line with the model's expected matched binding id (or `null`).
`Diff/keybind/harness.mjs` evaluates the same cases with
`runtime/client_view.mjs::matchKeyBind` and checks exact agreement.

  keybind-diff   prints one JSON object per line
-/
open Noon KeyBind

namespace Diff.KeyBind

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def jsonStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if c.toNat < 0x20 then
      let n := c.toNat
      out := out ++ "\\u00" ++ String.singleton (hexChar (n / 16)) ++
        String.singleton (hexChar (n % 16))
    else
      out := out.push c
  return out ++ "\""

def jsonBool : Bool → String
  | true => "true"
  | false => "false"

def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

def jsonActive : ActiveKind → String
  | .text => "\"text\""
  | .interactive => "\"interactive\""
  | .other => "\"other\""

def jsonScope : Option Nat → String
  | none => "null"
  | some d => toString d

def jsonEvent (ev : KeyEvent) : String :=
  "{\"key\":" ++ jsonStr ev.key ++
  ",\"ctrlKey\":" ++ jsonBool ev.ctrlKey ++
  ",\"altKey\":" ++ jsonBool ev.altKey ++
  ",\"shiftKey\":" ++ jsonBool ev.shiftKey ++
  ",\"metaKey\":" ++ jsonBool ev.metaKey ++
  ",\"isComposing\":" ++ jsonBool ev.isComposing ++
  ",\"keyCode\":" ++ toString ev.keyCode ++
  ",\"defaultPrevented\":" ++ jsonBool ev.defaultPrevented ++ "}"

def jsonBinding (b : Binding) : String :=
  "{\"id\":" ++ toString b.id ++
  ",\"scope\":" ++ jsonScope b.scope ++
  ",\"key\":" ++ jsonStr b.key ++
  ",\"isChar\":" ++ jsonBool b.isChar ++
  ",\"ctrl\":" ++ jsonBool b.ctrl ++
  ",\"alt\":" ++ jsonBool b.alt ++
  ",\"shift\":" ++ jsonBool b.shift ++
  ",\"meta\":" ++ jsonBool b.meta ++ "}"

def jsonCase (openDialogs : List Nat) (active : ActiveKind) (ev : KeyEvent)
    (bindings : List Binding) : String :=
  let expected :=
    match dispatchKey openDialogs active ev bindings with
    | none => "null"
    | some b => toString b.id
  "{\"openDialogs\":" ++ jsonNatList openDialogs ++
  ",\"active\":" ++ jsonActive active ++
  ",\"ev\":" ++ jsonEvent ev ++
  ",\"bindings\":[" ++ String.intercalate "," (bindings.map jsonBinding) ++ "]" ++
  ",\"expected\":" ++ expected ++ "}"

/-- Assigns sequential ids `0, 1, ...` to a list of bindings. -/
def numberBindings (bs : List Binding) : List Binding :=
  (bs.zipIdx).map fun (b, i) => { b with id := i }

def mkB (scope : Option Nat) (key : String) (isChar ctrl alt shift meta_ : Bool) : Binding :=
  { id := 0, scope, key, isChar, ctrl, alt, shift, «meta» := meta_ }

def stacks : List (List Nat) :=
  [[], [1], [1, 2], [2, 1]]

def actives : List ActiveKind :=
  [.text, .interactive, .other]

def keys : List String :=
  ["Escape", "Enter", " ", "j", "J", "ArrowDown", "Tab"]

def bools : List Bool := [false, true]

def modCombos : List (Bool × Bool × Bool × Bool) :=
  bools.flatMap fun c =>
    bools.flatMap fun a =>
      bools.flatMap fun s =>
        bools.map fun m => (c, a, s, m)

/-- Standard-order bindings for a test event: distractors first, then page,
dialog 1, and dialog 2 bindings (with duplicates in each scope). -/
def suiteStandard (key : String) (c a s m : Bool) : List Binding :=
  let isChar := key == "j" || key == "J"
  let shiftForChar := if isChar then !s else s
  numberBindings
    [ mkB none "ArrowUp" false c a s m
    , mkB (some 99) key isChar c a s m
    , mkB none key isChar (!c) a s m
    , mkB none key isChar c (!a) s m
    , mkB none key isChar c a s (!m)
    , mkB none key false c a (!s) m
    , mkB none key isChar c a shiftForChar m
    , mkB none key isChar c a s m
    , mkB (some 1) key isChar c a shiftForChar m
    , mkB (some 1) key isChar c a s m
    , mkB (some 2) key isChar c a shiftForChar m
    , mkB (some 2) key isChar c a s m
    ]

/-- Reversed-order and flipped-`isChar` bindings to exercise non-standard
`isChar`/shift combinations and reversed scope/duplicate ordering. -/
def suiteReversed (key : String) (c a s m : Bool) : List Binding :=
  let flipped := !(key == "j" || key == "J")
  let natural := !flipped
  numberBindings
    [ mkB (some 2) key flipped c a (!s) m
    , mkB (some 2) key flipped c a s m
    , mkB (some 1) key flipped c a (!s) m
    , mkB (some 1) key flipped c a s m
    , mkB none key flipped c a (!s) m
    , mkB none key flipped c a s m
    , mkB (some 2) key natural c a s m
    , mkB (some 1) key natural c a s m
    , mkB none key natural c a s m
    ]

def suppressedModes : List (Bool × Bool × Nat) :=
  [ (true, false, 0)
  , (false, true, 0)
  , (false, false, 229)
  , (true, true, 229)
  ]

def suppressedMods : List (Bool × Bool × Bool × Bool) :=
  [ (false, false, false, false)
  , (true, false, false, false)
  , (false, false, true, false)
  ]

abbrev Rnd := StateM UInt32

def next (n : Nat) : Rnd Nat :=
  modifyGet fun (s : UInt32) =>
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    let s := s ^^^ (s <<< 5)
    (s.toNat % n, s)

def chance (num den : Nat) : Rnd Bool := do
  let i ← next den
  pure (decide (i < num))

def pick {α} [Inhabited α] (xs : Array α) : Rnd α := do
  let i ← next xs.size
  pure (xs.getD i default)

def fuzzKeys : Array String :=
  #["Escape", "Enter", " ", "j", "J", "ArrowDown", "Tab", "a", "?", "PageDown", "Backspace", ""]

def fuzzKeyCodes : Array Nat :=
  #[0, 13, 27, 32, 65, 229]

def fuzzScopes : Array (Option Nat) :=
  #[none, some 0, some 1, some 2, some 3]

def fuzzActive : Rnd ActiveKind := do
  match ← next 3 with
  | 0 => pure .text
  | 1 => pure .interactive
  | _ => pure .other

def fuzzOne : Rnd String := do
  let depth ← next 5
  let mut openDialogs : List Nat := []
  for _ in [0:depth] do
    openDialogs := openDialogs ++ [← next 4]
  let active ← fuzzActive
  let key ← pick fuzzKeys
  let ctrlKey ← chance 1 2
  let altKey ← chance 1 2
  let shiftKey ← chance 1 2
  let metaKey ← chance 1 2
  let isComposing ← chance 1 8
  let keyCode ← pick fuzzKeyCodes
  let defaultPrevented ← chance 1 8
  let ev : KeyEvent := {
    key, ctrlKey, altKey, shiftKey, metaKey, isComposing, keyCode, defaultPrevented
  }
  let count ← next 15
  let mut bs : List Binding := []
  for i in [0:count] do
    let useTarget ← chance 1 2
    let scope ← if useTarget then pure openDialogs.getLast? else pick fuzzScopes
    let bKey ← if (← chance 1 2) then pure key else pick fuzzKeys
    let isChar ← chance 1 2
    let ctrl ← if (← chance 2 3) then pure ctrlKey else chance 1 2
    let alt ← if (← chance 2 3) then pure altKey else chance 1 2
    let shift ← if (← chance 2 3) then pure shiftKey else chance 1 2
    let meta_ ← if (← chance 2 3) then pure metaKey else chance 1 2
    bs := bs ++ [{ id := i, scope, key := bKey, isChar, ctrl, alt, shift, «meta» := meta_ }]
  pure (jsonCase openDialogs active ev bs)

def fuzzSeed : UInt32 := 0x6b657942
def fuzzCount : Nat := 2000

def emitAll (out : IO.FS.Stream) : IO Unit := do
  let mut buf := ""
  let mut n := 0
  let push (line : String) (buf : String) (n : Nat) : IO (String × Nat) := do
    let buf := buf ++ line ++ "\n"
    let n := n + 1
    if n % 1024 == 0 then
      out.putStr buf
      return ("", n)
    else
      return (buf, n)
  for stack in stacks do
    for active in actives do
      for key in keys do
        for (c, a, s, m) in modCombos do
          let ev : KeyEvent := {
            key, ctrlKey := c, altKey := a, shiftKey := s, metaKey := m,
            isComposing := false, keyCode := 0, defaultPrevented := false
          }
          (buf, n) ← push (jsonCase stack active ev (suiteStandard key c a s m)) buf n
          (buf, n) ← push (jsonCase stack active ev (suiteReversed key c a s m)) buf n
        for (dp, comp, kc) in suppressedModes do
          for (c, a, s, m) in suppressedMods do
            let ev : KeyEvent := {
              key, ctrlKey := c, altKey := a, shiftKey := s, metaKey := m,
              isComposing := comp, keyCode := kc, defaultPrevented := dp
            }
            (buf, n) ← push (jsonCase stack active ev (suiteStandard key c a s m)) buf n
        let evEmpty : KeyEvent := {
          key, ctrlKey := false, altKey := false, shiftKey := false, metaKey := false,
          isComposing := false, keyCode := 0, defaultPrevented := false
        }
        (buf, n) ← push (jsonCase stack active evEmpty []) buf n
  let mut state := fuzzSeed
  for _ in [0:fuzzCount] do
    let (line, st) := fuzzOne.run state
    state := st
    (buf, n) ← push line buf n
  if !buf.isEmpty then
    out.putStr buf

end Diff.KeyBind

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let out ← IO.getStdout
    Diff.KeyBind.emitAll out
    return 0
  | _ =>
    IO.eprintln "usage: keybind-diff"
    return 2
