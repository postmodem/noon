import Noon.SafeUrl

/-
The Lean side of the `SafeUrl` 3-way differential test.

  safeurl-diff corpus      prints the test strings encoded as `:<hex-utf8>`
  safeurl-diff run CORPUS  prints, per string, `<image> <link>` booleans

The Rust and JavaScript harnesses in `Diff/safeurl/` print the same lines
from `src/safe_url.rs` and `runtime/core.mjs`.
-/
open Noon SafeUrl

namespace Diff.SafeUrl

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def encodeHex (s : String) : String := Id.run do
  let bytes := s.toUTF8
  let mut cs : Array Char := Array.mkEmpty (1 + bytes.size * 2)
  cs := cs.push ':'
  for i in [0:bytes.size] do
    let b := bytes.get! i
    cs := cs.push (hexChar (b.toNat / 16))
    cs := cs.push (hexChar (b.toNat % 16))
  return String.ofList cs.toList

def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

def decodeHexPairs : List Char → Array UInt8 → Option ByteArray
  | [], acc => some (ByteArray.mk acc)
  | [_], _ => none
  | h :: l :: rest, acc =>
    match hexVal h, hexVal l with
    | some hi, some lo => decodeHexPairs rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
    | _, _ => none

def decodeLine (line : String) : Option String :=
  match line.toList with
  | ':' :: rest =>
    match decodeHexPairs rest #[] with
    | some ba => String.fromUTF8? ba
    | none => none
  | _ => none

/-- Shared edge-case table from Spec 0009 §1 and §15 AC 1 plus Unicode and
delimiter edge cases. -/
def edgeCases : List String :=
  [ "https://a.example/x.png"
  , "HTTP://a.example"
  , "HtTpS://A.ExAmPlE:8080/path?q=1&b=@#frag@ment"
  , "http://a"
  , "https://a"
  , "https://[::1]:8080/x"
  , "https://a/b\\c"
  , "https://a?b\\c"
  , "https://a#b\\c"
  , "https://a/b@c"
  , "https://a?@=1"
  , "https://a#@"
  , "https://ü.example/é"
  , "https://🚀.example/🚀"
  , "https://a.example/" ++ String.singleton (Char.ofNat 0x80)
  , "https://a.example/" ++ String.singleton (Char.ofNat 0xa0)
  , "/"
  , "/a"
  , "/img/x.png"
  , "/a//b"
  , "/a\\b"
  , "/é"
  , "/🚀"
  , "/?q=1"
  , "/#frag"
  , "/@user"
  , "/mailto:a@b"
  , "mailto:a@b.example"
  , "MAILTO:a@b.example"
  , "MaIlTo:a"
  , "mailto:a@b.example?subject=hi"
  , "mailto:é"
  , "mailto:🚀"
  , "mailto:/"
  , "mailto://"
  , ""
  , " "
  , " https://a.example"
  , "https://a.example "
  , "https://a.example/x y"
  , "https://a.example/\tx"
  , "\t"
  , "\n"
  , "\r"
  , String.singleton (Char.ofNat 0x00)
  , String.singleton (Char.ofNat 0x01)
  , String.singleton (Char.ofNat 0x1f)
  , String.singleton (Char.ofNat 0x7f)
  , "https://a.example/" ++ String.singleton (Char.ofNat 0x00)
  , "https://a.example/\n"
  , "https://a.example/\r"
  , "https://a.example/" ++ String.singleton (Char.ofNat 0x7f)
  , "/img/\tx.png"
  , "/img/ x.png"
  , "mailto:a b"
  , "mailto:a\nb"
  , "mailto:" ++ String.singleton (Char.ofNat 0x7f)
  , "javascript:alert(1)"
  , "JAVASCRIPT:alert(1)"
  , "JaVaScRiPt:1"
  , "data:text/html,x"
  , "DATA:image/png;base64,AA=="
  , "vbscript:msgbox(1)"
  , "VBSCRIPT:x"
  , "file:///etc/passwd"
  , "FILE://host/x"
  , "blob:https://a.example/1"
  , "BLOB:x"
  , "about:blank"
  , "ABOUT:blank"
  , "ftp://a.example"
  , "ws://a.example"
  , "wss://a.example"
  , "tel:+1234567890"
  , "https:a.example"
  , "http:a.example"
  , "https:/a.example"
  , "http:/a.example"
  , "https://"
  , "http://"
  , "https:///x"
  , "http:///x"
  , "https://?x"
  , "https://#x"
  , "https://a@b.example"
  , "http://a@b.example/x"
  , "https://@b.example"
  , "https://a@"
  , "https://user:pass@a.example/x"
  , "https://a\\b"
  , "https://\\a"
  , "https://a\\b/c"
  , "http://a\\b?c"
  , "mailto:"
  , "MAILTO:"
  , "//"
  , "//host"
  , "//host/x"
  , "/\\"
  , "/\\host"
  , "/\\host/x"
  , "photo.png"
  , "../x"
  , "./x"
  , "a/b"
  , "\\x"
  , "http" ++ String.singleton (Char.ofNat 0x017f) ++ "://a.example"
  , "https" ++ String.singleton (Char.ofNat 0x017f) ++ "://a.example"
  , "http" ++ String.singleton (Char.ofNat 0x0130) ++ "://a.example"
  , "mailto" ++ String.singleton (Char.ofNat 0x017f) ++ ":a"
  , String.singleton (Char.ofNat 0x80)
  ]

/-- Every ASCII C0 control, space, and DEL injected into each accepted form. -/
def controlCases : List String := Id.run do
  let mut out : Array String := #[]
  let codes := (List.range 0x21) ++ [0x7f]
  for n in codes do
    let s := String.singleton (Char.ofNat n)
    out := out.push ("https://a.example/" ++ s)
    out := out.push ("https://a" ++ s ++ ".example")
    out := out.push ("/" ++ s)
    out := out.push ("mailto:a" ++ s)
  return out.toList

abbrev Rnd := StateM UInt32

def next (n : UInt32) : Rnd Nat :=
  modifyGet fun (s : UInt32) =>
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    let s := s ^^^ (s <<< 5)
    ((s % n).toNat, s)

def prefixes : Array String :=
  #[ "https://", "http://", "mailto:", "/", "//", "/\\"
   , "javascript:", "data:", "vbscript:", "file:", "blob:", "about:"
   , "https:", "http:", "https:/", "http:/", "ftp://", ""
   , " ", "\t", "\n"
   , "http" ++ String.singleton (Char.ofNat 0x017f) ++ "://"
   ]

def alphabet : Array Char :=
  #[ 'a', 'b', 'A', 'Z', '0', '9', '.', '-', '_', ':', '/', '\\', '?', '#', '@'
   , ' ', '\t', '\n', '\r', Char.ofNat 0x00, Char.ofNat 0x1f, Char.ofNat 0x7f
   , Char.ofNat 0x80, 'é', Char.ofNat 0x017f, '🚀'
   ]

def randomCase (s : String) : Rnd String := do
  let mut out : Array Char := Array.mkEmpty s.length
  for c in s.toList do
    let flip ← next 3
    if flip == 0 && 97 ≤ c.toNat && c.toNat ≤ 122 then
      out := out.push (Char.ofNat (c.toNat - 32))
    else
      out := out.push c
  return String.ofList out.toList

def fuzzOne : Rnd String := do
  let pIdx ← next prefixes.size.toUInt32
  let pfx ← randomCase (prefixes.getD pIdx "")
  let len ← next 12
  let mut tail : Array Char := Array.mkEmpty len
  for _ in [0:len] do
    let cIdx ← next alphabet.size.toUInt32
    tail := tail.push (alphabet.getD cIdx 'a')
  return pfx ++ String.ofList tail.toList

def fuzzSeed : UInt32 := 0x5afe0123
def fuzzCount : Nat := 50000

def corpus (out : IO.FS.Stream) : IO Unit := do
  let mut buf := ""
  let mut n := 0
  for s in edgeCases ++ controlCases do
    buf := buf ++ encodeHex s ++ "\n"
    n := n + 1
    if n % 4096 == 0 then
      out.putStr buf
      buf := ""
  let mut state := fuzzSeed
  for _ in [0:fuzzCount] do
    let (s, st) := fuzzOne.run state
    state := st
    buf := buf ++ encodeHex s ++ "\n"
    n := n + 1
    if n % 4096 == 0 then
      out.putStr buf
      buf := ""
  out.putStr buf

def boolStr : Bool → String
  | true => "true"
  | false => "false"

def run (out : IO.FS.Stream) (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let mut buf := ""
  let mut n := 0
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match decodeLine line with
    | some s =>
      buf := buf ++ boolStr (safeUrl s .image) ++ " " ++ boolStr (safeUrl s .link) ++ "\n"
      n := n + 1
      if n % 4096 == 0 then
        out.putStr buf
        buf := ""
    | none =>
      IO.eprintln s!"bad corpus line: {line}"
      return 1
  out.putStr buf
  return 0

end Diff.SafeUrl

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["corpus"] =>
    Diff.SafeUrl.corpus out
    return 0
  | ["run", path] => Diff.SafeUrl.run out path
  | _ =>
    IO.eprintln "usage: safeurl-diff corpus | run CORPUS"
    return 2
