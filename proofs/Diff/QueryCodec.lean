import Noon.QueryCodec

/-
The Lean side of the `QueryCodec` 3-way differential test.

  querycodec-diff corpus      prints the test inputs, one `<tag>:<hex>` per line
  querycodec-diff run CORPUS  prints, per input, the results of the codec

Tags: `e` percent-encodes the bytes and decodes them as a query value and as
a path segment, then parses the decoded segment as each scalar type; `k`
prints the kebab-case wire name; `q0`..`q3` parse the bytes as the raw query
of schema 0..3 and format the parsed values. The Rust and JavaScript
harnesses in `Diff/querycodec/` print the same lines from
`src/query_codec.rs` and `runtime/core.mjs`.
-/
open Noon QueryCodec

namespace Diff.QueryCodec

def bs (s : String) : Bytes := s.toUTF8.toList

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => [hexChar (x.toNat / 16), hexChar (x.toNat % 16)])

def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def unhex : List Char → Option Bytes
  | [] => some []
  | h :: l :: rest =>
    match hexVal h, hexVal l, unhex rest with
    | some hi, some lo, some t => some ((hi * 16 + lo).toUInt8 :: t)
    | _, _, _ => none
  | [_] => none

def ascii (b : Bytes) : String := String.ofList (b.map fun x => Char.ofNat x.toNat)

/-- The scalar types every decoded path segment is parsed as. -/
def segScalars : List Scalar :=
  [.int, .bool, .enum [bs "global", bs "following", bs "most-recent"], .id]

/-- The schemas of the `q0`..`q3` lines. -/
def schemas : List QuerySchema :=
  [ [ ⟨bs "feed", .enum [bs "global", bs "following"], false, .enum 0⟩
    , ⟨bs "page", .int, false, .int 1⟩ ]
  , [ ⟨bs "q", .str, false, .str []⟩
    , ⟨bs "author", .str, true, .none⟩ ]
  , [ ⟨bs "tag", .id, true, .none⟩
    , ⟨bs "flag", .bool, false, .bool false⟩
    , ⟨bs "n", .int, true, .none⟩
    , ⟨bs "sort", .enum [bs "most-recent", bs "httpstatus", bs "a"], true, .none⟩ ]
  , [ ⟨bs "x", .int, false, .int (-5)⟩
    , ⟨bs "y", .bool, true, .none⟩
    , ⟨bs "z", .enum [bs "a", bs "b", bs "c"], false, .enum 2⟩
    , ⟨bs "page_2", .str, false, .str (bs "é")⟩ ] ]

def showVal : QVal → String
  | .str b => "s" ++ hex b
  | .int i => "i" ++ toString i
  | .bool true => "b1"
  | .bool false => "b0"
  | .enum i => "e" ++ toString i
  | .none => "n"

def showOpt : Option QVal → String
  | some v => showVal v
  | none => "-"

def showDec : Option Bytes → String
  | some b => "x" ++ hex b
  | none => "-"

def runLine (tag : String) (input : Bytes) : String :=
  if tag = "e" then
    let dp := percentDecode false input
    let parsed := segScalars.map fun sc =>
      match dp with
      | some t => showOpt (parseScalar sc t)
      | none => "-"
    String.intercalate " "
      ([ascii (percentEncode input), showDec (percentDecode true input), showDec dp] ++ parsed)
  else if tag = "k" then
    hex (toKebab input)
  else
    let idx := (tag.drop 1).toNat!
    let s := schemas.getD idx []
    let vals := parseQuery s input
    String.intercalate "," (vals.map showVal) ++ " f" ++ ascii (formatQuery s vals)

/-! ### Corpus -/

def edgeQueries : List String :=
  [ "", "?", "&", "&&", "=", "==", "?&", "?=", "%", "%2", "%ZZ", "%zz", "+", "%20", "%2B"
  , "feed=following", "?feed=following", "?feed=following&page=2", "page=2&page=3"
  , "?utm=x&page=2", "?page=abc&feed=bogus", "page=9007199254740991", "page=-9007199254740991"
  , "page=9007199254740992", "page=-9007199254740992", "page=-0", "page=01", "page=+1"
  , "page=0", "page=-12", "page= 1", "page=1e3", "page", "page=", "=2", "feed", "feed=Following"
  , "feed=global", "q=a+b", "q=a%20b", "q=%00", "q=%FF", "q=%ED%A0%80", "q=%C3%A9", "q=é"
  , "q=🚀", "q=%F0%9F%9A%80", "q=a#frag", "q=/../", "q=a/b", "q=\\", "q=\t", "q=%7F"
  , "author=", "author", "author=%", "q=&author=x", "tag=", "tag=abc", "tag=%", "flag=true"
  , "flag=TRUE", "flag=1", "n=", "n=7", "n=x", "sort=most-recent", "sort=httpstatus"
  , "sort=a", "sort=A", "x=-5", "x=-6", "y=false", "z=c", "z=a", "page_2=%C3%A9", "page_2=e"
  , "page_2=", "%66eed=following", "fe%65d=following", "fe+ed=following", "?=&=&", "&page=4&"
  , "page=4&&page=5", "?feed=following&feed=global", "q=1=2", "q==", "q=%3D", "q=%26" ]

def edgeBytes : List String :=
  [ "", "a", "A-z_0.9~", " ", "+", "%", "%2", "%2B", "%2b", "%20", "%ZZ", "%00", "%FF", "%C3%A9"
  , "%c3%a9", "é", "🚀", "%ED%A0%80", "%ED%9F%BF", "%EE%80%80", "%F4%8F%BF%BF", "%F4%90%80%80"
  , "%C0%AF", "%C1%BF", "%C2%80", "%E0%80%80", "%E0%A0%80", "%F0%80%80%80", "%F0%90%80%80"
  , "%F5%80%80%80", "%80", "a+b", "!'()*", "#?&=/\\", "..", ".", "%2e%2e", "_noon", "%5fnoon"
  , "-0", "01", "+1", "-12", "0", "9007199254740991", "-9007199254740991", "9007199254740992"
  , "true", "false", "True", "global", "following", "most-recent", "Global", "x%00y" ]

def edgeNames : List String :=
  [ "Global", "Following", "MostRecent", "HttpStatus", "HTTPStatus", "A", "AB", "Ab", "aB"
  , "Page2Up", "X9Y", "already-kebab", "", "ABCdefGHI", "Zz9Zz" ]

abbrev Rnd := StateM UInt32

def next (n : UInt32) : Rnd Nat :=
  modifyGet fun (s : UInt32) =>
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    let s := s ^^^ (s <<< 5)
    ((s % n).toNat, s)

/-- Byte chunks random queries are built from. -/
def chunks : Array Bytes :=
  #[ bs "feed", bs "page", bs "q", bs "author", bs "tag", bs "flag", bs "n", bs "sort", bs "x"
   , bs "y", bs "z", bs "page_2", bs "=", bs "=", bs "&", bs "&", bs "?", bs "following"
   , bs "global", bs "most-recent", bs "1", bs "2", bs "0", bs "-", bs "-5", bs "12"
   , bs "9007199254740991", bs "true", bs "false", bs "a", bs "b", bs "c", bs "%", bs "%2"
   , bs "%20", bs "%2B", bs "%3D", bs "%26", bs "%C3", bs "%A9", bs "%FF", bs "%00", bs "%e2"
   , bs "+", bs "#", bs "/", bs ".", bs "\\", bs " ", bs "é", bs "🚀"
   , [0xff], [0xc3], [0xa9], [0x00], [0x0a], [0x7f], [0xed, 0xa0, 0x80] ]

def randomBytes : Rnd Bytes := do
  let n ← next 9
  let mut out : Bytes := []
  for _ in [0:n] do
    let i ← next chunks.size.toUInt32
    out := out ++ chunks.getD i []
  return out

def keys : Array Bytes :=
  #[ bs "feed", bs "page", bs "q", bs "author", bs "tag", bs "flag", bs "n", bs "sort", bs "x"
   , bs "y", bs "z", bs "page_2", bs "fe%65d", bs "pag+e", bs "", bs "%" ]

def values : Array Bytes :=
  #[ bs "following", bs "global", bs "most-recent", bs "httpstatus", bs "a", bs "b", bs "c"
   , bs "1", bs "2", bs "0", bs "-5", bs "-0", bs "01", bs "9007199254740991"
   , bs "-9007199254740992", bs "true", bs "false", bs "", bs "x+y", bs "%C3%A9", bs "%FF"
   , bs "%00", bs "%2", bs "é", bs "%26", bs "=", bs "%F0%9F%9A%80" ]

/-- A raw query of `&`-joined `key[=value]` segments with occasional noise. -/
def randomQuery : Rnd Bytes := do
  let lead ← next 4
  let mut out : Bytes := if lead == 0 then bs "?" else []
  let n ← next 5
  for i in [0:n] do
    if i > 0 then out := out ++ bs "&"
    let noise ← next 8
    if noise == 0 then
      out := out ++ (← randomBytes)
    else
      out := out ++ keys.getD (← next keys.size.toUInt32) []
      if (← next 4) != 0 then
        out := out ++ bs "="
        out := out ++ values.getD (← next values.size.toUInt32) []
        if (← next 6) == 0 then
          out := out ++ values.getD (← next values.size.toUInt32) []
  return out

def nameChars : Array UInt8 :=
  (bs "AaBbZz09QxH").toArray

def randomName : Rnd Bytes := do
  let n ← next 8
  let mut out : Bytes := []
  for _ in [0:n] do
    let i ← next nameChars.size.toUInt32
    out := out ++ [nameChars.getD i 65]
  return out

def fuzzSeed : UInt32 := 0x51c0dec5
def fuzzCount : Nat := 60000

def line (tag : String) (b : Bytes) : String := tag ++ ":" ++ hex b ++ "\n"

def corpus (out : IO.FS.Stream) : IO Unit := do
  let mut buf := ""
  for q in edgeQueries do
    for i in [0:schemas.length] do
      buf := buf ++ line ("q" ++ toString i) (bs q)
  for b in edgeBytes ++ edgeQueries do
    buf := buf ++ line "e" (bs b)
  for b in edgeNames do
    buf := buf ++ line "k" (bs b)
  for c in (List.range 0x80) do
    buf := buf ++ line "e" [c.toUInt8, 0x25, 0x32]
  out.putStr buf
  buf := ""
  let mut state := fuzzSeed
  for k in [0:fuzzCount] do
    let ((tag, b), st) := (do
      let kind ← next 7
      if kind < 4 then
        let b ← randomQuery
        pure ("q" ++ toString kind, b)
      else if kind < 6 then
        let b ← randomBytes
        pure ("e", b)
      else
        let b ← randomName
        pure ("k", b)).run state
    state := st
    buf := buf ++ line tag b
    if k % 4096 == 0 then
      out.putStr buf
      buf := ""
  out.putStr buf

def run (out : IO.FS.Stream) (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let mut buf := ""
  let mut n := 0
  for l in text.splitOn "\n" do
    if l.isEmpty then continue
    match l.splitOn ":" with
    | [tag, h] =>
      match unhex h.toList with
      | some b =>
        buf := buf ++ runLine tag b ++ "\n"
        n := n + 1
        if n % 4096 == 0 then
          out.putStr buf
          buf := ""
      | none =>
        IO.eprintln s!"bad corpus line: {l}"
        return 1
    | _ =>
      IO.eprintln s!"bad corpus line: {l}"
      return 1
  out.putStr buf
  return 0

end Diff.QueryCodec

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match args with
  | ["corpus"] =>
    Diff.QueryCodec.corpus out
    return 0
  | ["run", path] => Diff.QueryCodec.run out path
  | _ =>
    IO.eprintln "usage: querycodec-diff corpus | run CORPUS"
    return 2
