import Diff.MeaningData

/-
The Lean side of the meaning differential test: for the rules of one
certificate, generated databases that satisfy the schema, and `meaning` of
every question on every row for every viewer and for no viewer. A script
asks the test oracle the same questions on the same databases and compares.

  meaning-diff DUMP DATABASES [SEED [CONSTS]]

DUMP is the output of `Diff.Meaning.printDump cert`. SEED defaults to
0x9e3779b9. CONSTS is a file with one line per constant of the schema, in
order: `null`, `true`, `false`, an integer, `r M E` for the number M * 2^E,
or `t TEXT`; without it the constants are generated for each database.

Output, one JSON object per line:

  {"tables":[{"name":T,"kind":K,"parent":P,"cols":[{"name":C,"kind":K}…]}…],
   "auth":T,"consts":[{"name":N,"kind":K}…],
   "questions":[{"table":T,"action":A,"own":B,"skipped":B}…]}
  {"db":{T:[{C:V…}…]…},"consts":[V…],"viewers":[null,ID…],"answers":[A…]}   per database
  {"done":true,"databases":N,"questions":N,"skipped":N,"decisions":N}

`answers` has one entry per question, in the order of the first line: `null`
for a skipped question, else one string per viewer, in the order of
`viewers`, holding `1` or `0` for each row of the question's table in the
order of `db` (for a tag, the rows of the tagged table). A question is
skipped when a policy it reads has a condition outside the modeled fragment.
-/
open Noon

namespace Diff.Meaning

/-! ## Random choices -/

abbrev Rnd := StateM UInt32

def next (n : Nat) : Rnd Nat :=
  modifyGet fun (s : UInt32) =>
    let s := s ^^^ (s <<< 13)
    let s := s ^^^ (s >>> 17)
    let s := s ^^^ (s <<< 5)
    (if n == 0 then 0 else s.toNat % n, s)

def pick {α} [Inhabited α] (xs : Array α) : Rnd α := do
  let i ← next xs.size
  pure (xs.getD i default)

def chance (num den : Nat) : Rnd Bool := do
  let i ← next den
  pure (decide (i < num))

/-! ## Questions -/

def hasOther : NE → Bool
  | .other _ => true
  | .and a b | .or a b => hasOther a || hasOther b
  | .not a => hasOther a
  | .any _ c => hasOther c
  | .call _ body => hasOther body
  | _ => false

def policyHasOther (R : Rules) (t : Table) : Bool :=
  match R.policy? t with
  | some p => p.rules.any fun r =>
      match r.cond with
      | some c => hasOther c
      | none => false
  | none => false

/-- The tables whose policies a question reads. -/
def involved (S : Schema) (q : Question) : List Table :=
  if q.own then [q.table]
  else
    let scopeOf (t : Table) : List Table :=
      match S.table? t with
      | some td =>
        match td.kind with
        | .entity (some s) => [s]
        | _ => []
      | none => []
    match S.table? q.table with
    | some td =>
      match td.kind with
      | .component target | .tag target => q.table :: target :: scopeOf target
      | _ => q.table :: scopeOf q.table
    | none => [q.table]

def skipped (S : Schema) (R : Rules) (q : Question) : Bool :=
  (involved S q).any (policyHasOther R)

def questions (S : Schema) : List Question :=
  S.tables.flatMap fun td =>
    [Action.read, .insert, .update, .delete].flatMap fun a =>
      [⟨td.name, a, false⟩, ⟨td.name, a, true⟩]

/-! ## Databases -/

/-- A database as the rows of each table, in schema order. -/
abbrev Data := List (Table × List Row)

def Data.fn (d : Data) : DB := fun t =>
  match d.find? (·.1 == t) with
  | some p => p.2
  | none => []

def idVal (n : Nat) : Val := .text (Bytes.ofString s!"r{n}")

instance : Inhabited Val := ⟨.null⟩
instance : Inhabited Noon.Dyadic := ⟨⟨0, 0⟩⟩

/-- A value of a kind, or `none` when a `NOT NULL` reference has no row to
refer to. -/
def genVal (S : Schema) (data : Data) (ids : Array Val) (kind : ColKind) (notNull : Bool) :
    Rnd (Option Val) := do
  if !notNull && (← chance 1 4) then return some .null
  match kind with
  | .int => return some (.int (← pick #[0, 1, 2, -1, 5]))
  | .bool => return some (.int (← pick #[0, 1]))
  | .real => return some (.real (← pick #[⟨0, 0⟩, ⟨1, 0⟩, ⟨3, -1⟩, ⟨-5, -2⟩, ⟨2, 0⟩]))
  | .text => return some (.text (Bytes.ofString (← pick #["", "a", "b", "ab", "A"])))
  | .id => return some (← pick (ids.push (.text (Bytes.ofString "zz"))))
  | .ref t =>
    let rows := data.fn t
    if rows.isEmpty then return (if notNull then none else some .null)
    else return some ((← pick rows.toArray).col S.idCol)
  | .enum vs =>
    if vs.isEmpty then return (if notNull then none else some .null)
    else return some (.text (← pick vs.toArray))

/-- The columns of a table that the schema constrains: the compiler's and
the declared ones. -/
def colsOf (S : Schema) (td : TableDef) : List Col :=
  (match td.kind with
   | .scope | .entity none => [S.idCol]
   | .entity (some _) => [S.idCol, S.scopeCol]
   | .component _ | .tag _ => [S.entityIdCol])
    ++ td.cols.map (·.name)

def refsOK (S : Schema) (data : Data) (td : TableDef) (r : Row) : Bool :=
  (colsOf S td).all fun c =>
    match S.refOf td.name c with
    | some target =>
      r.col c == .null || (data.fn target).any fun p => p.col S.idCol == r.col c
    | none => true

def uniqueOK (td : TableDef) (kept : List Row) (r : Row) : Bool :=
  td.indexes.all fun idx =>
    !idx.unique || !kept.any fun s =>
      idx.cols.all fun c => s.col c != .null && (s.col c).same (r.col c)

/-- One round of removing rows that break a unique index or refer to a row
that is gone. -/
def pruneOnce (S : Schema) (data : Data) : Data :=
  let data := data.map fun (t, rows) =>
    match S.table? t with
    | some td =>
      (t, rows.foldl (fun kept r => if uniqueOK td kept r then kept ++ [r] else kept) [])
    | none => (t, rows)
  data.map fun (t, rows) =>
    match S.table? t with
    | some td => (t, rows.filter (refsOK S data td))
    | none => (t, rows)

def size (d : Data) : Nat := (d.map (·.2.length)).sum

def prune (S : Schema) : Nat → Data → Data
  | 0, d => d
  | fuel + 1, d =>
    let d' := pruneOnce S d
    if size d' == size d then d' else prune S fuel d'

/-- Whether a database satisfies the schema, as `Schema.WF` states it. -/
def wfOK (S : Schema) (data : Data) : Bool :=
  S.tables.all fun td =>
    let rows := data.fn td.name
    let pairwise (ok : Row → Row → Bool) : Bool :=
      (List.range rows.length).all fun i =>
        (List.range i).all fun j => ok (rows.getD j []) (rows.getD i [])
    rows.all (fun r =>
        refsOK S data td r
          && (colsOf S td).all fun c =>
            match S.colInfo td.name c with
            | some (true, _) => r.col c != .null
            | _ => true)
      && pairwise (fun r s => !(r.col (S.pk td)).same (s.col (S.pk td)))
      && td.indexes.all fun idx =>
          !idx.unique || pairwise fun r s =>
            !idx.cols.all fun c => r.col c != .null && (r.col c).same (s.col c)

def genKeys (S : Schema) (pass : Nat) (data : Data) (counter : Nat) (td : TableDef) :
    Rnd (Option (List Row) × Nat) := do
  match td.kind, pass with
  | .scope, 0 | .entity none, 0 =>
    let n ← next 4
    return (some ((List.range n).map fun i => [(S.idCol, idVal (counter + i))]), counter + n)
  | .entity (some s), 1 =>
    let parents := (data.fn s).toArray
    let n ← if parents.isEmpty then pure 0 else next 4
    let mut rows : List Row := []
    for i in [0:n] do
      let p ← pick parents
      rows := rows ++ [[(S.idCol, idVal (counter + i)), (S.scopeCol, p.col S.idCol)]]
    return (some rows, counter + n)
  | .component target, 2 | .tag target, 2 =>
    let mut rows : List Row := []
    for p in data.fn target do
      if (← chance 1 2) then rows := rows ++ [[(S.entityIdCol, p.col S.idCol)]]
    return (some rows, counter)
  | _, _ => return (none, counter)

/-- A database satisfying the schema: at most three rows in each scope and
entity table. -/
def genData (S : Schema) : Rnd Data := do
  let mut data : Data := S.tables.map fun td => (td.name, [])
  let mut counter := 0
  for pass in [0:3] do
    for td in S.tables do
      let (rows?, c) ← genKeys S pass data counter td
      counter := c
      match rows? with
      | some rows => data := data.map fun p => if p.1 == td.name then (p.1, rows) else p
      | none => pure ()
  let ids : Array Val := (S.tables.flatMap fun td =>
    match td.kind with
    | .scope | .entity _ => (data.fn td.name).map (·.col S.idCol)
    | _ => []).toArray
  let keys := data
  let mut full : Data := []
  for td in S.tables do
    let mut rows : List Row := []
    for r in keys.fn td.name do
      let mut row : Option Row := some r
      for col in td.cols do
        match row, ← genVal S keys ids col.kind col.notNull with
        | some r, some v => row := some (r ++ [(col.name, v)])
        | _, _ => row := none
      match row with
      | some r => rows := rows ++ [r]
      | none => pure ()
    full := full ++ [(td.name, rows)]
  return prune S (size full + 1) full

/-! ## JSON -/

def jsonStr (b : Bytes) : String :=
  let body := b.foldl (fun (acc : List UInt8) c =>
    if c == 34 then acc ++ [92, 34] else if c == 92 then acc ++ [92, 92] else acc ++ [c]) []
  "\"" ++ ((String.fromUTF8? (ByteArray.mk body.toArray)).getD "?") ++ "\""

def nameJson (names : Names) (n : Name) : String := jsonStr (names.text n)

/-- A number `m * 2 ^ e` as an exact decimal. -/
def dyadicJson (d : Noon.Dyadic) : String :=
  if d.e ≥ 0 then toString (d.m * 2 ^ d.e.toNat)
  else
    let k := (-d.e).toNat
    let n := d.m.natAbs * 5 ^ k
    let frac := toString (n % 10 ^ k)
    (if d.m < 0 then "-" else "") ++ toString (n / 10 ^ k) ++ "."
      ++ String.ofList (List.replicate (k - frac.length) '0') ++ frac

def valJson (kind : Option ColKind) : Val → String
  | .null => "null"
  | .int i =>
    match kind with
    | some .bool => if i == 0 then "false" else "true"
    | _ => toString i
  | .real d => dyadicJson d
  | .text s => jsonStr s

def kindName : ColKind → String
  | .int => "int"
  | .real => "real"
  | .bool => "bool"
  | .text => "text"
  | .id => "id"
  | .ref _ => "ref"
  | .enum _ => "enum"

def kindOf (td : TableDef) (c : Col) : Option ColKind :=
  (td.cols.find? (·.name == c)).map (·.kind)

def listJson (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def objJson (xs : List (String × String)) : String :=
  "{" ++ ",".intercalate (xs.map fun p => p.1 ++ ":" ++ p.2) ++ "}"

def boolJson (b : Bool) : String := if b then "true" else "false"

def actionName : Action → String
  | .read => "read"
  | .insert => "insert"
  | .update => "update"
  | .delete => "delete"

def headerJson (p : Program) : String :=
  let S := p.schema
  let nm := nameJson p.names
  objJson [
    ("\"tables\"", listJson (S.tables.map fun td =>
      let (kind, parent) : String × String :=
        match td.kind with
        | .scope => ("\"scope\"", "null")
        | .entity none => ("\"entity\"", "null")
        | .entity (some s) => ("\"entity\"", nm s)
        | .component t => ("\"component\"", nm t)
        | .tag t => ("\"tag\"", nm t)
      objJson [("\"name\"", nm td.name), ("\"kind\"", kind), ("\"parent\"", parent),
        ("\"cols\"", listJson ((colsOf S td).map fun c =>
          objJson [("\"name\"", nm c),
            ("\"kind\"", "\"" ++ ((kindOf td c).map kindName).getD "text" ++ "\"")]))])),
    ("\"auth\"", (S.authUser.map nm).getD "null"),
    ("\"consts\"", listJson (S.consts.map fun c =>
      objJson [("\"name\"", nm c.name), ("\"kind\"", "\"" ++ kindName c.kind ++ "\"")])),
    ("\"questions\"", listJson ((questions S).map fun q =>
      objJson [("\"table\"", nm q.table), ("\"action\"", "\"" ++ actionName q.action ++ "\""),
        ("\"own\"", boolJson q.own), ("\"skipped\"", boolJson (skipped S p.rules q))]))]

def dataJson (p : Program) (data : Data) : String :=
  objJson (p.schema.tables.map fun td =>
    (nameJson p.names td.name, listJson ((data.fn td.name).map fun r =>
      objJson (r.map fun (c, v) => (nameJson p.names c, valJson (kindOf td c) v)))))

/-! ## Running -/

/-- The answers to one question for each viewer, and how many there are. -/
def answer (p : Program) (data : Data) (consts : Nat → Val) (viewers : List Viewer)
    (q : Question) : String × Nat :=
  let rows := data.fn (p.schema.rowTable q.table)
  let strs := viewers.map fun v =>
    let w : World := ⟨data.fn, v, consts, fun _ _ => false⟩
    String.ofList (rows.map fun r => if meaning p.schema p.rules w q r then '1' else '0')
  (listJson (strs.map fun s => "\"" ++ s ++ "\""), rows.length * viewers.length)

def parseConst (line : String) : Option Val :=
  match line.splitOn " " with
  | ["null"] => some .null
  | ["true"] => some (.int 1)
  | ["false"] => some (.int 0)
  | ["r", m, e] => do return .real ⟨← m.toInt?, ← e.toInt?⟩
  | "t" :: _ => some (.text (Bytes.ofString (String.ofList (line.toList.drop 2))))
  | [n] => n.toInt?.map .int
  | _ => none

def run (p : Program) (dbs : Nat) (seed : UInt32) (fixed : Option (List Val)) : IO UInt32 := do
  let out ← IO.getStdout
  let S := p.schema
  let qs := questions S
  let skips := qs.map (skipped S p.rules)
  out.putStrLn (headerJson p)
  let mut state := seed
  let mut decisions := 0
  for _ in [0:dbs] do
    let (data, s) := (genData S).run state
    state := s
    if !wfOK S data then
      IO.eprintln "meaning-diff: a generated database does not satisfy the schema"
      return 1
    let ids : Array Val := (S.tables.flatMap fun td => (data.fn td.name).map (·.col S.idCol)).toArray
    let mut constVals : List Val := []
    match fixed with
    | some vs => constVals := vs
    | none =>
      for c in S.consts do
        let (v, s) := (genVal S data ids c.kind (!c.nullable)).run state
        state := s
        constVals := constVals ++ [v.getD .null]
    let consts : Nat → Val := fun i => constVals.getD i .null
    let users : List Row :=
      match S.authUser with
      | some t => data.fn t
      | none => []
    let viewers : List Viewer := none :: users.map some
    let mut answers : List String := []
    for (q, skip) in qs.zip skips do
      if skip then answers := answers ++ ["null"]
      else
        let (a, n) := answer p data consts viewers q
        decisions := decisions + n
        answers := answers ++ [a]
    out.putStrLn (objJson [
      ("\"db\"", dataJson p data),
      ("\"consts\"", listJson ((S.consts.zip constVals).map fun (c, v) => valJson (some c.kind) v)),
      ("\"viewers\"", listJson ("null" :: users.map fun u => valJson none (u.col S.idCol))),
      ("\"answers\"", listJson answers)])
  out.putStrLn (objJson [("\"done\"", "true"), ("\"databases\"", toString dbs),
    ("\"questions\"", toString qs.length),
    ("\"skipped\"", toString (skips.filter id).length),
    ("\"decisions\"", toString decisions)])
  return 0

end Diff.Meaning

def main (args : List String) : IO UInt32 := do
  let usage : IO UInt32 := do
    IO.eprintln "usage: meaning-diff DUMP DATABASES [SEED [CONSTS]]"
    return 2
  match args with
  | dump :: dbs :: rest =>
    let some n := dbs.toNat? | usage
    let seed : Option Nat :=
      match rest with
      | s :: _ => s.toNat?
      | [] => some 0x9e3779b9
    let some seed := seed | usage
    let some p := Diff.Meaning.parse (← IO.FS.readFile dump)
      | do
        IO.eprintln "meaning-diff: the dump is not the output of `printDump`"
        return 2
    let fixed : Option (List Noon.Val) ←
      match rest with
      | [_, path] => do
        let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· != "")
        match lines.mapM Diff.Meaning.parseConst with
        | some vs =>
          if vs.length == p.schema.consts.length then pure (some vs)
          else
            IO.eprintln "meaning-diff: CONSTS must hold one line per constant of the schema"
            return 2
        | none =>
          IO.eprintln "meaning-diff: a line of CONSTS is not a value"
          return 2
      | _ => pure none
    Diff.Meaning.run p n (UInt32.ofNat seed) fixed
  | _ => usage
