import Noon.Select
import Noon.Js

/-
The Lean side of the SQL differential test: generated databases and
statements, each printed with its rendered SQL, its binds, and the rows the
model returns. `Diff/sql/check.mjs` runs the same SQL in `node:sqlite` and
compares.

  sql-diff DATABASES QUERIES   prints one JSON object per line: the DDL, then
                               for each database its rows and QUERIES queries

Comparisons are between values of one storage-class family or `NULL`, as the
statements Noon emits are; SQLite's affinity conversions never apply.
-/
open Noon

namespace Diff.Sql

/-! ## Names and tables -/

def nameList : List String :=
  ["id", "entity_id", "_scope", "t0", "t1", "t2", "t3", "a", "b", "c", "d", "ref", "k1", "k2",
   "x", "v0", "v1", "v2", "n", "ok"]

def names : Names := [nameList.map Bytes.ofString]

def nm (s : String) : Name := (nameList.idxOf? s).getD 0

/-- A column's storage class. -/
inductive Cls where
  | int | real | text
  deriving DecidableEq

/-- The tables: name, key column, and columns with their classes. -/
def tables : List (String × List (String × Cls)) :=
  [("t0", [("id", .text), ("a", .int), ("b", .real), ("c", .text), ("d", .int)]),
   ("t1", [("id", .text), ("ref", .text), ("a", .int), ("c", .text)]),
   ("t2", [("entity_id", .text), ("a", .int), ("c", .text)]),
   ("t3", [("id", .text), ("k1", .text), ("k2", .text), ("x", .int)])]

def ddl : List String :=
  ["CREATE TABLE t0 (id TEXT PRIMARY KEY, a INTEGER, b REAL, c TEXT, d INTEGER) STRICT",
   "CREATE TABLE t1 (id TEXT PRIMARY KEY, ref TEXT, a INTEGER, c TEXT) STRICT",
   "CREATE TABLE t2 (entity_id TEXT PRIMARY KEY, a INTEGER, c TEXT) STRICT",
   "CREATE TABLE t3 (id TEXT PRIMARY KEY, k1 TEXT, k2 TEXT, x INTEGER) STRICT",
   "CREATE UNIQUE INDEX t3_k ON t3(k1, k2)"]

def colsOf (t : String) : List (String × Cls) :=
  ((tables.find? (·.1 == t)).map (·.2)).getD []

/-! ## Random values -/

instance : Inhabited CmpOp := ⟨.eq⟩
instance : Inhabited SqlB := ⟨.tt⟩
instance : Inhabited SqlPredicate := ⟨.tt⟩
instance : Inhabited Noon.Dyadic := ⟨⟨0, 0⟩⟩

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

def ints : Array Int :=
  #[0, 1, -1, 2, 3, 9007199254740991, 9007199254740992, 9007199254740993, -9007199254740993]

/-- `⟨0, 1⟩` stands for `-0.0`: the model reads it as zero. -/
def reals : Array Noon.Dyadic :=
  #[⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, -1⟩, ⟨3, -1⟩, ⟨-1, -1⟩, ⟨1, -1074⟩, ⟨1, 53⟩,
    ⟨9007199254740991, 0⟩, ⟨-3, 0⟩, ⟨1, 1023⟩]

def texts : Array String := #["", "a", "b", "ab", "é", "퟿", "", "😀", "A", "it's"]

def genVal (c : Cls) (nullable : Bool := true) : Rnd Val := do
  if nullable && (← chance 1 5) then return .null
  match c with
  | .int => return .int (← pick ints)
  | .real => return .real (← pick reals)
  | .text => return .text (Bytes.ofString (← pick texts))

/-- A value as `node:sqlite` receives it as a bind: numbers are `REAL`. -/
def genBind (c : Cls) : Rnd Val := do
  if (← chance 1 6) then return .null
  match c with
  | .int | .real =>
    if (← chance 1 2) then return Val.bindInt (← pick #[0, 1, -1, 2, 3, 9007199254740991])
    else return .real (← pick reals)
  | .text => return .text (Bytes.ofString (← pick texts))

/-! ## Databases -/

structure Db where
  rows : List (String × List Row)

def Db.fn (d : Db) : DB := fun t =>
  match d.rows.find? (fun p => nm p.1 == t) with
  | some p => p.2
  | none => []

def genRows (t : String) : Rnd (List Row) := do
  let n ← next 7
  let cols := colsOf t
  let mut out : List Row := []
  let mut seen : List (Val × Val) := []
  for i in [0:n] do
    let mut row : Row := []
    for (c, cls) in cols do
      let v ←
        if c == "id" || c == "entity_id" then
          pure (Val.text (Bytes.ofString (texts.getD i "")))
        else genVal cls
      row := row ++ [(nm c, v)]
    -- keep `UNIQUE (k1, k2)`: a repeated pair without `NULL` gets a `NULL`
    if t == "t3" then
      let k := (row.col (nm "k1"), row.col (nm "k2"))
      if k.1 != .null && k.2 != .null && seen.contains k then
        row := row.map fun p => if p.1 == nm "k2" then (p.1, Val.null) else p
      else seen := k :: seen
    out := out ++ [row]
  return out

def genDb : Rnd Db := do
  let mut rows := []
  for (t, _) in tables do
    rows := rows ++ [(t, ← genRows t)]
  return ⟨rows⟩

/-! ## Terms -/

def clsCols (t : String) (c : Cls) : Array String :=
  ((colsOf t).filter fun p =>
    match c, p.2 with
    | .text, .text => true
    | .text, _ => false
    | _, .text => false
    | _, _ => true).map (·.1) |>.toArray

/-- A term of a class family (`.text`, or a number for `.int`), reading the
subject table `subj` and the local tables `ctx`. -/
def genTerm (subj : String) (ctx : List String) (c : Cls) : Rnd Term := do
  let k ← next 10
  let numeric := c != .text
  if k < 3 then
    let cs := clsCols subj c
    if cs.size > 0 then return .subj (nm (← pick cs))
  if k < 5 && !ctx.isEmpty then
    let i ← next ctx.length
    let cs := clsCols (ctx.getD i "t0") c
    if cs.size > 0 then return .loc i (nm (← pick cs))
  if k == 5 && !numeric then return .viewer
  if k == 6 then return .viewerCol (nm (if numeric then "a" else "c"))
  if k == 7 then
    let i ← next 2
    return .const (if numeric then i else 2 + i)
  if numeric then
    if (← chance 1 3) then return .lit (.bool (← chance 1 2))
    else return .lit (.int (← pick ints))
  else return .lit (.str (Bytes.ofString (← pick texts)))

def genCls : Rnd Cls := do
  if (← chance 1 2) then pure .text else pure .int

def ops : Array CmpOp := #[.eq, .ne, .is, .isNot, .lt, .le, .gt, .ge]

partial def genB (subj : String) (ctx : List String) (depth : Nat) : Rnd SqlB := do
  let k ← next (if depth == 0 then 7 else 12)
  match k with
  | 0 => return (if (← chance 1 2) then .tt else .ff)
  | 1 | 2 =>
    let c ← genCls
    return .cmp (← genTerm subj ctx c) (← pick ops) (← genTerm subj ctx c)
  | 3 =>
    let c ← genCls
    let n ← next 4
    let mut xs := []
    for _ in [0:n] do xs := xs ++ [← genTerm subj ctx c]
    return .inList (← genTerm subj ctx c) xs
  | 4 => return .truthy (← genTerm subj ctx .int)
  | 5 => return .isNull (← genTerm subj ctx (← genCls)) (← chance 1 2)
  | 6 => return .viewerPresent
  | 7 | 8 =>
    let t ← pick #["t0", "t1", "t2", "t3"]
    if (← chance 1 6) then return .exist (nm t) .tt
    return .exist (nm t) (← genB subj (ctx ++ [t]) (depth - 1))
  | 9 => return .and (← genB subj ctx (depth - 1)) (← genB subj ctx (depth - 1))
  | 10 => return .or (← genB subj ctx (depth - 1)) (← genB subj ctx (depth - 1))
  | _ => return .not (← genB subj ctx (depth - 1))

/-! ## Statements and their environments -/

structure Case where
  stmt : Stmt
  env : QEnv
  ordered : Bool

def genPVal (c : Cls) (params : List Val) : Rnd (PVal × List Val) := do
  if (← chance 1 3) then
    let x ← (match c with
      | .text => do pure (Lit.str (Bytes.ofString (← pick texts)))
      | _ => do
        if (← chance 1 3) then pure (Lit.bool (← chance 1 2)) else pure (Lit.int (← pick ints)))
    return (.lit x, params)
  else
    let v ← genBind c
    return (.bind params.length, params ++ [v])

partial def genPredicate (src1 : Bool) (depth : Nat) (params : List Val) :
    Rnd (SqlPredicate × List Val) := do
  let k ← next (if depth == 0 then 5 else 8)
  let c ← genCls
  let col := nm (← pick (clsCols "t0" c))
  match k with
  | 0 => return ((if (← chance 1 2) then .tt else .ff), params)
  | 1 | 2 =>
    let useSrc1 := src1 && (← chance 1 3)
    let src := if useSrc1 then 1 else 0
    let col' := if useSrc1 then nm "c" else col
    let c' := if useSrc1 then Cls.text else c
    let (v, params) ← genPVal c' params
    return (.cmp src col' (← pick ops) v, params)
  | 3 =>
    let useSrc1 := src1 && (← chance 1 3)
    let src := if useSrc1 then 1 else 0
    let col' := if useSrc1 then nm "c" else col
    let c' := if useSrc1 then Cls.text else c
    let n ← next 4
    let mut vs := []
    let mut params := params
    for _ in [0:n] do
      let (v, ps) ← genPVal c' params
      vs := vs ++ [v]
      params := ps
    return (.inList src col' vs, params)
  | 4 =>
    if src1 && (← chance 1 2) then return (.isNull 1 (nm "entity_id") (← chance 1 2), params)
    return (.isNull 0 col (← chance 1 2), params)
  | 5 =>
    let (a, params) ← genPredicate src1 (depth - 1) params
    let (b, params) ← genPredicate src1 (depth - 1) params
    return (.and a b, params)
  | 6 =>
    let (a, params) ← genPredicate src1 (depth - 1) params
    let (b, params) ← genPredicate src1 (depth - 1) params
    return (.or a b, params)
  | _ =>
    let key := nm (← pick (clsCols "t0" c))
    let (a, params) ← genPredicate false (depth - 1) params
    return (.inSelect 0 col (nm "t0") key a, params)

/-- A filter over the sources `srcs` (tables by source, the rows of enclosing
relational `EXISTS` last), with column-to-column comparisons across them and
nested `EXISTS` / `NOT EXISTS` whose policy boolean is about their own row. -/
partial def genExistsPredicate (srcs : List String) (depth : Nat) (params : List Val) :
    Rnd (SqlPredicate × List Val) := do
  let k ← next (if depth == 0 then 4 else 7)
  let c ← genCls
  let s ← next srcs.length
  let t := srcs.getD s "t0"
  let col := nm (← pick (clsCols t c))
  match k with
  | 0 | 1 =>
    let (v, params) ← genPVal c params
    return (.cmp s col (← pick ops) v, params)
  | 2 =>
    let s2 ← next srcs.length
    let col2 := nm (← pick (clsCols (srcs.getD s2 "t0") c))
    return (.cmpCol s col (← pick ops) s2 col2, params)
  | 3 => return (.isNull s col (← chance 1 2), params)
  | 4 | 5 =>
    let tbl ← pick #["t0", "t1", "t2", "t3"]
    let (p, params) ← genExistsPredicate (srcs ++ [tbl]) (depth - 1) params
    let pol ← if (← chance 1 2) then pure SqlB.tt else genB tbl [] 1
    return (.exists (nm tbl) p pol (← chance 1 2), params)
  | _ =>
    let (a, params) ← genExistsPredicate srcs (depth - 1) params
    let (b, params) ← genExistsPredicate srcs (depth - 1) params
    return ((if (← chance 1 2) then .and a b else .or a b), params)

def genEnv (params : List Val) : Rnd QEnv := do
  let present ← chance 2 3
  let viewerId ← if present then pure (Val.text (Bytes.ofString (← pick texts))) else pure .null
  let va ← genBind .int
  let vc ← genBind .text
  let c0 ← genBind .int
  let c1 ← genBind .real
  let c2 ← genBind .text
  let c3 ← genBind .text
  let mut image : Row := []
  for (c, cls) in colsOf "t0" do
    image := image ++ [(nm c, ← genBind cls)]
  return {
    params
    viewerId
    viewerRow := if present then [(nm "a", va), (nm "c", vc)] else []
    consts := fun i => [c0, c1, c2, c3].getD i .null
    image }

def genSelect : Rnd Case := do
  let join ← chance 1 2
  let unaliased := !join && (← chance 1 8)
  let count ← chance 1 6
  let mut params : List Val := []
  let mut projs : List Proj := [.col 0 (nm "id")]
  if (← chance 1 2) then projs := projs ++ [.col 0 (nm (← pick #["a", "b", "c", "d"]))]
  if !unaliased && (← chance 2 3) then projs := projs ++ [.named (← genB "t0" [] 2) (nm "v0")]
  if join then
    let subj ← next 2
    let b ← if (← chance 1 3) then pure SqlB.tt else genB (if subj == 0 then "t0" else "t2") [] 1
    projs := projs ++ [.present 1 (nm "entity_id") subj b (nm "v1")]
    if (← chance 1 2) then projs := projs ++ [.colAs 1 (nm "c") (nm "v2")]
  if (← chance 1 8) then projs := projs ++ [.one (some (nm "ok"))]
  let mut wheres : List WherePart := []
  let nw ← next 3
  for _ in [0:nw] do
    if !unaliased && (← chance 1 3) then
      let tbl ← pick #["t0", "t1", "t2", "t3"]
      let srcs := if join then ["t0", "t2"] else ["t0"]
      let (p, ps) ← genExistsPredicate (srcs ++ [tbl]) 2 params
      params := ps
      let pol ← if (← chance 1 2) then pure SqlB.tt else genB tbl [] 1
      wheres := wheres ++ [.predicate (.exists (nm tbl) p pol (← chance 1 2))]
    else if unaliased || (← chance 1 2) then
      let (p, ps) ← genPredicate join 2 params
      params := ps
      wheres := wheres ++ [.predicate p]
    else wheres := wheres ++ [.policy (← genB "t0" [] 2)]
  let ordered ← chance 2 3
  let mut order : List OrderKey := []
  let mut limit : Option Lim := none
  let mut offset : Option Lim := none
  if ordered && !count then
    if join && (← chance 1 3) then
      order := [⟨1, nm "c", ← chance 1 2, ← chance 1 2, ← pick #[none, some true, some false]⟩]
    else if (← chance 1 2) then
      order := [⟨0, nm (← pick #["a", "b", "c", "d"]), ← chance 1 2, ← chance 1 2,
        ← pick #[none, some true, some false]⟩]
    order := order ++ [⟨0, nm "id", ← chance 1 2, ← chance 1 3, none⟩]
    if (← chance 1 3) then
      if (← chance 1 2) then limit := some (.lit (← pick #[0, 1, 2, 3, 4, -1]))
      else
        limit := some (.bind params.length)
        let limVal ← pick #[Val.bindInt (-1), Val.bindInt 0, Val.bindInt 1, Val.bindInt 2,
          Val.bindInt 3, Val.bindInt 4]
        params := params ++ [limVal]
      if (← chance 1 2) then
        if (← chance 1 2) then offset := some (.lit (← pick #[0, 1, 2, 3, -1]))
        else
          offset := some (.bind params.length)
          let offVal ← pick #[Val.bindInt (-1), Val.bindInt 0, Val.bindInt 1, Val.bindInt 2,
            Val.bindInt 3]
          params := params ++ [offVal]
  let sel : Select := {
    projs := if count then [.count (nm "n")] else projs
    source := some ⟨nm "t0", if unaliased then none else some .t⟩
    joins := if join then [⟨true, nm "t2", .comp (nm "t2"), nm "entity_id", 0, nm "id"⟩] else []
    subj := 0
    locals := []
    wheres
    order
    limit
    offset
    wire := [] }
  return ⟨.select sel, ← genEnv params, ordered || count⟩

/-- `SELECT DISTINCT` of projected columns, ordered by some of them and then
by the rest ascending (a total order on distinct rows), with `LIMIT` and
`OFFSET` half the time. -/
def genDistinct : Rnd Case := do
  let join ← chance 1 3
  let pool : Array (Nat × String) :=
    if join then #[(0, "a"), (0, "b"), (0, "c"), (0, "d"), (1, "a"), (1, "c")]
    else #[(0, "a"), (0, "b"), (0, "c"), (0, "d")]
  let n := 1 + (← next 3)
  let mut cols : List (Nat × String) := []
  for _ in [0:n] do
    let c ← pick pool
    if !cols.contains c then cols := cols ++ [c]
  let names := #["v0", "v1", "v2"]
  let mut projs : List Proj := []
  let mut i := 0
  for (s, c) in cols do
    if (← chance 1 2) then projs := projs ++ [.col s (nm c)]
    else projs := projs ++ [.colAs s (nm c) (nm (names.getD i "v0"))]
    i := i + 1
  let mut params : List Val := []
  let mut wheres : List WherePart := []
  if (← chance 1 2) then
    let (p, ps) ← genPredicate join 1 params
    params := ps
    wheres := [.predicate p]
  let text (c : String) : Bool := c == "c"
  let lead ← next (cols.length + 1)
  let mut order : List OrderKey := []
  let mut k := 0
  for (s, c) in cols do
    if k < lead then
      order := order ++ [⟨s, nm c, text c, ← chance 1 2, ← pick #[none, some true, some false]⟩]
    else order := order ++ [⟨s, nm c, text c, false, some false⟩]
    k := k + 1
  let mut limit : Option Lim := none
  let mut offset : Option Lim := none
  if (← chance 1 2) then
    limit := some (.bind params.length)
    params := params ++ [Val.bindInt (← pick #[0, 1, 2, 3])]
    if (← chance 1 2) then
      offset := some (.bind params.length)
      params := params ++ [Val.bindInt (← pick #[0, 1, 2])]
  let sel : Select := {
    projs
    source := some ⟨nm "t0", some .t⟩
    joins := if join then [⟨true, nm "t2", .comp (nm "t2"), nm "entity_id", 0, nm "id"⟩] else []
    subj := 0
    locals := []
    wheres
    order
    limit
    offset
    wire := []
    distinct := true }
  return ⟨.select sel, ← genEnv params, true⟩

/-- The join form: `t1` is the policy table and a local row, `t0` the slice,
and half the time a second `LEFT JOIN` on `t2` with a presence column. -/
def genJoin : Rnd Case := do
  let rest ← genB "t0" ["t1"] 1
  let multi ← chance 1 2
  let mut projs : List Proj := [.col 1 (nm "id"), .col 1 (nm "a")]
  let mut joins : List Join := [⟨false, nm "t0", .t, nm "id", 0, nm "ref"⟩]
  if multi then
    let pb ← if (← chance 1 2) then pure SqlB.tt else genB "t0" ["t1"] 1
    projs := projs ++ [.present 2 (nm "entity_id") 1 pb (nm "v1")]
    joins := joins ++ [⟨true, nm "t2", .comp (nm "t2"), nm "entity_id", 1, nm "id"⟩]
  let sel : Select := {
    projs
    source := some ⟨nm "t1", some (.p 1)⟩
    joins
    subj := 1
    locals := [0]
    wheres := [.policy (.cmp (.loc 0 (nm "c")) .eq .viewer), .policy rest]
    order := []
    limit := none
    offset := none
    wire := [] }
  return ⟨.select sel, ← genEnv [], false⟩

def genGuard : Rnd Case := do
  let b ← if (← chance 1 5) then pure SqlB.tt else genB "t0" [] 2
  let id ← if (← chance 1 8) then pure Val.null else pure (Val.text (Bytes.ofString (← pick texts)))
  return ⟨.guard (nm "t0") (nm "id") b (nm "ok"), ← genEnv [id], true⟩

def genImage : Rnd Case := do
  let b0 ← genB "t0" [] 2
  let b1 ← genB "t0" [] 2
  return ⟨.image (nm "t0") [(b0, nm "v0"), (b1, nm "v1")], ← genEnv [], true⟩

def genCase : Rnd Case := do
  match ← next 10 with
  | 0 => genJoin
  | 1 | 2 => genGuard
  | 3 | 4 => genImage
  | 5 => genDistinct
  | _ => genSelect

/-! ## Output -/

def str (b : Bytes) : String := String.fromUTF8! (ByteArray.mk b.toArray)

def jsonStr (b : Bytes) : String := str (34 :: jsonInto b [])

def valJson : Val → String
  | .null => "null"
  | .int i => "{\"i\":\"" ++ toString i ++ "\"}"
  | .real d =>
    if d.m == 0 && d.e == 1 then "{\"r\":\"-0\"}"
    else "{\"r\":[\"" ++ toString d.m ++ "\"," ++ toString d.e ++ "]}"
  | .text s => "{\"t\":" ++ jsonStr s ++ "}"

def listJson (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

def bindVal (env : QEnv) : Bind → Val
  | .viewerId => env.viewerId
  | .viewerCol c => env.viewerRow.col c
  | .const i => env.consts i
  | .img c => env.image.col c
  | .param i => env.params.getD i .null

def dbJson (d : Db) : String :=
  "{\"db\":{" ++ ",".intercalate (d.rows.map fun (t, rows) =>
    "\"" ++ t ++ "\":" ++ listJson (rows.map fun r => listJson (r.map fun p => valJson p.2)))
    ++ "}}"

def caseJson (d : Db) (c : Case) : String :=
  let rows := (c.stmt.rows d.fn c.env).getD []
  "{\"sql\":" ++ jsonStr (render names c.stmt)
    ++ ",\"binds\":" ++ listJson (c.stmt.binds.map fun b => valJson (bindVal c.env b))
    ++ ",\"ordered\":" ++ (if c.ordered then "true" else "false")
    ++ ",\"rows\":" ++ listJson (rows.map fun r => listJson (r.map valJson)) ++ "}"

def run (dbs queries : Nat) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn ("{\"ddl\":" ++ listJson (ddl.map fun s => jsonStr (Bytes.ofString s)) ++ "}")
  let mut state : UInt32 := 0x9e3779b9
  for _ in [0:dbs] do
    let (d, s) := genDb.run state
    state := s
    let mut buf := dbJson d ++ "\n"
    for _ in [0:queries] do
      let (c, s) := genCase.run state
      state := s
      buf := buf ++ caseJson d c ++ "\n"
    out.putStr buf

end Diff.Sql

def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some dbs, some queries] =>
    Diff.Sql.run dbs queries
    return 0
  | _ =>
    IO.eprintln "usage: sql-diff DATABASES QUERIES"
    return 2
