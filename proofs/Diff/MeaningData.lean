import Noon.Cert

/-
The names, schema, and rules of a certificate as one line of numbers, and
back. `printDump cert`, run by `#eval` next to a certificate, writes the line
that `meaning-diff` reads.
-/
open Noon

namespace Diff.Meaning

/-! ## Writing -/

def encBool (b : Bool) : List Nat := [if b then 1 else 0]

def encInt (i : Int) : List Nat := if i < 0 then [1, (-i).toNat] else [0, i.toNat]

def encBytes (b : Bytes) : List Nat := b.length :: b.map (·.toNat)

def encList {α} (f : α → List Nat) (l : List α) : List Nat := l.length :: l.flatMap f

def encOpt {α} (f : α → List Nat) : Option α → List Nat
  | none => [0]
  | some x => 1 :: f x

def encKind : ColKind → List Nat
  | .int => [0]
  | .real => [1]
  | .bool => [2]
  | .text => [3]
  | .id => [4]
  | .ref t => [5, t]
  | .enum vs => 6 :: encList encBytes vs

def encColumn (c : Column) : List Nat :=
  c.name :: encKind c.kind ++ encBool c.notNull ++ encBool c.server ++ encBool c.stamped

def encIndex (i : Index) : List Nat := i.name :: encBool i.unique ++ encList (fun c => [c]) i.cols

def encTableKind : TableKind → List Nat
  | .scope => [0]
  | .entity none => [1]
  | .entity (some s) => [2, s]
  | .component t => [3, t]
  | .tag t => [4, t]

def encTable (t : TableDef) : List Nat :=
  t.name :: encTableKind t.kind ++ encBool t.server ++ encList encColumn t.cols
    ++ encList encIndex t.indexes

def encConst (c : ConstDef) : List Nat := c.name :: encKind c.kind ++ encBool c.nullable

def encSchema (S : Schema) : List Nat :=
  [S.idCol, S.entityIdCol, S.scopeCol] ++ encList encTable S.tables
    ++ encOpt (fun t => [t]) S.authUser ++ encList encConst S.consts

def encLit : Lit → List Nat
  | .str s => 0 :: encBytes s
  | .int n => 1 :: encInt n
  | .bool b => 2 :: encBool b

def encNT : NT → List Nat
  | .col v c => [0, v, c]
  | .viewerId => [1]
  | .viewerCol c => [2, c]
  | .lit x => 3 :: encLit x
  | .const i => [4, i]

def encArg : NArg → List Nat
  | .row v => [0, v]
  | .idOf t tbl => 1 :: encNT t ++ [tbl]

def encOp : CmpOp → Nat
  | .eq => 0 | .ne => 1 | .is => 2 | .isNot => 3 | .lt => 4 | .le => 5 | .gt => 6 | .ge => 7

def encNE : NE → List Nat
  | .tt => [0]
  | .ff => [1]
  | .cmp op a b => 2 :: encOp op :: encNT a ++ encNT b
  | .isNone a neg => 3 :: encNT a ++ encBool neg
  | .truthy a => 4 :: encNT a
  | .and a b => 5 :: encNE a ++ encNE b
  | .or a b => 6 :: encNE a ++ encNE b
  | .not a => 7 :: encNE a
  | .has tag a => 8 :: tag :: encNT a
  | .present comp a => 9 :: comp :: encNT a
  | .any t c => 10 :: t :: encNE c
  | .call args body => 11 :: encList encArg args ++ encNE body
  | .other i => [12, i]

def encAction : Action → Nat
  | .read => 0 | .insert => 1 | .update => 2 | .delete => 3

def encRule (r : Rule) : List Nat :=
  (match r.effect with
   | .allow => 0
   | .forbid => 1)
    :: encList (fun a => [encAction a]) r.actions
    ++ [match r.audience with
        | .viewer => 0
        | .pub => 1]
    ++ encOpt encNE r.cond

def encPolicy (p : PolicyDef) : List Nat := p.table :: encList encRule p.rules

/-- The first line of a dump. -/
def magic : String := "noon-meaning-dump 1"

/-- The dump of a certificate: the magic line, then its names, schema, and
rules as numbers separated by spaces. -/
def dump (c : Certificate) : String :=
  let toks := encList (encList encBytes) c.names ++ encSchema c.schema
    ++ encList encPolicy c.rules
  magic ++ "\n" ++ " ".intercalate (toks.map toString) ++ "\n"

def printDump (c : Certificate) : IO Unit := do
  (← IO.getStdout).putStr (dump c)

/-! ## Reading -/

abbrev P := StateT (List Nat) Option

def nat : P Nat := fun s =>
  match s with
  | x :: xs => some (x, xs)
  | [] => none

def bad {α} : P α := fun _ => none

def decBool : P Bool := do return (← nat) != 0

def decInt : P Int := do
  let neg ← nat
  let n ← nat
  return if neg != 0 then -(n : Int) else n

def times {α} (p : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← p
    let xs ← times p n
    return x :: xs

def decList {α} (p : P α) : P (List α) := do times p (← nat)

def decBytes : P Bytes := decList (do return (← nat).toUInt8)

def decOpt {α} (p : P α) : P (Option α) := do
  if (← nat) == 0 then return none else return some (← p)

def decKind : P ColKind := do
  match ← nat with
  | 0 => return .int
  | 1 => return .real
  | 2 => return .bool
  | 3 => return .text
  | 4 => return .id
  | 5 => return .ref (← nat)
  | 6 => return .enum (← decList decBytes)
  | _ => bad

def decColumn : P Column := do
  return ⟨← nat, ← decKind, ← decBool, ← decBool, ← decBool⟩

def decIndex : P Index := do
  return ⟨← nat, ← decBool, ← decList nat⟩

def decTableKind : P TableKind := do
  match ← nat with
  | 0 => return .scope
  | 1 => return .entity none
  | 2 => return .entity (some (← nat))
  | 3 => return .component (← nat)
  | 4 => return .tag (← nat)
  | _ => bad

def decTable : P TableDef := do
  return ⟨← nat, ← decTableKind, ← decBool, ← decList decColumn, ← decList decIndex⟩

def decConst : P ConstDef := do
  return ⟨← nat, ← decKind, ← decBool⟩

def decSchema : P Schema := do
  return ⟨← nat, ← nat, ← nat, ← decList decTable, ← decOpt nat, ← decList decConst⟩

def decLit : P Lit := do
  match ← nat with
  | 0 => return .str (← decBytes)
  | 1 => return .int (← decInt)
  | 2 => return .bool (← decBool)
  | _ => bad

def decNT : P NT := do
  match ← nat with
  | 0 => return .col (← nat) (← nat)
  | 1 => return .viewerId
  | 2 => return .viewerCol (← nat)
  | 3 => return .lit (← decLit)
  | 4 => return .const (← nat)
  | _ => bad

def decArg : P NArg := do
  match ← nat with
  | 0 => return .row (← nat)
  | 1 => return .idOf (← decNT) (← nat)
  | _ => bad

def decOp : P CmpOp := do
  match ← nat with
  | 0 => return .eq
  | 1 => return .ne
  | 2 => return .is
  | 3 => return .isNot
  | 4 => return .lt
  | 5 => return .le
  | 6 => return .gt
  | 7 => return .ge
  | _ => bad

partial def decNE : P NE := do
  match ← nat with
  | 0 => return .tt
  | 1 => return .ff
  | 2 => return .cmp (← decOp) (← decNT) (← decNT)
  | 3 => return .isNone (← decNT) (← decBool)
  | 4 => return .truthy (← decNT)
  | 5 => return .and (← decNE) (← decNE)
  | 6 => return .or (← decNE) (← decNE)
  | 7 => return .not (← decNE)
  | 8 => return .has (← nat) (← decNT)
  | 9 => return .present (← nat) (← decNT)
  | 10 => return .any (← nat) (← decNE)
  | 11 => return .call (← decList decArg) (← decNE)
  | 12 => return .other (← nat)
  | _ => bad

def decAction : P Action := do
  match ← nat with
  | 0 => return .read
  | 1 => return .insert
  | 2 => return .update
  | 3 => return .delete
  | _ => bad

def decRule : P Rule := do
  let effect ← (do
    match ← nat with
    | 0 => return Effect.allow
    | 1 => return Effect.forbid
    | _ => bad)
  let actions ← decList decAction
  let audience ← (do
    match ← nat with
    | 0 => return Audience.viewer
    | 1 => return Audience.pub
    | _ => bad)
  return ⟨effect, actions, audience, ← decOpt decNE⟩

def decPolicy : P PolicyDef := do
  return ⟨← nat, ← decList decRule⟩

/-- What a dump holds. -/
structure Program where
  names : Names
  schema : Schema
  rules : Rules

def decProgram : P Program := do
  return ⟨← decList (decList decBytes), ← decSchema, ← decList decPolicy⟩

/-- The program of a dump, or `none` when the text is not one. -/
def parse (text : String) : Option Program :=
  match text.splitOn "\n" with
  | first :: line :: _ =>
    if first != magic then none
    else do
      let toks ← (line.splitOn " ").mapM String.toNat?
      let (p, rest) ← decProgram.run toks
      if rest.isEmpty then some p else none
  | _ => none

end Diff.Meaning
