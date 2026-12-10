import Noon.Cert

/-
Diagnostics for a certificate that `certify` rejects. `explain` walks the
items of the check in the order `certify` evaluates them and returns the
first one that fails. It is an ordinary function, run by `#eval`; no theorem
depends on it.
-/
namespace Noon

/-- The first failing item of a certificate check: the item of the check
(1–5), the statement-table index and the question when the item has them,
and what is wrong. -/
structure Failure where
  item : Nat
  stmt : Option Nat
  question : Option Question
  message : String
  deriving Repr

/-- A name of the name table as text, or `#n` for a name outside it. -/
def nameStr (names : Names) (n : Name) : String :=
  match String.fromUTF8? (ByteArray.mk (names.text n).toArray) with
  | some s => if s.isEmpty then s!"#{n}" else s
  | none => s!"#{n}"

def Action.describe : Action → String
  | .read => "read"
  | .insert => "insert"
  | .update => "update"
  | .delete => "delete"

def Question.describe (names : Names) (q : Question) : String :=
  (if q.own then "own " else "") ++ q.action.describe ++ " on `" ++ nameStr names q.table ++ "`"

def Failure.line (names : Names) (f : Failure) : String :=
  s!"item {f.item}"
    ++ (match f.stmt with
        | some i => s!": statement {i}"
        | none => "")
    ++ (match f.question with
        | some q => ": question " ++ q.describe names
        | none => "")
    ++ ": " ++ f.message

def Slot.bool : Slot → SqlB
  | .guard _ _ b | .named _ b | .part _ b | .present _ _ _ _ b | .image _ b | .viewer _ b
  | .existsPol _ b => b

def Slot.describe : Slot → String
  | .guard .. => "guard"
  | .named .. => "result column"
  | .part .. => "`WHERE` part"
  | .present .. => "presence column"
  | .image .. => "image column"
  | .viewer .. => "viewer column"
  | .existsPol .. => "`EXISTS` policy"

/-- Why a policy boolean is not what its label says. -/
def explainSlot (c : Certificate) (i k : Nat) (joined : Bool) (s : Slot) (l : Label) :
    Option Failure :=
  if s.ok c.schema c.rules c.rowByRow joined l then none
  else
    let fail (q : Option Question) (m : String) : Option Failure :=
      some ⟨3, some i, q, s!"policy boolean {k} ({s.describe}): {m}"⟩
    match l with
    | .atom q _ => fail (some q) "the question is not listed as decided row by row"
    | .plain => fail none s!"a plain {s.describe} must hold no policy"
    | .join => fail none "a join label on a statement without a join question"
    | .question q =>
      match lower c.schema c.rules q with
      | .residual => fail (some q) "the lowering is residual"
      | .sql g =>
        let accepted :=
          match s with
          | .viewer .. => checkViewer (.sql g) s.bool
          | .present sel .. => checkLift (.sql g) sel.locals.length s.bool
          | _ => check (.sql g) s.bool
        if accepted then fail (some q) "the position does not fit the label"
        else fail (some q) "the boolean is not the lowering of the question"
    | .byId q =>
      let col :=
        match s with
        | .image .. => c.schema.idCol
        | _ => c.schema.scopeCol
      match lowerById c.schema c.rules q col with
      | .residual => fail (some q) "the lowering by id is residual"
      | .sql g =>
        if check (.sql g) s.bool then fail (some q) "the position does not fit the label"
        else fail (some q) "the boolean is not the lowering of the question by id"

def explainSlots (c : Certificate) (i : Nat) (joined : Bool) :
    Nat → List Slot → List Label → Option Failure
  | _, [], [] => none
  | k, s :: ss, l :: ls =>
    (explainSlot c i k joined s l).orElse fun _ => explainSlots c i joined (k + 1) ss ls
  | k, ss, ls =>
    some ⟨3, some i, none,
      s!"{k + ls.length} labels for {k + ss.length} policy booleans"⟩

def explainEntry (c : Certificate) (i : Nat) (e : StmtEntry) : Option Failure :=
  if render c.names e.stmt ≠ e.text then
    some ⟨1, some i, none, "the text is not the rendering of the term"⟩
  else if !e.stmt.typed c.schema then
    some ⟨2, some i, none, "the term is not well-typed against the schema"⟩
  else
    (explainSlots c i e.join.isSome 0 e.stmt.slots e.labels).orElse fun _ =>
      if !e.joinOK c.schema c.rules then
        some ⟨3, some i, e.join.map (·.q), "the statement is not the join form of the question"⟩
      else
        match e.policyOf.find? (fun q => !c.rowByRow.contains q) with
        | some q =>
          some ⟨3, some i, some q, "a policy statement of a question not decided row by row"⟩
        | none => none

def explainEntries (c : Certificate) : Nat → List StmtEntry → Option Failure
  | _, [] => none
  | i, e :: es => (explainEntry c i e).orElse fun _ => explainEntries c (i + 1) es

def explainDecisions (c : Certificate) : Nat → List JsDecision → Option Failure
  | _, [] => none
  | k, d :: ds =>
    let here : Option Failure :=
      if d.ok c then none
      else if renderJs c.names c.schema d.img d.term ≠ some d.text then
        some ⟨1, none, none, s!"javascript decision {k}: the text is not the rendering of the term"⟩
      else
        match d.label with
        | .question q =>
          match lower c.schema c.rules q with
          | .residual => some ⟨3, none, some q, s!"javascript decision {k}: the lowering is residual"⟩
          | .sql _ =>
            some ⟨3, none, some q,
              s!"javascript decision {k}: the term is not the javascript form of the lowering"⟩
        | .atom q _ =>
          if !c.rowByRow.contains q then
            some ⟨3, none, some q,
              s!"javascript decision {k}: the question is not listed as decided row by row"⟩
          else
            some ⟨2, none, some q,
              s!"javascript decision {k}: the atom term is not well-typed in the javascript fragment"⟩
        | _ => some ⟨3, none, none, s!"javascript decision {k}: the label must be a question or an atom"⟩
    here.orElse fun _ => explainDecisions c (k + 1) ds

def Reads.describe (names : Names) (rd : Reads) : String :=
  ", ".intercalate
    (rd.cols.map (fun p => "`" ++ nameStr names p.1 ++ "." ++ nameStr names p.2 ++ "`")
      ++ rd.tables.map (fun t => "`" ++ nameStr names t ++ "`"))

/-- The entries of `a` that are not in `b`. -/
def Reads.minus (a b : Reads) : Reads :=
  ⟨(a.cols.filter fun p => !b.cols.contains p).eraseDups,
   (a.tables.filter fun t => !b.tables.contains t).eraseDups⟩

def explainRoute (c : Certificate) (r : RouteLoad) : Option Failure :=
  let path := "route `" ++ (String.fromUTF8? (ByteArray.mk r.path.toArray)).getD "?" ++ "`"
  match r.stmts.find? (fun i => (c.stmt? i).isNone) with
  | some i => some ⟨5, some i, none, s!"{path}: the statement is not in the statement table"⟩
  | none =>
    match c.load? r.stmts with
    | none => some ⟨5, none, none, s!"{path}: invalid statement reference"⟩
    | some load =>
      if !c.schema.authLow then
        some ⟨5, none, none, s!"{path}: the `auth` entity or its id is `server` data"⟩
      else
        match (r.stmts.zip load).find? (fun p => !p.2.stmt.loads c.schema) with
        | some p =>
          some ⟨5, some p.1, none,
            s!"{path}: the statement is a write, or a policy boolean is asked of a source the statement does not have"⟩
        | none =>
          match (r.stmts.zip load).find? (fun p => !(p.2.policy || p.2.stmt.low c.schema)) with
          | some p =>
            let rd := ((p.2.stmt.plainReads false).server c.schema)
            some ⟨5, some p.1, none,
              s!"{path}: the statement reads `server` data outside policy booleans: "
                ++ (rd.minus .none).describe c.names⟩
          | none =>
            let revealed := revealedBy c.schema load
            let missing := revealed.minus r.reveals
            let extra := r.reveals.minus revealed
            if !missing.cols.isEmpty || !missing.tables.isEmpty then
              some ⟨5, none, none,
                s!"{path}: the stated reveal points omit " ++ missing.describe c.names⟩
            else if !extra.cols.isEmpty || !extra.tables.isEmpty then
              some ⟨5, none, none,
                s!"{path}: the stated reveal points name what the load does not reveal: "
                  ++ extra.describe c.names⟩
            else if !Bytes.eqb (renderRouteGuard c.names c.schema r) r.guardText then
              some ⟨5, none, none, s!"{path}: the auth gates do not print to the stated guard text"⟩
            else if !(Gate.constsOk c.schema.consts.length r.guard.unauth &&
                Gate.constsOk c.schema.consts.length r.guard.auth) then
              some ⟨5, none, none, s!"{path}: an auth gate names a constant the schema does not have"⟩
            else
              match r.stmts.find? (fun i =>
                  match c.stmt? i with
                  | some e => !e.existsChecked
                  | none => true) with
              | some i =>
                some ⟨5, some i, none,
                  s!"{path}: a relational `EXISTS` does not check its inner table's read policy"⟩
              | none => none

/-- The first failing item of the certificate check, or `none` when
`certify` accepts the certificate. -/
def explain (c : Certificate) : Option Failure :=
  let schemaWF : Option Failure :=
    if !c.schema.wfCheck then
      some ⟨2, none, none, "the schema is not well-formed"⟩
    else none
  let ddl : Option Failure :=
    if !Bytes.eqb (renderDDL c.names c.schema) c.ddl then
      some ⟨1, none, none, "the ddl text is not the rendering of the schema"⟩
    else none
  let rowByRow : Option Failure :=
    (c.rowByRow.find? fun q => !residual c.schema c.rules q).map fun q =>
      { item := 4, stmt := none, question := some q,
        message := "listed as decided row by row, but the lowering is a sql boolean" }
  schemaWF <|> ddl <|> explainEntries c 0 c.stmts.flatten <|> explainDecisions c 0 c.decisions
    <|> rowByRow <|> c.routes.findSome? (explainRoute c)

/-- `explain` as one line of text. -/
def explainLine (c : Certificate) : String :=
  match explain c with
  | some f => f.line c.names
  | none => "every item of the certificate check passes"

end Noon
