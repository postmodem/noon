import Noon.Policy

/-
Statement terms and their printed forms. `render` prints a statement as SQL
text and `renderDDL` prints a schema as the program's DDL, both as byte
lists. A statement's text is checked against `render` of its term by kernel
evaluation, so every printer here builds its output right to left onto an
accumulator and reads names from the name table.
-/
namespace Noon

/-! ## Scalars and SQL booleans -/

/-- A scalar term of a policy boolean. -/
inductive Term where
  /-- A column of the subject: the row the question is about. -/
  | subj (c : Col)
  /-- A column of the row of the `k`-th enclosing `EXISTS`, outermost first. -/
  | loc (k : Nat) (c : Col)
  /-- The viewer id: a bind that is `NULL` for a public request, or the id
  column of the viewer row. -/
  | viewer
  | viewerCol (c : Col)
  | lit (x : Lit)
  /-- A named constant, bound as a parameter. -/
  | const (i : Nat)
  deriving DecidableEq, Repr

/-- A SQL boolean of a policy position. -/
inductive SqlB where
  | tt
  | ff
  | cmp (a : Term) (op : CmpOp) (b : Term)
  | inList (a : Term) (xs : List Term)
  /-- A `Bool` term that is true: `a = 1`. -/
  | truthy (a : Term)
  /-- `a IS NULL`, or `a IS NOT NULL` when `neg`. -/
  | isNull (a : Term) (neg : Bool)
  /-- `EXISTS (SELECT 1 FROM t AS pN WHERE c LIMIT 1)`, binding the next
  local row; a condition of `tt` prints no `WHERE`. -/
  | exist (t : Table) (c : SqlB)
  /-- `? IS NOT NULL` on the viewer id. -/
  | viewerPresent
  | and (a b : SqlB)
  | or (a b : SqlB)
  | not (a : SqlB)
  deriving DecidableEq, Repr

/-- The number of `EXISTS` in a boolean: the aliases `p1`, `p2`, … it uses. -/
def SqlB.existsCount : SqlB → Nat
  | .exist _ c => 1 + c.existsCount
  | .and a b | .or a b => a.existsCount + b.existsCount
  | .not a => a.existsCount
  | _ => 0

/-- Whether a boolean needs no statement: it reads only the subject, the
viewer, and constants. -/
def SqlB.pure : SqlB → Bool
  | .exist _ _ => false
  | .and a b | .or a b => a.pure && b.pure
  | .not a => a.pure
  | _ => true

/-! ## Aliases and the pieces of a `SELECT` -/

/-- A table alias: `t`, `u`, `s`, `pN`, `eN`, `tag_<table>`, or `comp_<table>`. -/
inductive Alias where
  | t
  | u
  | s
  | p (n : Nat)
  /-- The row of a relational `EXISTS`, numbered in text order apart from
  the `pN` of policy `EXISTS`. -/
  | e (n : Nat)
  | tag (tbl : Table)
  | comp (tbl : Table)
  deriving DecidableEq, Repr

/-- A statement parameter or an inline literal. -/
inductive PVal where
  | bind (i : Nat)
  | lit (x : Lit)
  deriving DecidableEq, Repr

/-- A relational filter over the sources of a `SELECT`: source 0 is the
`FROM` table and source `k` is the `k`-th join. Inside a relational
`EXISTS`, the sources are those of the `SELECT` followed by the row of each
enclosing `EXISTS`, outermost first. -/
inductive SqlPredicate where
  /-- `1 = 1`. -/
  | tt
  /-- `0 = 1`. -/
  | ff
  | cmp (src : Nat) (c : Col) (op : CmpOp) (v : PVal)
  | inList (src : Nat) (c : Col) (vs : List PVal)
  | isNull (src : Nat) (c : Col) (neg : Bool)
  /-- `a.c IN (SELECT t.key FROM tbl AS t WHERE p)`: `p` is a filter over the
  rows of `tbl`, which are its source 0. -/
  | inSelect (src : Nat) (c : Col) (tbl : Table) (key : Col) (p : SqlPredicate)
  | and (a b : SqlPredicate)
  | or (a b : SqlPredicate)
  /-- `a.c1 op b.c2`: a column of source `src1` compared with a column of
  source `src2`. -/
  | cmpCol (src1 : Nat) (c1 : Col) (op : CmpOp) (src2 : Nat) (c2 : Col)
  /-- `EXISTS (SELECT 1 FROM tbl AS eN WHERE predicate AND pol LIMIT 1)`, or
  `NOT EXISTS` when `neg`: `predicate` reads the outer sources and the row `eN`,
  and `pol` is a policy boolean about `eN`; `pol = tt` prints no `AND`. -/
  | exists (tbl : Table) (predicate : SqlPredicate) (pol : SqlB) (neg : Bool)
  deriving DecidableEq, Repr

structure Source where
  tbl : Table
  alias : Option Alias
  deriving DecidableEq, Repr

/-- `JOIN tbl AS alias ON alias.col = <source onSrc>.onCol`, or `LEFT JOIN`. -/
structure Join where
  left : Bool
  tbl : Table
  alias : Alias
  col : Col
  onSrc : Nat
  onCol : Col
  deriving DecidableEq, Repr

/-- A result column. -/
inductive Proj where
  /-- `a.c`, or `c` when the source has no alias. -/
  | col (src : Nat) (c : Col)
  /-- `a.c AS name`. -/
  | colAs (src : Nat) (c : Col) (name : Name)
  /-- `(a.c IS NOT NULL AND b) AS name`: whether the row joined as source
  `src` exists and passes `b`, asked of source `subj`; `b = tt` prints no
  `AND`. -/
  | present (src : Nat) (c : Col) (subj : Nat) (b : SqlB) (name : Name)
  /-- `b AS name`: a policy boolean about the subject source. -/
  | named (b : SqlB) (name : Name)
  /-- `1`, or `1 AS name`. -/
  | one (name : Option Name)
  /-- `COUNT(*) AS name`. -/
  | count (name : Name)
  deriving DecidableEq, Repr

inductive WherePart where
  | predicate (p : SqlPredicate)
  /-- A policy boolean about the subject source. -/
  | policy (b : SqlB)
  deriving DecidableEq, Repr

/-- `a.c [COLLATE BINARY] ASC|DESC [NULLS FIRST|NULLS LAST]`. -/
structure OrderKey where
  src : Nat
  col : Col
  collate : Bool
  desc : Bool
  /-- `some true` is `NULLS FIRST`, `some false` is `NULLS LAST`. -/
  nulls : Option Bool
  deriving DecidableEq, Repr

inductive Lim where
  | lit (n : Int)
  | bind (i : Nat)
  deriving DecidableEq, Repr

structure Select where
  projs : List Proj
  source : Option Source
  joins : List Join
  /-- The source whose row is the subject of the policy booleans. -/
  subj : Nat
  /-- The sources that are local rows of the policy booleans, outermost
  first: the policy table of a join slice. -/
  locals : List Nat
  wheres : List WherePart
  order : List OrderKey
  limit : Option Lim
  offset : Option Lim
  /-- The result columns that reach a snapshot, a frame, or the viewer wire. -/
  wire : List Nat
  /-- `SELECT DISTINCT`: one row per distinct projected tuple. -/
  distinct : Bool := false
  deriving DecidableEq, Repr

/-! ## Statements -/

inductive TxCmd where
  | beginImmediate
  | beginDeferred
  | commit
  | rollback
  | savepoint (n : Name)
  | release (n : Name)
  | rollbackTo (n : Name)
  deriving DecidableEq, Repr

inductive InsertMode where
  | plain
  | orIgnore
  /-- `ON CONFLICT(key) DO UPDATE SET c = excluded.c, …`. -/
  | upsert (key : Col) (set : List Col)
  deriving DecidableEq, Repr

/-- The viewer statement: the session's user row with its policy columns,
`SELECT u.c…, s.created_at, s.expires_at, b AS name… FROM noon_sessions AS s
JOIN user AS u ON u.id = s.user_id WHERE s.token_hash = ?`. The subject and
the viewer of each boolean are the row `u`. -/
structure ViewerStmt where
  user : Table
  idCol : Col
  cols : List Col
  extra : List (SqlB × Name)
  wire : List Nat
  deriving DecidableEq, Repr

/-- The fixed statements of the runtime over its own tables. -/
inductive RuntimeStmt where
  | sessionGet
  | sessionDelete
  | sessionInsert
  | sessionDeleteUser
  | sessionRenew
  | clientGet
  | clientUpsert
  | metaProbe
  | metaEnv
  deriving DecidableEq, Repr

inductive Stmt where
  | tx (c : TxCmd)
  | select (s : Select)
  /-- `SELECT EXISTS (SELECT 1 FROM tbl AS t WHERE t.key = ? AND b) AS name`:
  whether the row with a given id exists and passes `b`; `b = tt` prints no
  `AND`. -/
  | guard (tbl : Table) (key : Col) (b : SqlB) (name : Name)
  /-- `SELECT b AS name, …` with no `FROM`: booleans about an image of a row
  of `tbl` whose columns are binds. -/
  | image (tbl : Table) (cols : List (SqlB × Name))
  | viewer (v : ViewerStmt)
  /-- `INSERT INTO tbl(cols) VALUES (?, …)`. -/
  | insert (mode : InsertMode) (tbl : Table) (cols : List Col)
  /-- `UPDATE tbl SET c = ?, … WHERE key = ?`. -/
  | update (tbl : Table) (set : List Col) (key : Col)
  /-- `DELETE FROM tbl WHERE key = ?`. -/
  | delete (tbl : Table) (key : Col)
  | runtime (r : RuntimeStmt)
  deriving DecidableEq, Repr

/-! ## Printing -/

/-- `s` with `'` doubled, a closing `'`, then `acc`. -/
def quoteInto : Bytes → Bytes → Bytes
  | [], acc => 39 :: acc
  | b :: bs, acc => if b = 39 then 39 :: 39 :: quoteInto bs acc else b :: quoteInto bs acc

def Lit.into : Lit → Bytes → Bytes
  | .str s, acc => 39 :: quoteInto s acc
  | .int n, acc => Bytes.intInto n acc
  | .bool b, acc => (if b then 49 else 48) :: acc

def Alias.into (names : Names) : Alias → Bytes → Bytes
  | .t, acc => 116 :: acc
  | .u, acc => 117 :: acc
  | .s, acc => 115 :: acc
  | .p n, acc => 112 :: Bytes.natInto n acc
  | .e n, acc => 101 :: Bytes.natInto n acc
  | .tag tbl, acc => b!"tag_" ++ (names.text tbl ++ acc)
  | .comp tbl, acc => b!"comp_" ++ (names.text tbl ++ acc)

/-- Double-quotes a SQLite identifier, doubling any embedded `"`. -/
def qIdentBody : Bytes → Bytes → Bytes
  | [], acc => 34 :: acc
  | 34 :: rest, acc => 34 :: 34 :: qIdentBody rest acc
  | x :: rest, acc => x :: qIdentBody rest acc

def qIdentInto (b : Bytes) (acc : Bytes) : Bytes :=
  34 :: qIdentBody b acc

/-- `alias."col"`. -/
def colInto (names : Names) (a : Alias) (c : Col) (acc : Bytes) : Bytes :=
  a.into names (46 :: qIdentInto (names.text c) acc)

def CmpOp.sql : CmpOp → Bytes
  | .eq => b!" = "
  | .ne => b!" != "
  | .is => b!" IS "
  | .isNot => b!" IS NOT "
  | .lt => b!" < "
  | .le => b!" <= "
  | .gt => b!" > "
  | .ge => b!" >= "

/-- How a policy boolean is printed in its statement: the alias of the
subject (`none` when its columns are binds of a row image), the alias and id
column of the viewer row (`none` when the viewer id and columns are binds),
and the aliases of the enclosing local rows. -/
structure RCtx where
  names : Names
  subj : Option Alias
  viewer : Option (Alias × Col)
  locals : List Alias

def Term.into (cx : RCtx) : Term → Bytes → Bytes
  | .subj c, acc =>
    match cx.subj with
    | some a => colInto cx.names a c acc
    | none => 63 :: acc
  | .loc k c, acc =>
    match cx.locals[k]? with
    | some a => colInto cx.names a c acc
    | none => 63 :: acc
  | .viewer, acc =>
    match cx.viewer with
    | some (a, idCol) => colInto cx.names a idCol acc
    | none => 63 :: acc
  | .viewerCol c, acc =>
    match cx.viewer with
    | some (a, _) => colInto cx.names a c acc
    | none => 63 :: acc
  | .lit x, acc => x.into acc
  | .const _, acc => 63 :: acc

/-- `f` in parentheses when `p`. -/
def parenInto (p : Bool) (f : Bytes → Bytes) (acc : Bytes) : Bytes :=
  if p then 40 :: f (41 :: acc) else f acc

/-- A policy boolean as SQL. `prec` is 0 at top level, 1 for an operand of
`AND`, and 2 for the operand of `NOT`; `next` numbers the next `EXISTS`
alias, in text order. -/
def SqlB.into (cx : RCtx) : SqlB → Nat → Nat → Bytes → Bytes
  | .tt, _, _, acc => 49 :: acc
  | .ff, _, _, acc => 48 :: acc
  | .cmp a op b, prec, _, acc =>
    parenInto (decide (2 ≤ prec)) (fun acc => a.into cx (op.sql ++ b.into cx acc)) acc
  | .inList a xs, prec, _, acc =>
    parenInto (decide (2 ≤ prec))
      (fun acc => a.into cx (b!" IN (" ++ Bytes.joinInto b!", " (Term.into cx) xs (41 :: acc))) acc
  | .truthy a, prec, _, acc =>
    parenInto (decide (2 ≤ prec)) (fun acc => a.into cx (b!" = 1" ++ acc)) acc
  | .isNull a neg, prec, _, acc =>
    parenInto (decide (2 ≤ prec))
      (fun acc => a.into cx ((if neg then b!" IS NOT NULL" else b!" IS NULL") ++ acc)) acc
  | .exist t c, _, next, acc =>
    b!"EXISTS (SELECT 1 FROM " ++ qIdentInto (cx.names.text t) (b!" AS " ++
      (Alias.p next).into cx.names
        (match c with
         | .tt => b!" LIMIT 1)" ++ acc
         | c => b!" WHERE " ++
            c.into { cx with locals := cx.locals ++ [.p next] } 1 (next + 1)
              (b!" LIMIT 1)" ++ acc)))
  | .viewerPresent, prec, _, acc =>
    match cx.viewer with
    | some _ => 49 :: acc
    | none => parenInto (decide (2 ≤ prec)) (fun acc => b!"? IS NOT NULL" ++ acc) acc
  | .and a b, prec, next, acc =>
    parenInto (decide (2 ≤ prec))
      (fun acc => a.into cx 1 next (b!" AND " ++ b.into cx 1 (next + a.existsCount) acc)) acc
  | .or a b, prec, next, acc =>
    parenInto (decide (1 ≤ prec))
      (fun acc => a.into cx 0 next (b!" OR " ++ b.into cx 0 (next + a.existsCount) acc)) acc
  | .not a, _, next, acc => b!"NOT " ++ a.into cx 2 next acc

/-- A policy boolean as a result column: in parentheses unless it is a
constant or one `EXISTS`. -/
def SqlB.columnInto (cx : RCtx) (b : SqlB) (next : Nat) (acc : Bytes) : Bytes :=
  match b with
  | .tt | .ff | .exist _ _ => b.into cx 0 next acc
  | b => 40 :: b.into cx 0 next (41 :: acc)

def PVal.into : PVal → Bytes → Bytes
  | .bind _, acc => 63 :: acc
  | .lit x, acc => x.into acc

/-- `alias."col"` of a source, or `"col"` when the source has no alias. -/
def refInto (names : Names) (aliases : List (Option Alias)) (src : Nat) (c : Col)
    (acc : Bytes) : Bytes :=
  match aliases.getD src none with
  | some a => colInto names a c acc
  | none => qIdentInto (names.text c) acc

/-- The number of relational `EXISTS` in a filter: the aliases `e1`, `e2`,
… it uses. A subquery of `IN (SELECT …)` numbers its own. -/
def SqlPredicate.eCount : SqlPredicate → Nat
  | .exists _ p _ _ => 1 + p.eCount
  | .and a b | .or a b => a.eCount + b.eCount
  | _ => 0

/-- The number of policy `EXISTS` in the policy booleans of a filter's
relational `EXISTS`: the aliases `p1`, `p2`, … they use. -/
def SqlPredicate.existsCount : SqlPredicate → Nat
  | .exists _ p pol _ => p.existsCount + pol.existsCount
  | .and a b | .or a b => a.existsCount + b.existsCount
  | _ => 0

/-- A relational filter as SQL. An `OR` is in parentheses unless it is an
operand of another `OR`. `nextE` numbers the next relational `EXISTS` alias
and `nextP` the next policy `EXISTS` alias, both in text order. -/
def SqlPredicate.into (names : Names) (aliases : List (Option Alias)) :
    SqlPredicate → Bool → Nat → Nat → Bytes → Bytes
  | .tt, _, _, _, acc => b!"1 = 1" ++ acc
  | .ff, _, _, _, acc => b!"0 = 1" ++ acc
  | .cmp src c op v, _, _, _, acc => refInto names aliases src c (op.sql ++ v.into acc)
  | .inList src c vs, _, _, _, acc =>
    match vs with
    | [] => b!"0 = 1" ++ acc
    | vs => refInto names aliases src c
        (b!" IN (" ++ Bytes.joinInto b!", " PVal.into vs (41 :: acc))
  | .isNull src c neg, _, _, _, acc =>
    refInto names aliases src c ((if neg then b!" IS NOT NULL" else b!" IS NULL") ++ acc)
  | .inSelect src c tbl key p, _, _, _, acc =>
    refInto names aliases src c
      (b!" IN (SELECT " ++ colInto names .t key
        (b!" FROM " ++ qIdentInto (names.text tbl)
          (b!" AS t WHERE " ++ p.into names [some .t] false 1 1 (41 :: acc))))
  | .and a b, _, nE, nP, acc =>
    a.into names aliases false nE nP
      (b!" AND " ++ b.into names aliases false (nE + a.eCount) (nP + a.existsCount) acc)
  | .or a b, inOr, nE, nP, acc =>
    parenInto (!inOr)
      (fun acc => a.into names aliases true nE nP
        (b!" OR " ++ b.into names aliases true (nE + a.eCount) (nP + a.existsCount) acc)) acc
  | .cmpCol s1 c1 op s2 c2, _, _, _, acc =>
    refInto names aliases s1 c1 (op.sql ++ refInto names aliases s2 c2 acc)
  | .exists tbl p pol neg, _, nE, nP, acc =>
    (if neg then b!"NOT EXISTS (SELECT 1 FROM " else b!"EXISTS (SELECT 1 FROM ") ++
      qIdentInto (names.text tbl) (b!" AS " ++ (Alias.e nE).into names (b!" WHERE " ++
        p.into names (aliases ++ [some (.e nE)]) false (nE + 1) nP
          (match pol with
           | .tt => b!" LIMIT 1)" ++ acc
           | pol => b!" AND " ++
              pol.into { names, subj := some (.e nE), viewer := none, locals := [] } 1
                (nP + p.existsCount) (b!" LIMIT 1)" ++ acc))))

def Select.aliases (sel : Select) : List (Option Alias) :=
  (match sel.source with
   | some s => [s.alias]
   | none => []) ++ sel.joins.map (fun j => some j.alias)

/-- The number of the first free `pN` alias: one more than the largest among
the sources. -/
def firstFree : List (Option Alias) → Nat
  | [] => 1
  | some (.p n) :: as => max (n + 1) (firstFree as)
  | _ :: as => firstFree as

def Select.rctx (names : Names) (sel : Select) (subj : Nat) : RCtx :=
  let aliases := sel.aliases
  { names
    subj := aliases.getD subj none
    viewer := none
    locals := sel.locals.filterMap (fun k => aliases.getD k none) }

def Proj.existsCount : Proj → Nat
  | .present _ _ _ b _ => b.existsCount
  | .named b _ => b.existsCount
  | _ => 0

def Proj.into (names : Names) (sel : Select) : Proj → Nat → Bytes → Bytes
  | .col src c, _, acc => refInto names sel.aliases src c acc
  | .colAs src c name, _, acc =>
    refInto names sel.aliases src c (b!" AS " ++ (names.text name ++ acc))
  | .present src c subj b name, next, acc =>
    40 :: refInto names sel.aliases src c (b!" IS NOT NULL" ++
      (match b with
       | .tt => b!") AS " ++ (names.text name ++ acc)
       | b => b!" AND " ++ b.into (sel.rctx names subj) 1 next
          (b!") AS " ++ (names.text name ++ acc))))
  | .named b name, next, acc =>
    b.columnInto (sel.rctx names sel.subj) next (b!" AS " ++ (names.text name ++ acc))
  | .one none, _, acc => 49 :: acc
  | .one (some name), _, acc => b!"1 AS " ++ (names.text name ++ acc)
  | .count name, _, acc => b!"COUNT(*) AS " ++ (names.text name ++ acc)

def projsInto (names : Names) (sel : Select) : List Proj → Nat → Bytes → Bytes
  | [], _, acc => acc
  | [p], next, acc => p.into names sel next acc
  | p :: ps, next, acc =>
    p.into names sel next (b!", " ++ projsInto names sel ps (next + p.existsCount) acc)

/-- The policy `EXISTS` of a `WHERE` part: those of a policy part, and those
of the inner policies of a filter's relational `EXISTS`. -/
def WherePart.existsCount : WherePart → Nat
  | .predicate p => p.existsCount
  | .policy b => b.existsCount

/-- The relational `EXISTS` of a `WHERE` part. -/
def WherePart.eCount : WherePart → Nat
  | .predicate p => p.eCount
  | .policy _ => 0

def WherePart.into (names : Names) (sel : Select) : WherePart → Nat → Nat → Bytes → Bytes
  | .predicate p, next, nextE, acc => p.into names sel.aliases false nextE next acc
  | .policy b, next, _, acc => b.into (sel.rctx names sel.subj) 1 next acc

def wheresInto (names : Names) (sel : Select) : List WherePart → Nat → Nat → Bytes → Bytes
  | [], _, _, acc => acc
  | [w], next, nextE, acc => w.into names sel next nextE acc
  | w :: ws, next, nextE, acc =>
    w.into names sel next nextE
      (b!" AND " ++ wheresInto names sel ws (next + w.existsCount) (nextE + w.eCount) acc)

def Join.into (names : Names) (aliases : List (Option Alias)) (j : Join) (acc : Bytes) : Bytes :=
  (if j.left then b!" LEFT JOIN " else b!" JOIN ") ++ qIdentInto (names.text j.tbl) (b!" AS " ++
    j.alias.into names (b!" ON " ++ colInto names j.alias j.col
      (b!" = " ++ refInto names aliases j.onSrc j.onCol acc)))

def joinsInto (names : Names) (aliases : List (Option Alias)) : List Join → Bytes → Bytes
  | [], acc => acc
  | j :: js, acc => j.into names aliases (joinsInto names aliases js acc)

def OrderKey.into (names : Names) (aliases : List (Option Alias)) (k : OrderKey)
    (acc : Bytes) : Bytes :=
  refInto names aliases k.src k.col
    ((if k.collate then b!" COLLATE BINARY" else []) ++
      ((if k.desc then b!" DESC" else b!" ASC") ++
        ((match k.nulls with
          | none => []
          | some true => b!" NULLS FIRST"
          | some false => b!" NULLS LAST") ++ acc)))

def Lim.into : Lim → Bytes → Bytes
  | .lit n, acc => Bytes.intInto n acc
  | .bind _, acc => 63 :: acc

def Select.into (names : Names) (sel : Select) (acc : Bytes) : Bytes :=
  let aliases := sel.aliases
  let next := firstFree aliases
  let tail :=
    (match sel.order with
     | [] => id
     | ks => fun acc => b!" ORDER BY " ++ Bytes.joinInto b!", " (OrderKey.into names aliases) ks acc)
      ((match sel.limit with
        | none => id
        | some l => fun acc => b!" LIMIT " ++ l.into acc)
        ((match sel.offset with
          | none => id
          | some o => fun acc => b!" OFFSET " ++ o.into acc) acc))
  b!"SELECT " ++ (if sel.distinct then b!"DISTINCT " else []) ++ projsInto names sel sel.projs next
    ((match sel.source with
      | none => id
      | some s => fun acc =>
        b!" FROM " ++ qIdentInto (names.text s.tbl)
          ((match s.alias with
            | none => id
            | some a => fun acc => b!" AS " ++ a.into names acc)
            (joinsInto names aliases sel.joins acc)))
      ((match sel.wheres with
        | [] => id
        | ws => fun acc =>
          b!" WHERE " ++
            wheresInto names sel ws (next + (sel.projs.map Proj.existsCount).sum) 1 acc)
        tail))

def TxCmd.into (names : Names) : TxCmd → Bytes → Bytes
  | .beginImmediate, acc => b!"BEGIN IMMEDIATE" ++ acc
  | .beginDeferred, acc => b!"BEGIN DEFERRED" ++ acc
  | .commit, acc => b!"COMMIT" ++ acc
  | .rollback, acc => b!"ROLLBACK" ++ acc
  | .savepoint n, acc => b!"SAVEPOINT " ++ (names.text n ++ acc)
  | .release n, acc => b!"RELEASE " ++ (names.text n ++ acc)
  | .rollbackTo n, acc => b!"ROLLBACK TO " ++ (names.text n ++ acc)

def namesInto (names : Names) (cs : List Col) (acc : Bytes) : Bytes :=
  Bytes.joinInto b!", " (fun c acc => qIdentInto (names.text c) acc) cs acc

/-- `b AS name, …`, each boolean printed as a result column. -/
def namedInto (cx : RCtx) : List (SqlB × Name) → Nat → Bytes → Bytes
  | [], _, acc => acc
  | [(b, name)], next, acc => b.columnInto cx next (b!" AS " ++ (cx.names.text name ++ acc))
  | (b, name) :: rest, next, acc =>
    b.columnInto cx next (b!" AS " ++ (cx.names.text name ++
      (b!", " ++ namedInto cx rest (next + b.existsCount) acc)))

def ViewerStmt.rctx (names : Names) (v : ViewerStmt) : RCtx :=
  { names, subj := some .u, viewer := some (.u, v.idCol), locals := [] }

def ViewerStmt.into (names : Names) (v : ViewerStmt) (acc : Bytes) : Bytes :=
  b!"SELECT " ++ Bytes.joinInto b!", " (fun c acc => colInto names .u c acc) v.cols
    (b!", s.created_at, s.expires_at" ++
      ((match v.extra with
        | [] => id
        | extra => fun acc => b!", " ++ namedInto (v.rctx names) extra 1 acc)
        (b!" FROM noon_sessions AS s JOIN " ++ qIdentInto (names.text v.user)
          (b!" AS u ON " ++ colInto names .u v.idCol
            (b!" = s.user_id WHERE s.token_hash = ?" ++ acc)))))

def RuntimeStmt.text : RuntimeStmt → Bytes
  | .sessionGet =>
    b!"SELECT token_hash, created_at, expires_at FROM noon_sessions WHERE token_hash = ?"
  | .sessionDelete => b!"DELETE FROM noon_sessions WHERE token_hash = ?"
  | .sessionInsert =>
    b!"INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)"
  | .sessionDeleteUser => b!"DELETE FROM noon_sessions WHERE user_id = ?"
  | .sessionRenew => b!"UPDATE noon_sessions SET expires_at = ? WHERE token_hash = ?"
  | .clientGet =>
    b!"SELECT last_mutation_id, last_response_json FROM noon_clients WHERE client_id = ?"
  | .clientUpsert =>
    b!"INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES (?, ?, ?) ON CONFLICT(client_id) DO UPDATE SET last_mutation_id = excluded.last_mutation_id, last_response_json = excluded.last_response_json"
  | .metaProbe => b!"SELECT 1 AS ok FROM sqlite_schema WHERE type = 'table' AND name = 'noon_meta'"
  | .metaEnv => b!"SELECT value FROM noon_meta WHERE key = 'env'"

/-- `?, ?, …`, one per column. -/
def marksInto : List Col → Bytes → Bytes
  | [], acc => acc
  | [_], acc => 63 :: acc
  | _ :: cs, acc => 63 :: (b!", " ++ marksInto cs acc)

def Stmt.into (names : Names) : Stmt → Bytes → Bytes
  | .tx c, acc => c.into names acc
  | .select s, acc => s.into names acc
  | .guard tbl key b name, acc =>
    let cx : RCtx := { names, subj := some .t, viewer := none, locals := [] }
    b!"SELECT EXISTS (SELECT 1 FROM " ++ qIdentInto (names.text tbl) (b!" AS t WHERE " ++
      colInto names .t key (b!" = ?" ++
        (match b with
         | .tt => b!") AS " ++ (names.text name ++ acc)
         | b => b!" AND " ++ b.into cx 1 1 (b!") AS " ++ (names.text name ++ acc)))))
  | .image _ cols, acc =>
    b!"SELECT " ++ namedInto { names, subj := none, viewer := none, locals := [] } cols 1 acc
  | .viewer v, acc => v.into names acc
  | .insert mode tbl cols, acc =>
    (match mode with
     | .orIgnore => b!"INSERT OR IGNORE INTO "
     | _ => b!"INSERT INTO ") ++ qIdentInto (names.text tbl) (40 :: namesInto names cols
      (b!") VALUES (" ++ marksInto cols (41 ::
        (match mode with
         | .upsert key set =>
           b!" ON CONFLICT(" ++ qIdentInto (names.text key) (b!") DO UPDATE SET " ++
             Bytes.joinInto b!", "
               (fun c acc => qIdentInto (names.text c) (b!" = excluded." ++ qIdentInto (names.text c) acc))
               set acc)
         | _ => acc))))
  | .update tbl set key, acc =>
    b!"UPDATE " ++ qIdentInto (names.text tbl) (b!" SET " ++
      Bytes.joinInto b!", " (fun c acc => qIdentInto (names.text c) (b!" = ?" ++ acc)) set
        (b!" WHERE " ++ qIdentInto (names.text key) (b!" = ?" ++ acc)))
  | .delete tbl key, acc =>
    b!"DELETE FROM " ++ qIdentInto (names.text tbl) (b!" WHERE " ++ qIdentInto (names.text key) (b!" = ?" ++ acc))
  | .runtime r, acc => r.text ++ acc

/-- The SQL text of a statement. -/
def render (names : Names) (s : Stmt) : Bytes := s.into names []

/-! ## Binds -/

/-- What one `?` of a statement is bound to. -/
inductive Bind where
  | viewerId
  | viewerCol (c : Col)
  | const (i : Nat)
  /-- A column of the row image. -/
  | img (c : Col)
  /-- A statement parameter. -/
  | param (i : Nat)
  deriving DecidableEq, Repr

/-- The binds of a term, given whether the subject is an image and whether
the viewer is bound. -/
def Term.binds (img viewerBound : Bool) : Term → List Bind
  | .subj c => if img then [.img c] else []
  | .loc _ _ => []
  | .viewer => if viewerBound then [.viewerId] else []
  | .viewerCol c => if viewerBound then [.viewerCol c] else []
  | .lit _ => []
  | .const i => [.const i]

/-- The binds of a policy boolean in text order. -/
def SqlB.binds (img viewerBound : Bool) : SqlB → List Bind
  | .tt | .ff => []
  | .cmp a _ b => a.binds img viewerBound ++ b.binds img viewerBound
  | .inList a xs => a.binds img viewerBound ++ xs.flatMap (·.binds img viewerBound)
  | .truthy a | .isNull a _ => a.binds img viewerBound
  | .exist _ c => c.binds img viewerBound
  | .viewerPresent => if viewerBound then [.viewerId] else []
  | .and a b | .or a b => a.binds img viewerBound ++ b.binds img viewerBound
  | .not a => a.binds img viewerBound

def PVal.binds : PVal → List Bind
  | .bind i => [.param i]
  | .lit _ => []

def SqlPredicate.binds : SqlPredicate → List Bind
  | .tt | .ff | .isNull _ _ _ | .cmpCol _ _ _ _ _ => []
  | .cmp _ _ _ v => v.binds
  | .inList _ _ vs => vs.flatMap PVal.binds
  | .inSelect _ _ _ _ p => p.binds
  | .and a b | .or a b => a.binds ++ b.binds
  | .exists _ p pol _ => p.binds ++ pol.binds false true

def Lim.binds : Lim → List Bind
  | .lit _ => []
  | .bind i => [.param i]

def Proj.binds : Proj → List Bind
  | .present _ _ _ b _ | .named b _ => b.binds false true
  | _ => []

def WherePart.binds : WherePart → List Bind
  | .predicate p => p.binds
  | .policy b => b.binds false true

/-- The binds of a statement in text order: what the server passes for each
`?`. The parameters of an insert, update, or delete are its columns in order,
then its key. -/
def Stmt.binds : Stmt → List Bind
  | .tx _ => []
  | .select s =>
    s.projs.flatMap Proj.binds ++ s.wheres.flatMap WherePart.binds
      ++ (match s.limit with
          | some l => l.binds
          | none => [])
      ++ (match s.offset with
          | some o => o.binds
          | none => [])
  | .guard _ _ b _ => .param 0 :: b.binds false true
  | .image _ cols => cols.flatMap (fun p => p.1.binds true true)
  | .viewer v => v.extra.flatMap (fun p => p.1.binds false false) ++ [.param 0]
  | .insert _ _ cols => (List.range cols.length).map .param
  | .update _ set _ => (List.range (set.length + 1)).map .param
  | .delete _ _ => [.param 0]
  | .runtime r =>
    match r with
    | .sessionGet | .sessionDelete | .sessionDeleteUser | .clientGet => [.param 0]
    | .sessionRenew => [.param 0, .param 1]
    | .clientUpsert => [.param 0, .param 1, .param 2]
    | .sessionInsert => [.param 0, .param 1, .param 2, .param 3]
    | .metaProbe | .metaEnv => []

/-! ## DDL -/

def Column.ddlInto (names : Names) (S : Schema) (col : Column) (acc : Bytes) : Bytes :=
  let name := qIdentInto (names.text col.name) []
  let nn : Bytes := if col.notNull then b!" NOT NULL" else []
  b!"  " ++ (name ++
    (match col.kind with
     | .int =>
       b!" INTEGER" ++ (nn ++ (b!" CHECK(" ++ (name ++ (b!" >= -9007199254740991 AND " ++
        (name ++ (b!" <= 9007199254740991)" ++ acc))))))
     | .real => b!" REAL" ++ (nn ++ acc)
     | .bool => b!" INTEGER" ++ (nn ++ (b!" CHECK(" ++ (name ++ (b!" IN (0, 1))" ++ acc))))
     | .text | .id => b!" TEXT" ++ (nn ++ acc)
     | .ref t =>
       b!" TEXT" ++ (nn ++ (b!" REFERENCES " ++ qIdentInto (names.text t) (40 :: qIdentInto (names.text S.idCol)
        (b!") ON DELETE CASCADE" ++ acc))))
     | .enum variants =>
       b!" TEXT" ++ (nn ++ (b!" CHECK(" ++ (name ++ (b!" IN (" ++
        Bytes.joinInto b!", " (fun v acc => 39 :: (v ++ (39 :: acc))) variants
          (b!"))" ++ acc)))))))

def Index.ddlInto (names : Names) (tbl : Bytes) (idx : Index) (acc : Bytes) : Bytes :=
  (if idx.unique then b!"CREATE UNIQUE INDEX IF NOT EXISTS "
   else b!"CREATE INDEX IF NOT EXISTS ") ++
    qIdentInto (b!"idx_" ++ (tbl ++ (95 :: names.text idx.name)))
      (b!" ON " ++ qIdentInto tbl (40 :: namesInto names idx.cols (b!");\n" ++ acc)))

def indexesInto (names : Names) (tbl : Bytes) : List Index → Bytes → Bytes
  | [], acc => acc
  | idx :: rest, acc => idx.ddlInto names tbl (indexesInto names tbl rest acc)

def columnsInto (names : Names) (S : Schema) : List Column → Bytes → Bytes
  | [], acc => acc
  | col :: rest, acc => b!",\n" ++ col.ddlInto names S (columnsInto names S rest acc)

/-- The `REFERENCES "target"("id") ON DELETE CASCADE` of a `_scope` or
`entity_id` column. -/
def cascadeInto (names : Names) (S : Schema) (target : Table) (acc : Bytes) : Bytes :=
  b!" REFERENCES " ++ qIdentInto (names.text target) (40 :: qIdentInto (names.text S.idCol)
    (b!") ON DELETE CASCADE" ++ acc))

def TableDef.ddlInto (names : Names) (S : Schema) (td : TableDef) (acc : Bytes) : Bytes :=
  let tbl := names.text td.name
  let close (acc : Bytes) : Bytes :=
    columnsInto names S td.cols (b!"\n) STRICT;\n" ++ acc)
  b!"CREATE TABLE IF NOT EXISTS " ++ qIdentInto tbl (b!" (\n  " ++
    (match td.kind with
     | .scope | .entity none =>
       qIdentInto (names.text S.idCol) (b!" TEXT PRIMARY KEY" ++
        close (indexesInto names tbl td.indexes (10 :: acc)))
     | .entity (some s) =>
       qIdentInto (names.text S.idCol) (b!" TEXT PRIMARY KEY,\n  " ++
        qIdentInto (names.text S.scopeCol)
          (b!" TEXT NOT NULL" ++ cascadeInto names S s
            (close (b!"CREATE INDEX IF NOT EXISTS " ++
              qIdentInto (b!"idx_" ++ (tbl ++ (95 :: names.text S.scopeCol)))
                (b!" ON " ++ qIdentInto tbl (40 :: qIdentInto (names.text S.scopeCol) (b!");\n" ++
                  indexesInto names tbl td.indexes (10 :: acc))))))))
     | .component target | .tag target =>
       qIdentInto (names.text S.entityIdCol) (b!" TEXT PRIMARY KEY" ++ cascadeInto names S target
        (close (indexesInto names tbl td.indexes (10 :: acc))))))

def tablesInto (names : Names) (S : Schema) : List TableDef → Bytes → Bytes
  | [], acc => acc
  | td :: rest, acc => td.ddlInto names S (tablesInto names S rest acc)

/-- The program's DDL: its tables in order, then the runtime's tables. -/
def renderDDL (names : Names) (S : Schema) : Bytes :=
  tablesInto names S S.tables
    (b!"CREATE TABLE IF NOT EXISTS noon_clients (\n  client_id TEXT PRIMARY KEY,\n  last_mutation_id INTEGER NOT NULL,\n  last_response_json TEXT NOT NULL\n) STRICT;\n" ++
      (match S.authUser with
       | none => []
       | some u =>
         b!"\nCREATE TABLE IF NOT EXISTS noon_sessions (\n  token_hash TEXT PRIMARY KEY,\n  user_id TEXT NOT NULL REFERENCES " ++
          qIdentInto (names.text u) (40 :: qIdentInto (names.text S.idCol)
            b!") ON DELETE CASCADE,\n  created_at INTEGER NOT NULL CHECK (created_at BETWEEN -9007199254740991 AND 9007199254740991),\n  expires_at INTEGER NOT NULL CHECK (expires_at BETWEEN -9007199254740991 AND 9007199254740991)\n) STRICT;\nCREATE INDEX IF NOT EXISTS idx_noon_sessions_user_id ON noon_sessions (user_id);\nCREATE INDEX IF NOT EXISTS idx_noon_sessions_expires_at ON noon_sessions (expires_at);\n")))

/-! ## Typing

A statement is well-typed when every table and column it names exists and
every comparison is between values of one storage-class family, so SQLite's
affinity conversions never apply. -/

/-- A storage-class family: numbers (`INTEGER` and `REAL`) or `TEXT`. -/
inductive Fam where
  | num
  | text
  deriving DecidableEq, Repr

def ColKind.fam : ColKind → Fam
  | .int | .real | .bool => .num
  | _ => .text

def Lit.fam : Lit → Fam
  | .str _ => .text
  | _ => .num

/-- The tables a policy boolean reads rows of: its subject and local rows. -/
structure TCtx where
  subj : Table
  locals : List Table

def Term.fam (S : Schema) (cx : TCtx) : Term → Option Fam
  | .subj c => (S.colInfo cx.subj c).map (·.2.fam)
  | .loc k c =>
    match cx.locals[k]? with
    | some t => (S.colInfo t c).map (·.2.fam)
    | none => none
  | .viewer => some .text
  | .viewerCol c =>
    match S.authUser with
    | some u => (S.colInfo u c).map (·.2.fam)
    | none => none
  | .lit x => some x.fam
  | .const i => (S.consts[i]?).map (·.kind.fam)

def SqlB.typed (S : Schema) : SqlB → TCtx → Bool
  | .tt, _ | .ff, _ | .viewerPresent, _ => true
  | .cmp a _ b, cx =>
    match a.fam S cx, b.fam S cx with
    | some x, some y => decide (x = y)
    | _, _ => false
  | .inList a xs, cx =>
    match a.fam S cx with
    | some x => xs.all fun y => decide (y.fam S cx = some x)
    | none => false
  | .truthy a, cx => decide (a.fam S cx = some .num)
  | .isNull a _, cx => (a.fam S cx).isSome
  | .exist t c, cx => (S.table? t).isSome && c.typed S { cx with locals := cx.locals ++ [t] }
  | .and a b, cx | .or a b, cx => a.typed S cx && b.typed S cx
  | .not a, cx => a.typed S cx

/-- The table of each source of a `SELECT`. -/
def Select.tables (sel : Select) : List Table :=
  (match sel.source with
   | some s => [s.tbl]
   | none => []) ++ sel.joins.map (·.tbl)

def hasCol (S : Schema) (tables : List Table) (src : Nat) (c : Col) : Bool :=
  match tables[src]? with
  | some t => (S.colInfo t c).isSome
  | none => false

def SqlPredicate.typed (S : Schema) (tables : List Table) : SqlPredicate → Bool
  | .tt | .ff => true
  | .cmp src c _ v =>
    match tables[src]? with
    | some t =>
      match S.colInfo t c, v with
      | some p, .lit x => decide (p.2.fam = x.fam)
      | some _, .bind _ => true
      | none, _ => false
    | none => false
  | .inList src c vs =>
    match tables[src]? with
    | some t =>
      match S.colInfo t c with
      | some p => vs.all fun v =>
          match v with
          | .lit x => decide (p.2.fam = x.fam)
          | .bind _ => true
      | none => false
    | none => false
  | .isNull src c _ => hasCol S tables src c
  | .inSelect src c tbl key p =>
    (match tables[src]? with
     | some t =>
       match S.colInfo t c, S.colInfo tbl key with
       | some x, some y => decide (x.2.fam = y.2.fam)
       | _, _ => false
     | none => false) && p.typed S [tbl]
  | .and a b | .or a b => a.typed S tables && b.typed S tables
  | .cmpCol s1 c1 _ s2 c2 =>
    match tables[s1]?, tables[s2]? with
    | some t1, some t2 =>
      match S.colInfo t1 c1, S.colInfo t2 c2 with
      | some x, some y => decide (x.2.fam = y.2.fam)
      | _, _ => false
    | _, _ => false
  | .exists tbl p pol _ =>
    (S.table? tbl).isSome && p.typed S (tables ++ [tbl]) && pol.typed S { subj := tbl, locals := [] }

/-- The typing context of the policy booleans of a `SELECT` asked of source
`subj`. -/
def Select.tctx (sel : Select) (subj : Nat) : Option TCtx :=
  let tables := sel.tables
  match tables[subj]? with
  | some t => some { subj := t, locals := sel.locals.filterMap (tables[·]?) }
  | none => none

/-- Whether joins reference only previously introduced sources and valid columns. -/
def joinsTyped (S : Schema) (pre : List Table) : List Join → Bool
  | [] => true
  | j :: js =>
    (S.colInfo j.tbl j.col).isSome
      && decide (j.onSrc < pre.length)
      && hasCol S pre j.onSrc j.onCol
      && joinsTyped S (pre ++ [j.tbl]) js

/-- Whether source `src` has an explicit table alias (required by `Select.rctx`
whenever a policy boolean references it). -/
def hasAlias (aliases : List (Option Alias)) (src : Nat) : Bool :=
  (aliases.getD src none).isSome

/-- The source column a result column projects directly, if it does. -/
def Proj.colOf : Proj → Option (Nat × Col)
  | .col src c | .colAs src c _ => some (src, c)
  | _ => none

/-- Whether a `SELECT` is well-typed. `SELECT DISTINCT` projects columns
directly and orders by projected columns only, so its rows and their order
depend on the projected values alone. -/
def Select.typed (S : Schema) (sel : Select) : Bool :=
  let tables := sel.tables
  let aliases := sel.aliases
  let pre := match sel.source with | some s => [s.tbl] | none => []
  let policy (subj : Nat) (b : SqlB) : Bool :=
    hasAlias aliases subj
      && match sel.tctx subj with
         | some cx => b.typed S cx
         | none => false
  !sel.projs.isEmpty
    && (!sel.projs.any (fun p => match p with | .count _ => true | _ => false)
        || decide (sel.projs.length = 1))
    && (sel.offset.isNone || sel.limit.isSome)
    && listNodup (aliases.filterMap id)
    && tables.all (fun t => (S.table? t).isSome)
    && sel.locals.all (fun k => decide (k < tables.length) && hasAlias aliases k)
    && joinsTyped S pre sel.joins
    && sel.projs.all (fun p =>
        match p with
        | .col src c | .colAs src c _ => hasCol S tables src c
        | .present src c subj b _ => hasCol S tables src c && policy subj b
        | .named b _ => policy sel.subj b
        | .one _ | .count _ => true)
    && sel.wheres.all (fun w =>
        match w with
        | .predicate p => p.typed S tables && (decide (p.eCount = 0) || aliases.all Option.isSome)
        | .policy b => policy sel.subj b)
    && sel.order.all (fun k => hasCol S tables k.src k.col)
    && (!sel.distinct
        || (sel.projs.all (fun p => p.colOf.isSome)
            && sel.order.all (fun k => sel.projs.any (fun p => p.colOf == some (k.src, k.col)))))

/-- Whether a statement is well-typed against the schema. The runtime's
statements name only the runtime's tables. -/
def Stmt.typed (S : Schema) : Stmt → Bool
  | .tx _ | .runtime _ => true
  | .select s => s.typed S
  | .guard tbl key b _ => (S.colInfo tbl key).isSome && b.typed S { subj := tbl, locals := [] }
  | .image tbl cols =>
    (S.table? tbl).isSome && !cols.isEmpty
      && cols.all fun p => p.1.typed S { subj := tbl, locals := [] }
  | .viewer v =>
    decide (S.authUser = some v.user) && decide (v.idCol = S.idCol)
      && !v.cols.isEmpty
      && v.cols.all (fun c => (S.colInfo v.user c).isSome)
      && v.extra.all (fun p => p.1.typed S { subj := v.user, locals := [] })
  | .insert mode tbl cols =>
    (S.table? tbl).isSome && !cols.isEmpty
      && cols.all (fun c => (S.colInfo tbl c).isSome)
      && (match mode with
          | .upsert key set => (S.colInfo tbl key).isSome && set.all (fun c => cols.contains c)
          | _ => true)
  | .update tbl set key =>
    (S.table? tbl).isSome && !set.isEmpty
      && (set ++ [key]).all (fun c => (S.colInfo tbl c).isSome)
  | .delete tbl key => (S.colInfo tbl key).isSome

/-! ## Read sets and wire projections -/

/-- The columns and tables a part of a statement reads. A table is read when
its rows are: their existence, number, and order. -/
structure Reads where
  cols : List (Table × Col)
  tables : List Table
  deriving Repr

def Reads.append (a b : Reads) : Reads := ⟨a.cols ++ b.cols, a.tables ++ b.tables⟩

instance : Append Reads := ⟨Reads.append⟩

def Reads.none : Reads := ⟨[], []⟩

def Reads.all : List Reads → Reads
  | [] => .none
  | r :: rs => r ++ Reads.all rs

/-- The columns a term of a policy boolean reads. The viewer id and columns
are columns of the `auth` entity. -/
def Term.reads (S : Schema) (cx : TCtx) : Term → List (Table × Col)
  | .subj c => [(cx.subj, c)]
  | .loc k c =>
    match cx.locals[k]? with
    | some t => [(t, c)]
    | none => []
  | .viewer =>
    match S.authUser with
    | some u => [(u, S.idCol)]
    | none => []
  | .viewerCol c =>
    match S.authUser with
    | some u => [(u, c)]
    | none => []
  | .lit _ | .const _ => []

/-- What a policy boolean reads: the columns of its terms and the table of
each `EXISTS`. -/
def SqlB.reads (S : Schema) : SqlB → TCtx → Reads
  | .tt, _ | .ff, _ => .none
  | .cmp a _ b, cx => ⟨a.reads S cx ++ b.reads S cx, []⟩
  | .inList a xs, cx => ⟨a.reads S cx ++ xs.flatMap (·.reads S cx), []⟩
  | .truthy a, cx | .isNull a _, cx => ⟨a.reads S cx, []⟩
  | .exist t c, cx => ⟨[], [t]⟩ ++ c.reads S { cx with locals := cx.locals ++ [t] }
  | .viewerPresent, _ => ⟨Term.reads S ⟨0, []⟩ .viewer, []⟩
  | .and a b, cx | .or a b, cx => a.reads S cx ++ b.reads S cx
  | .not a, cx => a.reads S cx

def srcCol (tables : List Table) (src : Nat) (c : Col) : List (Table × Col) :=
  match tables[src]? with
  | some t => [(t, c)]
  | none => []

def SqlPredicate.cols (tables : List Table) : SqlPredicate → List (Table × Col)
  | .tt | .ff => []
  | .cmp src c _ _ | .inList src c _ | .isNull src c _ =>
    match tables[src]? with
    | some t => [(t, c)]
    | none => []
  | .inSelect src c tbl key p =>
    (match tables[src]? with
     | some t => [(t, c)]
     | none => []) ++ (tbl, key) :: p.cols [tbl]
  | .and a b | .or a b => a.cols tables ++ b.cols tables
  | .cmpCol s1 c1 _ s2 c2 => srcCol tables s1 c1 ++ srcCol tables s2 c2
  | .exists tbl p _ _ => p.cols (tables ++ [tbl])

/-- The tables whose rows the subqueries of a relational filter read. -/
def SqlPredicate.subTables : SqlPredicate → List Table
  | .inSelect _ _ tbl _ p => tbl :: p.subTables
  | .and a b | .or a b => a.subTables ++ b.subTables
  | .exists tbl p _ _ => tbl :: p.subTables
  | _ => []

/-- What the policy booleans of a filter's relational `EXISTS` read, each
about its inner row. -/
def SqlPredicate.policyReads (S : Schema) : SqlPredicate → Reads
  | .exists tbl p pol _ => p.policyReads S ++ pol.reads S { subj := tbl, locals := [] }
  | .and a b | .or a b => a.policyReads S ++ b.policyReads S
  | .inSelect _ _ _ _ p => p.policyReads S
  | _ => .none

/-- What a policy boolean of a `SELECT`, asked of source `subj`, reads. -/
def Select.boolReads (S : Schema) (sel : Select) (subj : Nat) (b : SqlB) : Reads :=
  match sel.tctx subj with
  | some cx => b.reads S cx
  | none => .none

/-- What the policy boolean of a result column reads. -/
def Proj.policyReads (S : Schema) (sel : Select) : Proj → Reads
  | .present _ _ subj b _ => sel.boolReads S subj b
  | .named b _ => sel.boolReads S sel.subj b
  | _ => .none

def WherePart.policyReads (S : Schema) (sel : Select) : WherePart → Reads
  | .policy b => sel.boolReads S sel.subj b
  | .predicate p => p.policyReads S

/-- What the policy booleans of a statement read. -/
def Stmt.policyReads (S : Schema) : Stmt → Reads
  | .select s =>
    Reads.all (s.projs.map (·.policyReads S s)) ++ Reads.all (s.wheres.map (·.policyReads S s))
  | .guard tbl _ b _ => b.reads S { subj := tbl, locals := [] }
  | .image tbl cols => Reads.all (cols.map fun p => p.1.reads S { subj := tbl, locals := [] })
  | .viewer v => Reads.all (v.extra.map fun p => p.1.reads S { subj := v.user, locals := [] })
  | _ => .none

/-- The source column of a result column, outside its policy boolean. -/
def Proj.plainCols (tables : List Table) : Proj → List (Table × Col)
  | .col src c | .colAs src c _ | .present src c _ _ _ => srcCol tables src c
  | _ => []

/-- The columns a relational filter reads. -/
def WherePart.plainCols (tables : List Table) : WherePart → List (Table × Col)
  | .predicate p => p.cols tables
  | .policy _ => []

/-- The tables whose rows the subqueries of a `WHERE` part read. -/
def WherePart.subTables : WherePart → List Table
  | .predicate p => p.subTables
  | .policy _ => []

def Proj.isPolicy : Proj → Bool
  | .present .. | .named .. => true
  | _ => false

/-- The result columns of a `SELECT` that what a client sees can depend on:
the wire-projected columns and the policy columns. For a policy statement,
and for `SELECT DISTINCT`, whose rows depend on every projected value, every
column. -/
def Select.outIdx (sel : Select) (policy : Bool) : List Nat :=
  (List.range sel.projs.length).filter fun i =>
    policy || sel.distinct || sel.wire.contains i
      || (match sel.projs[i]? with
          | some p => p.isPolicy
          | none => false)

/-- What a statement reads outside its policy booleans: the tables of `FROM`,
`JOIN`, and subqueries, the columns of `ON`, relational filters, and
`ORDER BY`, and the source columns of the result columns of `outIdx`. -/
def Stmt.plainReads (policy : Bool) : Stmt → Reads
  | .select s =>
    let tables := s.tables
    ⟨s.joins.flatMap (fun j => (j.tbl, j.col) :: srcCol tables j.onSrc j.onCol)
        ++ s.wheres.flatMap (·.plainCols tables)
        ++ s.order.flatMap (fun k => srcCol tables k.src k.col)
        ++ (s.outIdx policy).flatMap (fun i =>
          match s.projs[i]? with
          | some p => p.plainCols tables
          | none => []),
      tables ++ s.wheres.flatMap (·.subTables)⟩
  | .guard tbl key _ _ => ⟨[(tbl, key)], [tbl]⟩
  | .viewer v =>
    ⟨(v.user, v.idCol) :: v.wire.flatMap (fun i =>
        match v.cols[i]? with
        | some c => [(v.user, c)]
        | none => []),
      [v.user]⟩
  | _ => .none

end Noon

