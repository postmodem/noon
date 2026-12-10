import Noon.Join
import Noon.Js
import Noon.Route

/-
What a certificate holds. A per-app module defines one `Certificate`: the
program's name table, schema, DDL text, rules, every statement of its
statement table with its text and the labels of its policy booleans, its
JavaScript decisions, its route loads with their stated reveal points, and
the questions it decides row by row.
-/
namespace Noon

/-- What one policy boolean of a statement answers. -/
inductive Label where
  /-- The boolean is the lowering of question `q` about the statement's
  subject row (or, in an image statement, the row image). -/
  | question (q : Question)
  /-- The boolean of an image statement is question `q` asked of the row
  whose id is the image's `id` column. -/
  | byId (q : Question)
  /-- The boolean is atom `k` of question `q`, which is decided row by row. -/
  | atom (q : Question) (k : Nat)
  /-- A `WHERE` part of a join slice: a conjunct of the join form's policy. -/
  | join
  /-- A presence column without a policy. -/
  | plain
  deriving DecidableEq, Repr

/-- The label of a join slice: the question whose filter the join replaces,
the unique index of the policy table that makes the join duplicate-free, and
the policy table's column compared with the viewer id. -/
structure JoinLabel where
  q : Question
  index : Name
  viewerCol : Col
  deriving DecidableEq, Repr

/-- One statement of the statement table. -/
structure StmtEntry where
  stmt : Stmt
  /-- The statement's SQL text. -/
  text : Bytes
  /-- One label per policy boolean of the statement, in text order: each
  presence column and policy column of a `SELECT`, then each policy part of
  its `WHERE`; the boolean of a guard; each column of an image statement;
  each policy column of the viewer statement. -/
  labels : List Label
  /-- The join label, when the statement is a join slice. -/
  join : Option JoinLabel
  /-- The row-by-row questions this statement is run to decide, when it is a
  policy statement. -/
  policyOf : List Question
  deriving Repr

/-- A policy question decided by a JavaScript expression over a row image. -/
structure JsDecision where
  /-- `question q` for a whole question, or `atom q k` for an atom of a
  question decided row by row. -/
  label : Label
  term : SqlB
  /-- The JavaScript name of the image. -/
  img : Bytes
  /-- The expression's text. -/
  text : Bytes
  deriving Repr

/-- A route load: its statements, as indices into the statement table with
the viewer statement first, the `server` columns and tables it is stated
to reveal, its view, its auth gates, and the lines of `checkRouteAuthGate`
the emitted server runs for them. -/
structure RouteLoad where
  /-- The route's path pattern. -/
  path : Bytes
  stmts : List Nat
  reveals : Reads
  view : Name
  guard : RouteGuard
  guardText : Bytes
  deriving Repr

structure Certificate where
  names : Names
  schema : Schema
  /-- The program's DDL text. -/
  ddl : Bytes
  rules : Rules
  /-- The statement table in chunks of 64: statement `i` is entry `i % 64` of
  chunk `i / 64`. -/
  stmts : List (List StmtEntry)
  decisions : List JsDecision
  routes : List RouteLoad
  /-- The questions decided row by row. -/
  rowByRow : List Question
  deriving Repr

/-- Statement `i` of the statement table. -/
def Certificate.stmt? (c : Certificate) (i : Nat) : Option StmtEntry :=
  (c.stmts.getD (i / 64) [])[i % 64]?

/-! ## Policy booleans of a statement -/

/-- A policy boolean of a statement, with where it sits. -/
inductive Slot where
  | guard (tbl : Table) (key : Col) (b : SqlB)
  | named (sel : Select) (b : SqlB)
  | part (sel : Select) (b : SqlB)
  | present (sel : Select) (src : Nat) (c : Col) (subj : Nat) (b : SqlB)
  | image (tbl : Table) (b : SqlB)
  | viewer (v : ViewerStmt) (b : SqlB)
  /-- The policy boolean of a relational `EXISTS` over table `tbl`, about
  the `EXISTS` row. -/
  | existsPol (tbl : Table) (b : SqlB)

/-- The policy booleans of a filter's relational `EXISTS` in text order: a
nested `EXISTS` before the policy boolean of the one around it. -/
def SqlPredicate.slots : SqlPredicate → List Slot
  | .exists tbl p b _ => p.slots ++ [.existsPol tbl b]
  | .and a b | .or a b => a.slots ++ b.slots
  | _ => []

def Select.slots (sel : Select) : List Slot :=
  sel.projs.filterMap (fun p =>
      match p with
      | .present src c subj b _ => some (.present sel src c subj b)
      | .named b _ => some (.named sel b)
      | _ => none)
    ++ sel.wheres.flatMap (fun w =>
      match w with
      | .policy b => [.part sel b]
      | .predicate p => p.slots)

/-- The policy booleans of a statement in text order. -/
def Stmt.slots : Stmt → List Slot
  | .select s => s.slots
  | .guard tbl key b _ => [.guard tbl key b]
  | .image tbl cols => cols.map (fun p => .image tbl p.1)
  | .viewer v => v.extra.map (fun p => .viewer v p.1)
  | _ => []

/-- Whether a `SELECT` reads the question's rows as its `FROM` table. -/
def Select.fromTable (S : Schema) (sel : Select) (q : Question) : Bool :=
  match sel.source with
  | some s => decide (s.tbl = S.rowTable q.table)
  | none => false

/-- Whether the `FROM` table of a `SELECT` is an entity in the scope the
question is about. -/
def Select.inScope (S : Schema) (sel : Select) (q : Question) : Bool :=
  match sel.source with
  | some s =>
    match S.table? s.tbl with
    | some td => decide (td.kind = .entity (some q.table))
    | none => false
  | none => false

/-- Whether the subject of a presence column is a row of the question's
table: the `FROM` row, the joined row itself, or the row of an inner join
(the slice row of a join slice). -/
def Select.presentSubject (S : Schema) (sel : Select) (src subj : Nat) (q : Question) : Bool :=
  (decide (subj = 0) && sel.fromTable S q)
    || (sel.source.isSome
        && (match subj with
            | k + 1 =>
              match sel.joins[k]? with
              | some j => decide (j.tbl = S.rowTable q.table) && (decide (subj = src) || !j.left)
              | none => false
            | 0 => false))

/-- Whether a policy boolean is what its label says: its position has the
shape the label needs, and `check` accepts the boolean. `rb` lists the
questions decided row by row; `joined` says the statement is a join slice. -/
def Slot.ok (S : Schema) (R : Rules) (rb : List Question) (joined : Bool) : Slot → Label → Bool
  | _, .atom q _ => rb.contains q
  | .guard tbl key b, .question q =>
    decide (tbl = S.rowTable q.table) && decide (key = S.idCol) && S.isRowTable tbl
      && check (lower S R q) b
  | .named sel b, .question q =>
    sel.fromTable S q && decide (sel.subj = 0) && sel.locals.isEmpty && check (lower S R q) b
  | .part sel b, .question q =>
    !joined && sel.fromTable S q && decide (sel.subj = 0) && sel.locals.isEmpty
      && check (lower S R q) b
  | .part _ _, .join => joined
  | .present sel src _ subj b, .question q =>
    sel.presentSubject S src subj q && checkLift (lower S R q) sel.locals.length b
  | .present _ _ _ _ b, .plain => decide (b = .tt)
  | .image tbl b, .question q => decide (tbl = S.rowTable q.table) && check (lower S R q) b
  | .image tbl b, .byId q => decide (tbl = q.table) && check (lowerById S R q S.idCol) b
  | .named sel b, .byId q =>
    sel.inScope S q && decide (sel.subj = 0) && sel.locals.isEmpty
      && decide (S.scopeCol ≠ S.idCol) && check (lowerById S R q S.scopeCol) b
  | .viewer v b, .question q =>
    decide (S.authUser = some v.user) && decide (v.user = S.rowTable q.table)
      && checkViewer (lower S R q) b
  | .existsPol tbl b, .question q =>
    decide (tbl = S.rowTable q.table) && decide (q.action = .read) && !q.own
      && check (lower S R q) b
  | .existsPol _ b, .plain => decide (b = .tt)
  | _, _ => false

/-- What a labeled policy boolean guarantees, for every database satisfying
the schema, every viewer, and every bind list. Non-question labels carry their
exact structural constraints (`atom` is in `rb`, `join` is on a join slice,
`plain` has no policy), and mismatched `(Slot, Label)` pairs are `False`. -/
def Slot.Sound (S : Schema) (R : Rules) (rb : List Question) (joined : Bool) :
    Slot → Label → Prop
  | _, .atom q _ => q ∈ rb
  | .part _ _, .join => joined = true
  | .present _ _ _ _ b, .plain => b = .tt
  | .existsPol _ b, .plain => b = .tt
  | .existsPol tbl b, .question q =>
    q.action = .read ∧ q.own = false ∧
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → ∀ r ∈ w.db tbl,
      b.eval w.db (env.benv r []) = .ofBool (meaning S R w q r)
  | .guard tbl key b, .question q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w →
      guardEval w.db env tbl key b
        = (TV.ofBool (rowQ S w.db tbl (env.params.getD 0 .null) (meaning S R w q))).toVal
  | .named sel b, .question q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → ∀ tup ∈ sel.tuples w.db, ∀ name,
      (Proj.named b name).eval w.db env sel tup
        = (TV.ofBool (meaning S R w q (tup.getD 0 []))).toVal
  | .part sel b, .question q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → ∀ tup ∈ sel.tuples w.db,
      (WherePart.policy b).holds w.db env sel tup = meaning S R w q (tup.getD 0 [])
  | .present sel src c subj b, .question q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → ∀ tup ∈ sel.tuples w.db, ∀ name,
      (Proj.present src c subj b name).eval w.db env sel tup
        = (TV.ofBool (decide ((tup.getD src []).col c ≠ .null)
            && meaning S R w q (tup.getD subj []))).toVal
  | .image _ b, .question q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → S.SubjOK w.db q env.image →
      (b.eval w.db (env.benv env.image [])).toVal
        = (TV.ofBool (meaning S R w q env.image)).toVal
  | .image _ b, .byId q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → env.image.col S.idCol ≠ .null →
      (∃ p ∈ w.db q.table, p.col S.idCol = env.image.col S.idCol) →
      (b.eval w.db (env.benv env.image [])).toVal
        = (TV.ofBool (rowQ S w.db q.table (env.image.col S.idCol) (meaning S R w q))).toVal
  | .named sel b, .byId q =>
    ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w → ∀ tup ∈ sel.tuples w.db, ∀ name,
      (Proj.named b name).eval w.db env sel tup
        = (TV.ofBool (rowQ S w.db q.table ((tup.getD 0 []).col S.scopeCol)
            (meaning S R w q))).toVal
  | .viewer _ b, .question q =>
    ∀ (w : World), Fits S w → ∀ u, w.viewer = some u →
      (b.eval w.db { subj := u, locals := [], viewerId := u.col S.idCol, viewerRow := u,
                     consts := w.consts }).toVal
        = (TV.ofBool (meaning S R w q u)).toVal
  | _, _ => False

theorem Select.fromTable_mem {S : Schema} {sel : Select} {q : Question}
    (h : sel.fromTable S q = true) {db : DB} {tup : List Row} (htup : tup ∈ sel.tuples db) :
    tup.getD 0 [] ∈ db (S.rowTable q.table) := by
  simp only [Select.fromTable] at h
  split at h
  · rename_i s hs
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact Select.tuples_head hs tup htup
  · cases h

theorem Slot.ok_sound {S : Schema} {R : Rules} {rb : List Question} {joined : Bool} {s : Slot}
    {l : Label} (h : s.ok S R rb joined l = true) : s.Sound S R rb joined l := by
  cases l with
  | atom q k => cases s <;> simpa [Slot.ok, Slot.Sound, List.contains_iff_mem] using h
  | join =>
    cases s with
    | part _ _ => simpa [Slot.ok, Slot.Sound] using h
    | _ => simp [Slot.ok] at h
  | plain =>
    cases s with
    | present _ _ _ _ _ => simpa [Slot.ok, Slot.Sound] using h
    | existsPol _ _ => simpa [Slot.ok, Slot.Sound] using h
    | _ => simp [Slot.ok] at h
  | byId q =>
    cases s with
    | image tbl b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hc⟩ := h
      intro w env hf henv hnn hpar
      obtain ⟨g, hg, he⟩ := check_sound hc
      rw [he, lowerById_sound hf hg (ρ := env.benv env.image []) (henv.agree _ _) rfl hnn hpar]
      rfl
    | named sel b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨hin, hsubj⟩, hloc⟩, hne⟩, hc⟩ := h
      intro w env hf henv tup htup name
      simp only [Select.inScope] at hin
      split at hin
      · rename_i s hs
        split at hin
        · rename_i td htd
          simp only [decide_eq_true_eq] at hin
          have hmem : tup.getD 0 [] ∈ w.db s.tbl := Select.tuples_head hs tup htup
          have hrok := hf.wf.rowOK_of_mem s.tbl hmem
          have hci : S.colInfo s.tbl S.scopeCol = some (true, .ref q.table) := by
            simp [Schema.colInfo, htd, hin, hne]
          have hnn : (tup.getD 0 []).col S.scopeCol ≠ .null := hrok.1 _ _ hci
          have href : S.refOf s.tbl S.scopeCol = some q.table := by simp [Schema.refOf, hci]
          have hpar := hrok.2 _ _ href hnn
          obtain ⟨g, hg, he⟩ := check_sound hc
          have hsub : (sel.benv env sel.subj tup).subj = tup.getD 0 [] := by
            simp [Select.benv, QEnv.benv, hsubj]
          simp only [Proj.eval]
          rw [he, lowerById_sound hf hg (ρ := sel.benv env sel.subj tup) (henv.agree _ _)
            (by simp [Select.benv, QEnv.benv, hloc]) (by rw [hsub]; exact hnn)
            (by rw [hsub]; exact hpar), hsub]
        · cases hin
      · cases hin
    | _ => simp [Slot.ok] at h
  | question q =>
    cases s with
    | guard tbl key b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hirt⟩, hc⟩ := h
      intro w env hf henv
      exact guard_bridge hf hc henv hirt
    | named sel b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨hfrom, hsubj⟩, hloc⟩, hc⟩ := h
      intro w env hf henv tup htup name
      have hrow := hf.wf.subjOK (q := q) (Select.fromTable_mem hfrom htup)
      have := named_bridge hf hc henv hloc (tup := tup) (by rw [hsubj]; exact hrow) name
      rw [hsubj] at this
      exact this
    | part sel b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨_, hfrom⟩, hsubj⟩, hloc⟩, hc⟩ := h
      intro w env hf henv tup htup
      have hrow := hf.wf.subjOK (q := q) (Select.fromTable_mem hfrom htup)
      have := where_bridge hf hc henv hloc (tup := tup) (by rw [hsubj]; exact hrow)
      rw [hsubj] at this
      exact this
    | present sel src c subj b =>
      simp only [Slot.ok, Bool.and_eq_true] at h
      obtain ⟨hsub, hc⟩ := h
      intro w env hf henv tup htup name
      simp only [Proj.eval]
      by_cases hpresent : (tup.getD src []).col c = .null
      · have hd : decide ((tup.getD src []).col c ≠ .null) = false :=
          decide_eq_false (fun h => h hpresent)
        rw [hd]
        rfl
      · have hd : decide ((tup.getD src []).col c ≠ .null) = true := decide_eq_true hpresent
        have hrow : S.SubjOK w.db q (tup.getD subj []) := by
          simp only [Select.presentSubject, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hsub
          rcases hsub with ⟨rfl, hfrom⟩ | ⟨hsrc, hjoin⟩
          · exact hf.wf.subjOK (Select.fromTable_mem hfrom htup)
          · cases subj with
            | zero => simp at hjoin
            | succ k =>
              simp only at hjoin
              split at hjoin
              · rename_i j hj
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                  Bool.not_eq_true'] at hjoin
                obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsrc
                rcases Select.tuples_join hs htup hj with ⟨hnil, hleft⟩ | hmem
                · rcases hjoin.2 with heq | hinner
                  · rw [heq] at hnil
                    rw [hnil] at hpresent
                    simp at hpresent
                  · rw [hleft] at hinner
                    cases hinner
                · rw [hjoin.1] at hmem
                  exact hf.wf.subjOK hmem
              · cases hjoin
        have hlen : (sel.benv env subj tup).locals.length = sel.locals.length := by
          simp [Select.benv, QEnv.benv]
        rw [lifted_sound hf (ρ := sel.benv env subj tup) (by rw [hlen]; exact hc) hrow
          (henv.agree _ _) rfl, hd]
        simp
    | image tbl b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hc⟩ := h
      intro w env hf henv hrow
      exact image_bridge hf hc henv hrow
    | viewer v b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hauth, huser⟩, hc⟩ := h
      intro w hf u hu
      obtain ⟨_, t, ht, hmem⟩ := hf.viewer u hu
      rw [hauth] at ht
      cases ht
      rw [huser] at hmem
      exact viewer_bridge hf hc hu (hf.wf.subjOK hmem)
    | existsPol tbl b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨htbl, hact⟩, hown⟩, hc⟩ := h
      refine ⟨hact, hown, ?_⟩
      intro w env hf henv r hr
      rw [htbl] at hr
      exact emitted_sound hf hc (hf.wf.subjOK hr) (henv.agree r []) rfl rfl

/-! ## Join slices -/

/-- Whether a relational filter reads no column of source 0. -/
def SqlPredicate.noSrc0 : SqlPredicate → Bool
  | .tt | .ff => true
  | .cmp src _ _ _ | .inList src _ _ | .isNull src _ _ | .inSelect src _ _ _ _ =>
    decide (0 < src)
  | .and a b | .or a b => a.noSrc0 && b.noSrc0
  | .cmpCol s1 _ _ s2 _ => decide (0 < s1) && decide (0 < s2)
  | .exists _ p _ _ => p.noSrc0

theorem SqlPredicate.eval_noSrc0 (db : DB) (env : QEnv) (x y : Row) :
    ∀ {p : SqlPredicate} (rest : List Row), p.noSrc0 = true →
      p.eval db env (x :: rest) = p.eval db env (y :: rest)
  | .tt, _, _ => rfl
  | .ff, _, _ => rfl
  | .cmp src c op v, _, h => by
    simp only [SqlPredicate.noSrc0, decide_eq_true_eq] at h
    cases src with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | .inList src c vs, _, h => by
    simp only [SqlPredicate.noSrc0, decide_eq_true_eq] at h
    cases src with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | .isNull src c neg, _, h => by
    simp only [SqlPredicate.noSrc0, decide_eq_true_eq] at h
    cases src with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | .inSelect src c tbl key p, _, h => by
    simp only [SqlPredicate.noSrc0, decide_eq_true_eq] at h
    cases src with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | .and a b, rest, h => by
    simp only [SqlPredicate.noSrc0, Bool.and_eq_true] at h
    simp only [SqlPredicate.eval, SqlPredicate.eval_noSrc0 db env x y rest h.1,
      SqlPredicate.eval_noSrc0 db env x y rest h.2]
  | .or a b, rest, h => by
    simp only [SqlPredicate.noSrc0, Bool.and_eq_true] at h
    simp only [SqlPredicate.eval, SqlPredicate.eval_noSrc0 db env x y rest h.1,
      SqlPredicate.eval_noSrc0 db env x y rest h.2]
  | .cmpCol s1 c1 op s2 c2, _, h => by
    simp only [SqlPredicate.noSrc0, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases s1 with
    | zero => exact absurd h1 (Nat.lt_irrefl 0)
    | succ k1 =>
      cases s2 with
      | zero => exact absurd h2 (Nat.lt_irrefl 0)
      | succ k2 => rfl
  | .exists tbl p pol neg, rest, h => by
    simp only [SqlPredicate.noSrc0] at h
    rw [SqlPredicate.eval_exists, SqlPredicate.eval_exists]
    congr 2
    apply any_congr_mem
    intro r _
    rw [List.cons_append, List.cons_append, SqlPredicate.eval_noSrc0 db env x y (rest ++ [r]) h]

/-- The policy parts of a `WHERE`. -/
def condsOf (ws : List WherePart) : List SqlB :=
  ws.filterMap fun w =>
    match w with
    | .policy b => some b
    | .predicate _ => none

/-- Whether the relational filters of a `WHERE` hold on the rows of sources
1, 2, … of a tuple. -/
def predicatesHold (db : DB) (ws : List WherePart) (env : QEnv) (rest : List Row) : Bool :=
  ws.all fun w =>
    match w with
    | .predicate p => (p.eval db env ([] :: rest)).isTrue
    | .policy _ => true

/-- A join on source `k + 1` as a join on source `k`. -/
def Join.down (j : Join) : Join := { j with onSrc := j.onSrc - 1 }

/-- The tuples that start with the slice row `t`: the row with the joins
after the policy join. -/
def sliceExt (db : DB) (js : List Join) (t : Row) : List (List Row) :=
  js.foldl (fun tups m => joinStep db m.down tups) [[t]]

/-- The tuples of the slice table of a join slice with the joins after the
policy join: sources 1, 2, … of the statement. -/
def Select.sliceTuples (db : DB) (sel : Select) : List (List Row) :=
  match sel.joins with
  | j :: js => (db j.tbl).flatMap (sliceExt db js)
  | [] => []

/-- Whether a projection reads no column of source 0 (the policy table of a
join slice). -/
def Proj.noSrc0 : Proj → Bool
  | .col src _ | .colAs src _ _ => decide (0 < src)
  | .present src _ subj _ _ => decide (0 < src) && decide (0 < subj)
  | .named _ _ | .one _ | .count _ => true

/-- Whether a `SELECT` is the join form of a slice read filter of question
`l.q`: `FROM P JOIN T ON T.sc = P.jc …` with the slice row as the subject
and the policy row as the local row, further joins, projections, order keys,
and relational filters that do not read the policy row, a unique index of `P`
named `l.index` over columns among `jc` and `l.viewerCol`, a policy part
comparing `l.viewerCol` with the viewer id, and policy parts that `check`
accepts as the body of the question's `EXISTS`. -/
def Select.joinOK (S : Schema) (R : Rules) (sel : Select) (l : JoinLabel) : Bool :=
  match sel.source, sel.joins with
  | some src, j :: js =>
    src.alias.isSome && !j.left && decide (j.onSrc = 0) && decide (j.tbl = S.rowTable l.q.table)
      && decide (sel.subj = 1) && decide (sel.locals = [0])
      && js.all (fun m => decide (0 < m.onSrc))
      && sel.projs.all Proj.noSrc0
      && sel.order.all (fun k => decide (0 < k.src))
      && sel.wheres.all (fun w =>
          match w with
          | .predicate p => p.noSrc0
          | .policy _ => true)
      && (andList (condsOf sel.wheres)).pins l.viewerCol
      && (match S.table? src.tbl with
          | some td => td.indexes.any fun idx =>
              decide (idx.name = l.index) && idx.unique
                && idx.cols.all fun c => decide (c = j.onCol) || decide (c = l.viewerCol)
          | none => false)
      && check (lower S R l.q)
          (.exist src.tbl (.and (.cmp (.loc 0 j.onCol) .eq (.subj j.col))
            (andList (condsOf sel.wheres))))
  | _, _ => false

/-- What a join slice guarantees: its projections and order keys do not read
the policy table, and the tuples it keeps, without the policy row, are, as a
bag, the tuples of the slice table with the other joins on whose slice row the
question's meaning is true and on which the relational filters hold. -/
def Select.JoinSound (S : Schema) (R : Rules) (sel : Select) (q : Question) : Prop :=
  sel.projs.all Proj.noSrc0 = true
    ∧ sel.order.all (fun k => decide (0 < k.src)) = true
    ∧ ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w →
      ((sel.kept w.db env).map fun tup => tup.drop 1).Perm
        ((sel.sliceTuples w.db).filter fun rest =>
          meaning S R w q (rest.getD 0 []) && predicatesHold w.db sel.wheres env rest)

theorem evalAll_isTrue (db : DB) (ρ : BEnv) (cs : List SqlB) :
    (evalAll db ρ cs).isTrue = cs.all fun c => (c.eval db ρ).isTrue := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalAll, List.foldr_cons, List.all_cons, TV.isTrue_and] at ih ⊢
    rw [ih]

theorem joinStep_cons (db : DB) (j : Join) (hj : 0 < j.onSrc) (p : Row)
    (tups : List (List Row)) :
    joinStep db j (tups.map (p :: ·)) = (joinStep db j.down tups).map (p :: ·) := by
  obtain ⟨left, tbl, alias, col, onSrc, onCol⟩ := j
  cases onSrc with
  | zero => exact absurd hj (Nat.lt_irrefl 0)
  | succ o =>
    simp only [joinStep, List.flatMap_map, List.map_flatMap]
    apply flatMap_congr_mem
    intro tup _
    have key : ∀ (c : Bool) (ms : List Row),
        (if c = true then [(p :: tup) ++ [([] : Row)]]
          else ms.map (fun r => (p :: tup) ++ [r]))
          = (if c = true then [tup ++ [[]]] else ms.map (fun r => tup ++ [r])).map
              (p :: ·) := by
      intro c ms
      cases c <;> simp
    exact key _ _

theorem flatMap_single {α β} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem foldl_joins_cons (db : DB) (p : Row) :
    ∀ (js : List Join) (tups : List (List Row)),
      js.all (fun m => decide (0 < m.onSrc)) = true →
      js.foldl (fun tups m => joinStep db m tups) (tups.map (p :: ·))
        = (js.foldl (fun tups m => joinStep db m.down tups) tups).map (p :: ·)
  | [], _, _ => rfl
  | m :: js, tups, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.foldl_cons]
    rw [joinStep_cons db m h.1 p tups]
    exact foldl_joins_cons db p js _ h.2

/-- A fold of steps that each work tuple by tuple works part by part. -/
theorem foldl_flatMap_comm {α β γ} (step : List β → γ → List β)
    (hstep : ∀ (l : List α) (f : α → List β) (c : γ),
      step (l.flatMap f) c = l.flatMap (fun x => step (f x) c)) :
    ∀ (cs : List γ) (l : List α) (f : α → List β),
      cs.foldl step (l.flatMap f) = l.flatMap (fun x => cs.foldl step (f x))
  | [], _, _ => rfl
  | c :: cs, l, f => by
    simp only [List.foldl_cons]
    rw [hstep l f c]
    exact foldl_flatMap_comm step hstep cs l _

theorem sliceExt_head (db : DB) (t : Row) :
    ∀ (js : List Join) (tups : List (List Row)), (∀ tup ∈ tups, ∃ tl, tup = t :: tl) →
      ∀ tup ∈ js.foldl (fun tups m => joinStep db m.down tups) tups, ∃ tl, tup = t :: tl
  | [], _, h => h
  | m :: js, tups, h => by
    apply sliceExt_head db t js
    intro tup htup
    simp only [joinStep, List.mem_flatMap] at htup
    obtain ⟨t0, ht0, hin⟩ := htup
    obtain ⟨tl, rfl⟩ := h t0 ht0
    split at hin
    · simp only [List.mem_singleton] at hin
      exact ⟨tl ++ [[]], by simp [hin]⟩
    · simp only [List.mem_map] at hin
      obtain ⟨x, _, rfl⟩ := hin
      exact ⟨tl ++ [x], rfl⟩

theorem sliceExt_getD (db : DB) (js : List Join) (t : Row) {rest : List Row}
    (h : rest ∈ sliceExt db js t) : rest.getD 0 [] = t := by
  obtain ⟨tl, rfl⟩ := sliceExt_head db t js [[t]]
    (fun tup htup => ⟨[], by simpa using htup⟩) rest h
  rfl

theorem flatMap_filter_ite {α β} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap (fun a => if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- The tuples of a join slice: for each policy row, each slice row it joins
with the joins after the policy join. -/
theorem Select.tuples_join_slice {db : DB} {sel : Select} {src : Source} {j : Join}
    {js : List Join} (hsrc : sel.source = some src) (hj : sel.joins = j :: js)
    (hleft : j.left = false) (hon : j.onSrc = 0)
    (hjs : js.all (fun m => decide (0 < m.onSrc)) = true) :
    sel.tuples db = (db src.tbl).flatMap fun p =>
      (((db j.tbl).filter fun t =>
        (Val.eq3 (t.col j.col) (p.col j.onCol)).isTrue).flatMap (sliceExt db js)).map
          (p :: ·) := by
  have h1 : joinStep db j ((db src.tbl).map fun r => [r])
      = (db src.tbl).flatMap fun p =>
          (((db j.tbl).filter fun t =>
            (Val.eq3 (t.col j.col) (p.col j.onCol)).isTrue).flatMap fun t => [[t]]).map
              (p :: ·) := by
    simp only [joinStep, hleft, hon, Bool.false_and, Bool.false_eq_true, ite_false,
      List.flatMap_map]
    apply flatMap_congr_mem
    intro p _
    rw [flatMap_single, List.map_map]
    rfl
  simp only [Select.tuples, hsrc, hj, List.foldl_cons]
  rw [h1, foldl_flatMap_comm (fun tups m => joinStep db m tups)
    (fun l f c => by simp only [joinStep, List.flatMap_assoc])]
  apply flatMap_congr_mem
  intro p _
  rw [foldl_joins_cons db p js _ hjs]
  congr 1
  exact foldl_flatMap_comm (fun tups m => joinStep db m.down tups)
    (fun l f c => by simp only [joinStep, List.flatMap_assoc]) js _ _

theorem wheres_join_holds {db : DB} {env : QEnv} {sel : Select} (hsubj : sel.subj = 1)
    (hloc : sel.locals = [0]) (p : Row) (rest : List Row) :
    ∀ (ws : List WherePart),
      ws.all (fun w =>
          match w with
          | .predicate p => p.noSrc0
          | .policy _ => true) = true →
      ws.all (·.holds db env sel (p :: rest))
        = ((evalAll db (env.benv (rest.getD 0 []) [p]) (condsOf ws)).isTrue
            && predicatesHold db ws env rest)
  | [], _ => rfl
  | .predicate pr :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := wheres_join_holds (db := db) (env := env) hsubj hloc p rest ws h.2
    have hp : pr.eval db env (p :: rest) = pr.eval db env ([] :: rest) :=
      SqlPredicate.eval_noSrc0 db env p [] rest h.1
    simp only [List.all_cons, WherePart.holds, condsOf, List.filterMap_cons, predicatesHold, hp] at ih ⊢
    rw [ih, Bool.and_left_comm]
  | .policy b :: ws, h => by
    simp only [List.all_cons, Bool.true_and] at h
    have ih := wheres_join_holds (db := db) (env := env) hsubj hloc p rest ws h
    have hb : sel.benv env sel.subj (p :: rest) = env.benv (rest.getD 0 []) [p] := by
      simp [Select.benv, hsubj, hloc]
    simp only [List.all_cons, WherePart.holds, condsOf, List.filterMap_cons, predicatesHold, hb,
      evalAll, List.foldr_cons, TV.isTrue_and, Bool.true_and] at ih ⊢
    rw [ih, Bool.and_assoc]

/-- The tuples a join slice keeps, without the policy row. -/
theorem Select.kept_join_slice {db : DB} {env : QEnv} {sel : Select} {src : Source} {j : Join}
    {js : List Join} (hsrc : sel.source = some src) (hj : sel.joins = j :: js)
    (hleft : j.left = false) (hon : j.onSrc = 0)
    (hjs : js.all (fun m => decide (0 < m.onSrc)) = true) (hsubj : sel.subj = 1)
    (hloc : sel.locals = [0])
    (hpredicates : sel.wheres.all (fun w =>
      match w with
      | .predicate p => p.noSrc0
      | .policy _ => true) = true) :
    (sel.kept db env).map (fun tup => tup.drop 1)
      = (db src.tbl).flatMap fun p => ((db j.tbl).flatMap (sliceExt db js)).filter fun rest =>
          ((Val.eq3 ((rest.getD 0 []).col j.col) (p.col j.onCol)).isTrue
            && ((andList (condsOf sel.wheres)).eval db (env.benv (rest.getD 0 []) [p])).isTrue)
            && predicatesHold db sel.wheres env rest := by
  simp only [Select.kept]
  rw [Select.tuples_join_slice hsrc hj hleft hon hjs]
  simp only [List.filter_flatMap, List.map_flatMap]
  apply flatMap_congr_mem
  intro p _
  have hid : ((fun tup : List Row => tup.drop 1) ∘ fun rest => p :: rest) = id := by
    funext rest
    rfl
  rw [flatMap_filter_ite]
  apply flatMap_congr_mem
  intro t _
  by_cases hm : (Val.eq3 (t.col j.col) (p.col j.onCol)).isTrue = true
  · simp only [hm, ite_true]
    rw [List.filter_map, List.map_map, hid, List.map_id]
    apply List.filter_congr
    intro rest hrest
    simp only [Function.comp]
    rw [wheres_join_holds hsubj hloc p rest sel.wheres hpredicates, sliceExt_getD db js t hrest, hm,
      Bool.true_and, andList_eval]
  · simp only [hm, Bool.false_eq_true, ite_false]
    symm
    rw [List.filter_eq_nil_iff]
    intro rest hrest
    rw [sliceExt_getD db js t hrest]
    simp [hm]

theorem any_and_right {α} (l : List α) (f : α → Bool) (b : Bool) :
    l.any (fun a => f a && b) = (l.any f && b) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases b <;> simp_all

theorem Select.joinOK_sound {S : Schema} {R : Rules} {sel : Select} {l : JoinLabel}
    (h : sel.joinOK S R l = true) : sel.JoinSound S R l.q := by
  simp only [Select.joinOK] at h
  split at h
  · rename_i src j js hsrc hj
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hleft⟩, hon⟩, htbl⟩, hsubj⟩, hloc⟩, hjs⟩, hprojs⟩, horder⟩, hpredicates⟩, hpin⟩, hidx⟩, hc⟩ := h
    refine ⟨hprojs, horder, ?_⟩
    intro w env hf henv
    cases htd : S.table? src.tbl with
    | none => simp [htd] at hidx
    | some td =>
      simp only [htd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hidx
      obtain ⟨idx, hidxm, ⟨_, huniq⟩, hcols⟩ := hidx
      rw [Select.kept_join_slice hsrc hj hleft hon hjs hsubj hloc hpredicates]
      simp only [Select.sliceTuples, hj]
      have huniq' : ∀ rest ∈ (w.db j.tbl).flatMap (sliceExt w.db js),
          ((w.db src.tbl).filter fun p =>
            ((Val.eq3 ((rest.getD 0 []).col j.col) (p.col j.onCol)).isTrue
              && ((andList (condsOf sel.wheres)).eval w.db
                    (env.benv (rest.getD 0 []) [p])).isTrue)
              && predicatesHold w.db sel.wheres env rest).length ≤ 1 := by
        intro rest _
        apply length_filter_le_one
        refine List.Pairwise.imp ?_ (policy_row_pairwise hf.wf env (sc := j.col) htd hidxm huniq
          hcols hpin (rest.getD 0 []))
        intro p q hpq ⟨hp, hq⟩
        apply hpq
        simp only [Bool.and_eq_true] at hp hq ⊢
        exact ⟨hp.1, hq.1⟩
      refine (flatMap_filter_perm _ _ _ huniq').trans ?_
      have hfil : ((w.db j.tbl).flatMap (sliceExt w.db js)).filter (fun rest =>
            (w.db src.tbl).any fun p =>
              ((Val.eq3 ((rest.getD 0 []).col j.col) (p.col j.onCol)).isTrue
                && ((andList (condsOf sel.wheres)).eval w.db
                      (env.benv (rest.getD 0 []) [p])).isTrue)
                && predicatesHold w.db sel.wheres env rest)
          = ((w.db j.tbl).flatMap (sliceExt w.db js)).filter fun rest =>
              meaning S R w l.q (rest.getD 0 [])
                && predicatesHold w.db sel.wheres env rest := by
        apply List.filter_congr
        intro rest hrest
        obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hrest
        have hhead := sliceExt_getD w.db js t hrt
        rw [hhead, any_and_right, ← exists_join_eval w.db env src.tbl j.onCol j.col
          (andList (condsOf sel.wheres)) t]
        rw [htbl] at ht
        rw [emitted_sound hf hc (hf.wf.subjOK ht) (henv.agree _ _) rfl rfl, TV.isTrue_ofBool]
      rw [hfil]
  · cases h

/-! ## Statement entries -/

/-- Whether each policy boolean is what its label says, one label per
boolean. -/
def labelsOK (S : Schema) (R : Rules) (rb : List Question) (joined : Bool) :
    List Slot → List Label → Bool
  | [], [] => true
  | s :: ss, l :: ls => s.ok S R rb joined l && labelsOK S R rb joined ss ls
  | _, _ => false

def LabelsSound (S : Schema) (R : Rules) (rb : List Question) (joined : Bool) :
    List Slot → List Label → Prop
  | [], [] => True
  | s :: ss, l :: ls => s.Sound S R rb joined l ∧ LabelsSound S R rb joined ss ls
  | _, _ => False

theorem labelsOK_sound {S : Schema} {R : Rules} {rb : List Question} {joined : Bool} :
    ∀ (ss : List Slot) (ls : List Label), labelsOK S R rb joined ss ls = true →
      LabelsSound S R rb joined ss ls
  | [], [], _ => trivial
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | s :: ss, l :: ls, h => by
    simp only [labelsOK, Bool.and_eq_true] at h
    exact ⟨Slot.ok_sound h.1, labelsOK_sound ss ls h.2⟩

/-- Whether a join label sits on a join slice that passes `Select.joinOK`. -/
def StmtEntry.joinOK (S : Schema) (R : Rules) (e : StmtEntry) : Bool :=
  match e.join with
  | none => true
  | some l =>
    match e.stmt with
    | .select sel => sel.joinOK S R l
    | _ => false

/-- Items 1–3 of the certificate check for one statement: its text is the
rendering of its term, the term is well-typed, every policy boolean is what
its label says, a join slice is the join form of its question, and a policy
statement belongs to questions decided row by row. -/
def StmtEntry.ok (c : Certificate) (e : StmtEntry) : Bool :=
  Bytes.eqb (render c.names e.stmt) e.text
    && e.stmt.typed c.schema
    && labelsOK c.schema c.rules c.rowByRow e.join.isSome e.stmt.slots e.labels
    && e.joinOK c.schema c.rules
    && e.policyOf.all c.rowByRow.contains

structure StmtEntry.Sound (c : Certificate) (e : StmtEntry) : Prop where
  text : render c.names e.stmt = e.text
  typed : e.stmt.typed c.schema = true
  labels : LabelsSound c.schema c.rules c.rowByRow e.join.isSome e.stmt.slots e.labels
  join : ∀ l, e.join = some l →
    ∃ sel, e.stmt = .select sel ∧ sel.JoinSound c.schema c.rules l.q
  policyOf : ∀ q ∈ e.policyOf, q ∈ c.rowByRow

theorem StmtEntry.ok_sound {c : Certificate} {e : StmtEntry} (h : e.ok c = true) : e.Sound c := by
  simp only [StmtEntry.ok, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨htext, htyped⟩, hlabels⟩, hjoin⟩, hpol⟩ := h
  refine ⟨(Bytes.eqb_iff_eq _ _).mp htext, htyped, labelsOK_sound _ _ hlabels, ?_, hpol⟩
  intro l hl
  simp only [StmtEntry.joinOK, hl] at hjoin
  split at hjoin
  · rename_i sel hsel
    exact ⟨sel, hsel, Select.joinOK_sound hjoin⟩
  · cases hjoin

/-! ## JavaScript decisions -/

/-- Whether a JavaScript decision passes: its text is the rendering of its
term, and the term is the JavaScript form of its question's lowering, or
the decision is a well-typed atom of a question decided row by row. -/
def JsDecision.ok (c : Certificate) (d : JsDecision) : Bool :=
  Bytes.optEqb (renderJs c.names c.schema d.img d.term) d.text
    && (match d.label with
        | .question q =>
          checkJs c.schema (c.schema.rowTable q.table) (lower c.schema c.rules q) d.term
        | .atom q _ =>
          c.rowByRow.contains q && d.term.jsTyped c.schema (c.schema.rowTable q.table)
        | _ => false)

structure JsDecision.Sound (c : Certificate) (d : JsDecision) : Prop where
  text : renderJs c.names c.schema d.img d.term = some d.text
  valid : (∃ q, d.label = .question q)
    ∨ (∃ q k, d.label = .atom q k ∧ q ∈ c.rowByRow
        ∧ d.term.jsTyped c.schema (c.schema.rowTable q.table) = true)
  decides : ∀ q, d.label = .question q →
    ∀ (w : World) (row : Row) (e : JsEnv) (ρ : BEnv), Fits c.schema w →
      c.schema.SubjOK w.db q row → Agree c.schema w ρ → ρ.subj = row → ρ.locals = [] →
      JsRel c.schema (c.schema.rowTable q.table) e ρ →
      d.term.evalJs e = meaning c.schema c.rules w q row

theorem JsDecision.ok_sound {c : Certificate} {d : JsDecision} (h : d.ok c = true) :
    d.Sound c := by
  simp only [JsDecision.ok, Bool.and_eq_true] at h
  refine ⟨Bytes.optEqb_iff.mp h.1, ?_, ?_⟩
  · cases hl : d.label with
    | question q => exact Or.inl ⟨q, rfl⟩
    | atom q k =>
      have hc := h.2
      simp only [hl, Bool.and_eq_true, List.contains_iff_mem] at hc
      exact Or.inr ⟨q, k, rfl, hc.1, hc.2⟩
    | byId _ => have hc := h.2; simp [hl] at hc
    | join => have hc := h.2; simp [hl] at hc
    | plain => have hc := h.2; simp [hl] at hc
  · intro q hq w row e ρ hf hrow hag hsubj hloc hrel
    have hc := h.2
    simp only [hq] at hc
    exact js_bridge hf hc hrow hag hsubj hloc hrel

/-! ## Route loads -/

def Reads.subset (a b : Reads) : Bool :=
  a.cols.all b.cols.contains && a.tables.all b.tables.contains

theorem Reads.sub_of_subset {a b : Reads} (h : a.subset b = true) : a.Sub b := by
  simp only [Reads.subset, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact h

/-- The statements of a load, by their indices in the statement table. A
statement with `policyOf` questions is a policy statement. -/
def Certificate.load? (c : Certificate) : List Nat → Option Load
  | [] => some []
  | i :: rest =>
    match c.stmt? i, c.load? rest with
    | some e, some load => some (⟨e.stmt, !e.policyOf.isEmpty⟩ :: load)
    | _, _ => none

/-! ## Route guards as JavaScript -/

/-- Whether a guard condition prints without parentheses. -/
def GuardExpr.isAtom : GuardExpr → Bool
  | .not _ | .and _ _ | .or _ _ | .cmp _ _ _ _ => false
  | _ => true

/-- A guard literal as JavaScript, then `acc`. -/
def guardLitInto : Val → Bytes → Bytes
  | .int i, acc => Bytes.intInto i acc
  | .text s, acc => 34 :: jsonInto s acc
  | _, acc => b!"null" ++ acc

/-- The JavaScript operator of a comparison. -/
def CmpOp.jsText : CmpOp → Bytes
  | .eq | .is => b!" === "
  | .ne | .isNot => b!" !== "
  | .lt => b!" < "
  | .le => b!" <= "
  | .gt => b!" > "
  | .ge => b!" >= "

/-- A guard condition as JavaScript over `matched.params`, constants by name,
and `intNeg` and `strCmp`, with every compound operand parenthesized, then
`acc`. -/
def GuardExpr.jsInto (names : Names) (S : Schema) : GuardExpr → Bytes → Bytes
  | .lit v, acc => guardLitInto v acc
  | .bool b, acc => (if b then b!"true" else b!"false") ++ acc
  | .param n, acc => b!"matched.params[\"" ++ jsonInto (names.text n) (93 :: acc)
  | .const i, acc => names.text ((S.consts[i]?).map (·.name) |>.getD 0) ++ acc
  | .neg e, acc => b!"intNeg(" ++ e.jsInto names S (41 :: acc)
  | .not e, acc =>
    33 :: (if e.isAtom then e.jsInto names S acc else 40 :: e.jsInto names S (41 :: acc))
  | .and a b, acc =>
    (if a.isAtom then a.jsInto names S [] else 40 :: a.jsInto names S [41]) ++ b!" && " ++
      (if b.isAtom then b.jsInto names S acc else 40 :: b.jsInto names S (41 :: acc))
  | .or a b, acc =>
    (if a.isAtom then a.jsInto names S [] else 40 :: a.jsInto names S [41]) ++ b!" || " ++
      (if b.isAtom then b.jsInto names S acc else 40 :: b.jsInto names S (41 :: acc))
  | .cmp op str a b, acc =>
    let l := if a.isAtom then a.jsInto names S [] else 40 :: a.jsInto names S [41]
    let r := if b.isAtom then b.jsInto names S [] else 40 :: b.jsInto names S [41]
    if str && (op = .lt || op = .le || op = .gt || op = .ge) then
      b!"(strCmp(" ++ l ++ b!", " ++ r ++ b!")" ++ op.jsText ++ b!"0)" ++ acc
    else l ++ op.jsText ++ r ++ acc

/-- Whether every constant a guard condition names is in the schema. -/
def GuardExpr.constsOk (n : Nat) : GuardExpr → Bool
  | .const i => decide (i < n)
  | .neg e | .not e => e.constsOk n
  | .and a b | .or a b | .cmp _ _ a b => a.constsOk n && b.constsOk n
  | _ => true

/-- One line of `checkRouteAuthGate`: the view's name, the viewer test, the
condition unless the gate is unconditional, and the redirect URL. -/
def Gate.lineInto (names : Names) (S : Schema) (view : Name) (viewer : Bytes) (g : Gate)
    (acc : Bytes) : Bytes :=
  b!"  if (matched.name === \"" ++ jsonInto (names.text view) (b!" && (" ++ viewer ++ b!")" ++
    (if g.cond = .bool true then [] else b!" && (" ++ g.cond.jsInto names S [41]) ++
    b!") return \"" ++ jsonInto g.target (59 :: acc))

/-- The lines of `checkRouteAuthGate` for a route's gates, the public gate
first, joined by newlines; empty for a route with no gate. -/
def renderRouteGuard (names : Names) (S : Schema) (r : RouteLoad) : Bytes :=
  let unauth := r.guard.unauth.map fun g => Gate.lineInto names S r.view b!"__viewer === null" g []
  let auth := r.guard.auth.map fun g => Gate.lineInto names S r.view b!"__viewer !== null" g []
  match unauth, auth with
  | some u, some a => u ++ 10 :: a
  | some u, none => u
  | none, some a => a
  | none, none => []

def Gate.constsOk (n : Nat) : Option Gate → Bool
  | some g => g.cond.constsOk n
  | none => true

/-- Whether every relational `EXISTS` of a statement checks its inner
table's read question: none of its policy booleans is labeled `plain`. -/
def StmtEntry.existsChecked (e : StmtEntry) : Bool :=
  (e.stmt.slots.zip e.labels).all fun p =>
    match p with
    | (.existsPol _ _, .plain) => false
    | _ => true

/-- Whether every statement of a load, by its index, checks the inner read
question of each relational `EXISTS`. -/
def Certificate.existsChecked (c : Certificate) (stmts : List Nat) : Bool :=
  stmts.all fun i =>
    match c.stmt? i with
    | some e => e.existsChecked
    | none => false

/-- Item 5 of the certificate check for one route: its load passes
`Route.low`, its stated reveal points are those of `revealedBy`, its gates print
to its `guardText`, every constant they name is in the schema, and every
relational `EXISTS` of its statements checks its inner table's read
question. -/
def RouteLoad.ok (c : Certificate) (r : RouteLoad) : Bool :=
  match c.load? r.stmts with
  | some load =>
    let revealed := revealedBy c.schema load
    Route.low c.schema load && revealed.subset r.reveals && r.reveals.subset revealed &&
      Bytes.eqb (renderRouteGuard c.names c.schema r) r.guardText &&
      Gate.constsOk c.schema.consts.length r.guard.unauth &&
      Gate.constsOk c.schema.consts.length r.guard.auth &&
      c.existsChecked r.stmts
  | none => false

/-- What a route's load guarantees: it passes `Route.low` (no writes, `auth`
entity and id are not `server`, and no non-policy read of `server` data), its
stated reveal points are exactly the `server` columns and tables its policy
booleans and policy statements read, on any two databases that are equal
once every other `server` column and table is erased, every request observes
the same results, its gates print to its `guardText`, the guarded load
observes the same outcome on any two such databases, and no statement of the
load has a relational `EXISTS` whose inner policy boolean is labeled
`plain`. -/
def RouteLoad.Sound (c : Certificate) (r : RouteLoad) : Prop :=
  ∃ load, c.load? r.stmts = some load
    ∧ Route.low c.schema load = true
    ∧ (revealedBy c.schema load).Sub r.reveals ∧ r.reveals.Sub (revealedBy c.schema load)
    ∧ (∀ (db₁ db₂ : DB), erase c.schema r.reveals db₁ = erase c.schema r.reveals db₂ →
        ∀ req : Request, Load.results c.schema load db₁ req = Load.results c.schema load db₂ req)
    ∧ renderRouteGuard c.names c.schema r = r.guardText
    ∧ (∀ (db₁ db₂ : DB), erase c.schema r.reveals db₁ = erase c.schema r.reveals db₂ →
        ∀ req : Request,
          Load.exec c.schema r.guard load db₁ req = Load.exec c.schema r.guard load db₂ req)
    ∧ ∀ i ∈ r.stmts, ∃ e, c.stmt? i = some e ∧ e.existsChecked = true

theorem RouteLoad.ok_sound {c : Certificate} {r : RouteLoad} (h : r.ok c = true) : r.Sound c := by
  simp only [RouteLoad.ok] at h
  split at h
  · rename_i load hload
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hlow, h1⟩, h2⟩, htext⟩, _⟩, _⟩, hex⟩ := h
    refine ⟨load, hload, hlow, Reads.sub_of_subset h1, Reads.sub_of_subset h2,
      fun _ _ heq req => confinement_of_sub hlow (Reads.sub_of_subset h1) heq req,
      (Bytes.eqb_iff_eq _ _).mp htext,
      fun _ _ heq req =>
        route_guard_confinement_of_sub r.guard hlow (Reads.sub_of_subset h1) heq req, ?_⟩
    intro i hi
    simp only [Certificate.existsChecked, List.all_eq_true] at hex
    have := hex i hi
    split at this
    · rename_i e he
      exact ⟨e, he, this⟩
    · cases this
  · cases h

/-! ## The certificate check and what it guarantees -/

/-- Whether a question's lowering is `residual`. -/
def residual (S : Schema) (R : Rules) (q : Question) : Bool :=
  match lower S R q with
  | .residual => true
  | .sql _ => false

/-- The certificate check: the schema is well-formed, the DDL text is the
rendering of the schema, every statement and JavaScript decision passes, every
question listed as decided row by row lowers to `residual`, and every route
passes. -/
def certify (c : Certificate) : Bool :=
  c.schema.wfCheck
    && Bytes.eqb (renderDDL c.names c.schema) c.ddl
    && c.stmts.all (fun chunk => chunk.all (·.ok c))
    && c.decisions.all (·.ok c)
    && c.rowByRow.all (residual c.schema c.rules)
    && c.routes.all (·.ok c)

/-- What a certificate that passes the check establishes about its program. -/
structure Guarantees (c : Certificate) : Prop where
  schemaWF : c.schema.wfCheck = true
  ddl : renderDDL c.names c.schema = c.ddl
  stmts : ∀ i e, c.stmt? i = some e → e.Sound c
  decisions : ∀ d ∈ c.decisions, d.Sound c
  rowByRow : ∀ q ∈ c.rowByRow, lower c.schema c.rules q = .residual
  routes : ∀ r ∈ c.routes, r.Sound c

/-- **Soundness of the certificate check.** -/
theorem certify_sound {c : Certificate} (h : certify c = true) : Guarantees c := by
  simp only [certify, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hwf, hddl⟩, hstmts⟩, hdec⟩, hrb⟩, hroutes⟩ := h
  refine ⟨hwf, (Bytes.eqb_iff_eq _ _).mp hddl, ?_, fun d hd => JsDecision.ok_sound (hdec d hd), ?_,
    fun r hr => RouteLoad.ok_sound (hroutes r hr)⟩
  · intro i e he
    simp only [Certificate.stmt?] at he
    have hmem : e ∈ c.stmts.getD (i / 64) [] := List.mem_of_getElem? he
    rw [List.getD_eq_getElem?_getD] at hmem
    cases hch : c.stmts[i / 64]? with
    | none => simp [hch] at hmem
    | some chunk =>
      simp only [hch, Option.getD_some] at hmem
      exact StmtEntry.ok_sound (hstmts chunk (List.mem_of_getElem? hch) e hmem)
  · intro q hq
    have := hrb q hq
    simp only [residual] at this
    split at this
    · assumption
    · cases this

/-! ## `Guarantees` is not trivially true -/

/-- A program with one entity and no policy, whose guard statement checks
nothing but is labeled as the entity's `read` question. -/
def guardCert : Certificate := {
  names := [[b!"id", b!"entity_id", b!"_scope", b!"doc", b!"ok"]]
  schema := { idCol := 0, entityIdCol := 1, scopeCol := 2,
              tables := [⟨3, .entity none, false, [], []⟩], authUser := none, consts := [] }
  ddl := []
  rules := []
  stmts := [[⟨.guard 3 0 .tt 4, [], [.question ⟨3, .read, false⟩], none, []⟩]]
  decisions := []
  routes := []
  rowByRow := [] }

/-- A database holding one row of the entity. -/
def guardDB : DB := fun t => if t = 3 then [[(0, .int 1)]] else []

/-- **Guard.** `Guarantees` is false of `guardCert`: on `guardDB` the guard
statement answers 1 for the row with id 1, and the question's meaning, with
no policy, is false. -/
theorem guarantees_not_trivial : ¬ Guarantees guardCert := by
  intro g
  have hs : LabelsSound guardCert.schema guardCert.rules [] false [Slot.guard 3 0 .tt]
      [Label.question ⟨3, .read, false⟩] := (g.stmts 0 _ rfl).labels
  obtain ⟨h, _⟩ := hs
  have hfits : Fits guardCert.schema ⟨guardDB, none, fun _ => .null, fun _ _ => false⟩ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro td htd r hr
      simp only [guardCert, List.mem_singleton] at htd
      subst htd
      simp only [guardDB, ite_true, List.mem_singleton] at hr
      subst hr
      constructor
      · intro c k hc
        simp only [Schema.colInfo, Schema.table?, guardCert, List.find?_cons, BEq.rfl,
          List.find?_nil, Option.map_none] at hc
        by_cases hc0 : c = 0
        · subst hc0
          simp [Row.col]
        · simp [hc0] at hc
      · intro c target hc
        simp only [Schema.refOf, Schema.colInfo, Schema.table?, guardCert, List.find?_cons,
          BEq.rfl, List.find?_nil, Option.map_none] at hc
        by_cases hc0 : c = 0
        · simp [hc0] at hc
        · simp [hc0] at hc
    · intro td htd
      simp only [guardCert, List.mem_singleton] at htd
      subst htd
      simp [guardDB]
    · intro td htd idx hidx
      simp only [guardCert, List.mem_singleton] at htd
      subst htd
      cases hidx
    · intro u hu
      cases hu
    · intro i d hd
      simp [guardCert] at hd
  have h' := h ⟨guardDB, none, fun _ => .null, fun _ _ => false⟩
    ⟨[.int 1], .null, [], fun _ => .null, []⟩ hfits ⟨rfl, rfl, rfl⟩
  simp [guardEval, guardDB, QEnv.benv, rowQ, getRow, meaning, tableQ, own, Rules.policy?,
    Schema.table?, guardCert, Row.col, TV.toVal] at h'

/-- **Guard (schemaWF).** `Guarantees` rejects a certificate with duplicate tables. -/
theorem guarantees_checks_schemaWF : ¬ Guarantees { guardCert with
    schema := { guardCert.schema with
      tables := [⟨3, .entity none, false, [], []⟩, ⟨3, .entity none, false, [], []⟩] }
    stmts := [] } := by
  intro g
  have h := g.schemaWF
  simp [guardCert, Schema.wfCheck, listNodup] at h

/-- **Guard (ddl).** `Guarantees` rejects a certificate whose DDL disagrees with `renderDDL`. -/
theorem guarantees_checks_ddl : ¬ Guarantees { guardCert with stmts := [] } := by
  intro g
  have h : renderDDL guardCert.names guardCert.schema = [] := g.ddl
  have hne : renderDDL guardCert.names guardCert.schema ≠ [] := by decide
  exact hne h

/-- **Guard (decisions).** `Guarantees` rejects a JavaScript decision whose label is `.plain`. -/
theorem guarantees_checks_decisions : ¬ Guarantees { guardCert with
    stmts := []
    decisions := [⟨.plain, .tt, b!"img", b!"true"⟩] } := by
  intro g
  have h := (g.decisions _ (List.mem_cons_self)).valid
  rcases h with ⟨_, h⟩ | ⟨_, _, h, _, _⟩ <;> cases h

/-- **Guard (rowByRow).** `Guarantees` rejects a `rowByRow` entry whose lowering is SQL. -/
theorem guarantees_checks_rowByRow : ¬ Guarantees { guardCert with
    stmts := []
    rowByRow := [⟨3, .read, false⟩] } := by
  intro g
  have h := g.rowByRow _ (List.mem_cons_self)
  simp [guardCert, lower, questionSql, tableSql, ownSql, Rules.policy?, Schema.table?] at h

/-- **Guard (routes).** `Guarantees` rejects a route load containing a write statement. -/
theorem guarantees_checks_routes : ¬ Guarantees { guardCert with
    stmts := [[⟨.runtime .sessionInsert, [], [], none, []⟩]]
    routes := [⟨b!"/", [0], .none, 0, ⟨none, none⟩, []⟩] } := by
  intro g
  obtain ⟨load, hload, hlow, _, _, _⟩ := g.routes _ (List.mem_cons_self)
  simp [Certificate.load?, Certificate.stmt?] at hload
  subst hload
  simp [Route.low, Stmt.loads, RuntimeStmt.readOnly, Schema.authLow, guardCert] at hlow

/-- **Guard (join).** `Guarantees` rejects a join slice whose `ORDER BY` reads source 0. -/
theorem guarantees_checks_join : ¬ Guarantees { guardCert with
    stmts := [[⟨.select {
      projs := [.col 1 0], source := some ⟨3, some (.p 1)⟩,
      joins := [⟨false, 3, .t, 0, 0, 0⟩], subj := 1, locals := [0],
      wheres := [], order := [⟨0, 0, false, false, none⟩],
      limit := none, offset := none, wire := [] },
      [], [], some ⟨⟨3, .read, false⟩, 0, 0⟩, []⟩]] } := by
  intro g
  obtain ⟨sel, hsel, hjs⟩ := (g.stmts 0 _ rfl).join _ rfl
  cases hsel
  have hord := hjs.2.1
  simp at hord

end Noon
