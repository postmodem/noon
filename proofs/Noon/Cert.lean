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
the viewer statement first, and the `server` columns and tables it is stated
to reveal. -/
structure RouteLoad where
  /-- The route's path pattern. -/
  path : Bytes
  stmts : List Nat
  reveals : Reads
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

def Select.slots (sel : Select) : List Slot :=
  sel.projs.filterMap (fun p =>
      match p with
      | .present src c subj b _ => some (.present sel src c subj b)
      | .named b _ => some (.named sel b)
      | _ => none)
    ++ sel.wheres.filterMap (fun w =>
      match w with
      | .policy b => some (.part sel b)
      | .pred _ => none)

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

/-- Whether the subject of a presence column is a row of the question's
table: the `FROM` row, or the joined row itself. -/
def Select.presentSubject (S : Schema) (sel : Select) (src subj : Nat) (q : Question) : Bool :=
  (decide (subj = 0) && sel.fromTable S q)
    || (decide (subj = src) && sel.source.isSome
        && (match src with
            | k + 1 =>
              match sel.joins[k]? with
              | some j => decide (j.tbl = S.rowTable q.table)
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
    sel.locals.isEmpty && sel.presentSubject S src subj q && check (lower S R q) b
  | .present _ _ _ _ b, .plain => decide (b = .tt)
  | .image tbl b, .question q => decide (tbl = S.rowTable q.table) && check (lower S R q) b
  | .image tbl b, .byId q => decide (tbl = q.table) && check (lowerById S R q) b
  | .viewer v b, .question q =>
    decide (S.authUser = some v.user) && decide (v.user = S.rowTable q.table)
      && checkViewer (lower S R q) b
  | _, _ => false

/-- What a labeled policy boolean guarantees, for every database satisfying
the schema, every viewer, and every bind list. -/
def Slot.Sound (S : Schema) (R : Rules) : Slot → Label → Prop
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
  | .viewer _ b, .question q =>
    ∀ (w : World), Fits S w → ∀ u, w.viewer = some u →
      (b.eval w.db { subj := u, locals := [], viewerId := u.col S.idCol, viewerRow := u,
                     consts := w.consts }).toVal
        = (TV.ofBool (meaning S R w q u)).toVal
  | _, _ => True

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
    {l : Label} (h : s.ok S R rb joined l = true) : s.Sound S R l := by
  cases l with
  | atom q k => cases s <;> exact trivial
  | join => cases s <;> exact trivial
  | plain => cases s <;> exact trivial
  | byId q =>
    cases s with
    | image tbl b =>
      simp only [Slot.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, hc⟩ := h
      intro w env hf henv hnn hpar
      obtain ⟨g, hg, he⟩ := check_sound hc
      rw [he, lowerById_sound hf hg (ρ := env.benv env.image []) (henv.agree _ _) rfl hnn hpar]
      rfl
    | _ => exact trivial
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
      simp only [Slot.ok, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨hloc, hsub⟩, hc⟩ := h
      intro w env hf henv tup htup name
      apply present_bridge hf hc henv hloc
      intro hpresent
      simp only [Select.presentSubject, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hsub
      rcases hsub with ⟨rfl, hfrom⟩ | ⟨⟨rfl, hsrc⟩, hjoin⟩
      · exact hf.wf.subjOK (Select.fromTable_mem hfrom htup)
      · cases subj with
        | zero => simp at hjoin
        | succ k =>
          simp only at hjoin
          split at hjoin
          · rename_i j hj
            simp only [decide_eq_true_eq] at hjoin
            obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsrc
            rcases Select.tuples_join hs htup hj with hnil | hmem
            · rw [hnil] at hpresent
              simp at hpresent
            · rw [hjoin] at hmem
              exact hf.wf.subjOK hmem
          · cases hjoin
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

/-! ## Join slices -/

/-- Whether a relational filter reads only source `k`. -/
def SqlPred.onlySrc (k : Nat) : SqlPred → Bool
  | .tt | .ff => true
  | .cmp src _ _ _ | .inList src _ _ | .isNull src _ _ => decide (src = k)
  | .and a b | .or a b => a.onlySrc k && b.onlySrc k

theorem SqlPred.eval_onlySrc {k : Nat} {t1 t2 : List Row} (ht : t1.getD k [] = t2.getD k [])
    (params : List Val) : ∀ {p : SqlPred}, p.onlySrc k = true → p.eval t1 params = p.eval t2 params
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .cmp src c op v, h => by
    simp only [SqlPred.onlySrc, decide_eq_true_eq] at h
    subst h
    simp only [SqlPred.eval, ht]
  | .inList src c vs, h => by
    simp only [SqlPred.onlySrc, decide_eq_true_eq] at h
    subst h
    simp only [SqlPred.eval, ht]
  | .isNull src c neg, h => by
    simp only [SqlPred.onlySrc, decide_eq_true_eq] at h
    subst h
    simp only [SqlPred.eval, ht]
  | .and a b, h => by
    simp only [SqlPred.onlySrc, Bool.and_eq_true] at h
    simp only [SqlPred.eval, SqlPred.eval_onlySrc ht params h.1, SqlPred.eval_onlySrc ht params h.2]
  | .or a b, h => by
    simp only [SqlPred.onlySrc, Bool.and_eq_true] at h
    simp only [SqlPred.eval, SqlPred.eval_onlySrc ht params h.1, SqlPred.eval_onlySrc ht params h.2]

/-- The policy parts of a `WHERE`. -/
def condsOf (ws : List WherePart) : List SqlB :=
  ws.filterMap fun w =>
    match w with
    | .policy b => some b
    | .pred _ => none

/-- Whether the relational filters of a `WHERE` hold on a row as source 1. -/
def predsHold (ws : List WherePart) (params : List Val) (t : Row) : Bool :=
  ws.all fun w =>
    match w with
    | .pred p => (p.eval [[], t] params).isTrue
    | .policy _ => true

/-- Whether a `SELECT` is the join form of a slice read filter of question
`l.q`: `FROM P JOIN T ON T.sc = P.jc` with the slice row as the subject and
the policy row as the local row, relational filters on the slice row only,
a unique index of `P` named `l.index` over columns among `jc` and
`l.viewerCol`, a policy part comparing `l.viewerCol` with the viewer id, and
policy parts that `check` accepts as the body of the question's `EXISTS`. -/
def Select.joinOK (S : Schema) (R : Rules) (sel : Select) (l : JoinLabel) : Bool :=
  match sel.source, sel.joins with
  | some src, [j] =>
    !j.left && decide (j.onSrc = 0) && decide (j.tbl = S.rowTable l.q.table)
      && decide (sel.subj = 1) && decide (sel.locals = [0])
      && sel.wheres.all (fun w =>
          match w with
          | .pred p => p.onlySrc 1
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

/-- What a join slice guarantees: the slice rows it keeps are, as a bag, the
rows of the question's table on which the question's meaning is true and the
relational filters hold. -/
def Select.JoinSound (S : Schema) (R : Rules) (sel : Select) (q : Question) : Prop :=
  ∀ (w : World) (env : QEnv), Fits S w → env.Fits S w →
    ((sel.kept w.db env).map fun tup => tup.getD 1 []).Perm
      ((w.db (S.rowTable q.table)).filter fun t =>
        meaning S R w q t && predsHold sel.wheres env.params t)

theorem evalAll_isTrue (db : DB) (ρ : BEnv) (cs : List SqlB) :
    (evalAll db ρ cs).isTrue = cs.all fun c => (c.eval db ρ).isTrue := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalAll, List.foldr_cons, List.all_cons, TV.isTrue_and] at ih ⊢
    rw [ih]

/-- The slice rows a `SELECT` with one inner join on its `FROM` table keeps. -/
theorem kept_join_shape {db : DB} {env : QEnv} {sel : Select} {src : Source} {j : Join}
    (hsrc : sel.source = some src) (hj : sel.joins = [j]) (hleft : j.left = false)
    (hon : j.onSrc = 0) :
    (sel.kept db env).map (fun tup => tup.getD 1 [])
      = (db src.tbl).flatMap fun p => (db j.tbl).filter fun t =>
          (Val.eq3 (t.col j.col) (p.col j.onCol)).isTrue
            && sel.wheres.all (·.holds db env sel [p, t]) := by
  have htup : sel.tuples db = (db src.tbl).flatMap fun p =>
      ((db j.tbl).filter fun r => (Val.eq3 (r.col j.col) (p.col j.onCol)).isTrue).map
        fun r => [p, r] := by
    simp only [Select.tuples, hsrc, hj, List.foldl_cons, List.foldl_nil, joinStep, hleft, hon,
      Bool.false_and, Bool.false_eq_true, ite_false, List.flatMap_map]
    rfl
  simp only [Select.kept, htup, List.filter_flatMap, List.map_flatMap]
  apply flatMap_congr_mem
  intro p _
  rw [List.filter_map, List.map_map, List.filter_filter]
  have hid : ((fun tup : List Row => tup.getD 1 []) ∘ fun r => [p, r]) = id := by
    funext r
    rfl
  rw [hid, List.map_id]
  apply List.filter_congr
  intro t _
  simp only [Function.comp, Bool.and_comm]

theorem wheres_join_holds {db : DB} {env : QEnv} {sel : Select} (hsubj : sel.subj = 1)
    (hloc : sel.locals = [0]) (p t : Row) :
    ∀ (ws : List WherePart),
      ws.all (fun w =>
          match w with
          | .pred p => p.onlySrc 1
          | .policy _ => true) = true →
      ws.all (·.holds db env sel [p, t])
        = ((evalAll db (env.benv t [p]) (condsOf ws)).isTrue && predsHold ws env.params t)
  | [], _ => rfl
  | .pred pr :: ws, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := wheres_join_holds (db := db) (env := env) hsubj hloc p t ws h.2
    have hp : pr.eval [p, t] env.params = pr.eval [[], t] env.params :=
      SqlPred.eval_onlySrc (t1 := [p, t]) (t2 := [[], t]) (k := 1) rfl env.params h.1
    simp only [List.all_cons, WherePart.holds, condsOf, List.filterMap_cons, predsHold, hp] at ih ⊢
    rw [ih, Bool.and_left_comm]
  | .policy b :: ws, h => by
    simp only [List.all_cons, Bool.true_and] at h
    have ih := wheres_join_holds (db := db) (env := env) hsubj hloc p t ws h
    have hb : sel.benv env sel.subj [p, t] = env.benv t [p] := by
      simp [Select.benv, hsubj, hloc]
    simp only [List.all_cons, WherePart.holds, condsOf, List.filterMap_cons, predsHold, hb,
      evalAll, List.foldr_cons, TV.isTrue_and, Bool.true_and] at ih ⊢
    rw [ih, Bool.and_assoc]

theorem Select.joinOK_sound {S : Schema} {R : Rules} {sel : Select} {l : JoinLabel}
    (h : sel.joinOK S R l = true) : sel.JoinSound S R l.q := by
  simp only [Select.joinOK] at h
  split at h
  · rename_i src j hsrc hj
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hleft, hon⟩, htbl⟩, hsubj⟩, hloc⟩, hpreds⟩, hpin⟩, hidx⟩, hc⟩ := h
    intro w env hf henv
    cases htd : S.table? src.tbl with
    | none => simp [htd] at hidx
    | some td =>
      simp only [htd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hidx
      obtain ⟨idx, hidxm, ⟨_, huniq⟩, hcols⟩ := hidx
      have hperm := join_slice hf.wf (env := env) (T := j.tbl) (sc := j.col) htd hidxm huniq
        hcols hpin
      rw [kept_join_shape hsrc hj hleft hon]
      have h1 : ((w.db src.tbl).flatMap fun p => (w.db j.tbl).filter fun t =>
            (Val.eq3 (t.col j.col) (p.col j.onCol)).isTrue
              && sel.wheres.all (·.holds w.db env sel [p, t]))
          = (joinSelect w.db env src.tbl j.tbl j.onCol j.col
              (andList (condsOf sel.wheres))).filter (predsHold sel.wheres env.params) := by
        simp only [joinSelect, List.filter_flatMap, List.filter_filter]
        apply flatMap_congr_mem
        intro p _
        apply List.filter_congr
        intro t _
        rw [wheres_join_holds hsubj hloc p t sel.wheres hpreds, andList_eval]
        cases (Val.eq3 (t.col j.col) (p.col j.onCol)).isTrue <;>
          cases (evalAll w.db (env.benv t [p]) (condsOf sel.wheres)).isTrue <;>
          cases predsHold sel.wheres env.params t <;> rfl
      have h2 : (existsSelect w.db env src.tbl j.tbl j.onCol j.col
            (andList (condsOf sel.wheres))).filter (predsHold sel.wheres env.params)
          = (w.db (S.rowTable l.q.table)).filter fun t =>
              meaning S R w l.q t && predsHold sel.wheres env.params t := by
        simp only [existsSelect, List.filter_filter]
        rw [htbl]
        apply List.filter_congr
        intro t ht
        rw [emitted_sound hf hc (hf.wf.subjOK ht) (henv.agree _ _) rfl rfl, TV.isTrue_ofBool,
          Bool.and_comm]
      rw [h1, ← h2]
      exact hperm.filter _
  · cases h

/-! ## Statement entries -/

/-- Whether each policy boolean is what its label says, one label per
boolean. -/
def labelsOK (S : Schema) (R : Rules) (rb : List Question) (joined : Bool) :
    List Slot → List Label → Bool
  | [], [] => true
  | s :: ss, l :: ls => s.ok S R rb joined l && labelsOK S R rb joined ss ls
  | _, _ => false

def LabelsSound (S : Schema) (R : Rules) : List Slot → List Label → Prop
  | [], [] => True
  | s :: ss, l :: ls => s.Sound S R l ∧ LabelsSound S R ss ls
  | _, _ => False

theorem labelsOK_sound {S : Schema} {R : Rules} {rb : List Question} {joined : Bool} :
    ∀ (ss : List Slot) (ls : List Label), labelsOK S R rb joined ss ls = true →
      LabelsSound S R ss ls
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
  decide (render c.names e.stmt = e.text)
    && e.stmt.typed c.schema
    && labelsOK c.schema c.rules c.rowByRow e.join.isSome e.stmt.slots e.labels
    && e.joinOK c.schema c.rules
    && e.policyOf.all c.rowByRow.contains

structure StmtEntry.Sound (c : Certificate) (e : StmtEntry) : Prop where
  text : render c.names e.stmt = e.text
  typed : e.stmt.typed c.schema = true
  labels : LabelsSound c.schema c.rules e.stmt.slots e.labels
  join : ∀ l, e.join = some l →
    ∃ sel, e.stmt = .select sel ∧ sel.JoinSound c.schema c.rules l.q
  policyOf : ∀ q ∈ e.policyOf, q ∈ c.rowByRow

theorem StmtEntry.ok_sound {c : Certificate} {e : StmtEntry} (h : e.ok c = true) : e.Sound c := by
  simp only [StmtEntry.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨htext, htyped⟩, hlabels⟩, hjoin⟩, hpol⟩ := h
  refine ⟨htext, htyped, labelsOK_sound _ _ hlabels, ?_, hpol⟩
  intro l hl
  simp only [StmtEntry.joinOK, hl] at hjoin
  split at hjoin
  · rename_i sel hsel
    exact ⟨sel, hsel, Select.joinOK_sound hjoin⟩
  · cases hjoin

/-! ## JavaScript decisions -/

/-- Whether a JavaScript decision passes: its text is the rendering of its
term, and the term is the JavaScript form of its question's lowering, or
the decision is an atom of a question decided row by row. -/
def JsDecision.ok (c : Certificate) (d : JsDecision) : Bool :=
  decide (renderJs c.names c.schema d.img d.term = some d.text)
    && (match d.label with
        | .question q =>
          checkJs c.schema (c.schema.rowTable q.table) (lower c.schema c.rules q) d.term
        | .atom q _ => c.rowByRow.contains q
        | _ => false)

structure JsDecision.Sound (c : Certificate) (d : JsDecision) : Prop where
  text : renderJs c.names c.schema d.img d.term = some d.text
  decides : ∀ q, d.label = .question q →
    ∀ (w : World) (row : Row) (e : JsEnv) (ρ : BEnv), Fits c.schema w →
      c.schema.SubjOK w.db q row → Agree c.schema w ρ → ρ.subj = row → ρ.locals = [] →
      JsRel c.schema (c.schema.rowTable q.table) e ρ →
      d.term.evalJs e = meaning c.schema c.rules w q row

theorem JsDecision.ok_sound {c : Certificate} {d : JsDecision} (h : d.ok c = true) :
    d.Sound c := by
  simp only [JsDecision.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro q hq w row e ρ hf hrow hag hsubj hloc hrel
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

/-- Item 5 of the certificate check for one route: its load passes
`Route.low`, and its stated reveal points are those of `revealedBy`. -/
def RouteLoad.ok (c : Certificate) (r : RouteLoad) : Bool :=
  match c.load? r.stmts with
  | some load =>
    let revealed := revealedBy c.schema load
    Route.low c.schema load && revealed.subset r.reveals && r.reveals.subset revealed
  | none => false

/-- What a route's load guarantees: its stated reveal points are exactly the
`server` columns and tables its policy booleans and policy statements read,
and on any two databases that are equal once every other `server` column
and table is erased, every request observes the same results. -/
def RouteLoad.Sound (c : Certificate) (r : RouteLoad) : Prop :=
  ∃ load, c.load? r.stmts = some load
    ∧ (revealedBy c.schema load).Sub r.reveals ∧ r.reveals.Sub (revealedBy c.schema load)
    ∧ ∀ (db₁ db₂ : DB), erase c.schema r.reveals db₁ = erase c.schema r.reveals db₂ →
        ∀ req : Request, Load.results c.schema load db₁ req = Load.results c.schema load db₂ req

theorem RouteLoad.ok_sound {c : Certificate} {r : RouteLoad} (h : r.ok c = true) : r.Sound c := by
  simp only [RouteLoad.ok] at h
  split at h
  · rename_i load hload
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hlow, h1⟩, h2⟩ := h
    exact ⟨load, hload, Reads.sub_of_subset h1, Reads.sub_of_subset h2,
      fun _ _ heq req => confinement_of_sub hlow (Reads.sub_of_subset h1) heq req⟩
  · cases h

/-! ## The certificate check and what it guarantees -/

/-- Whether a question's lowering is `residual`. -/
def residual (S : Schema) (R : Rules) (q : Question) : Bool :=
  match lower S R q with
  | .residual => true
  | .sql _ => false

/-- The certificate check: the DDL text is the rendering of the schema,
every statement and JavaScript decision passes, every question listed as
decided row by row lowers to `residual`, and every route passes. -/
def certify (c : Certificate) : Bool :=
  decide (renderDDL c.names c.schema = c.ddl)
    && c.stmts.all (fun chunk => chunk.all (·.ok c))
    && c.decisions.all (·.ok c)
    && c.rowByRow.all (residual c.schema c.rules)
    && c.routes.all (·.ok c)

/-- What a certificate that passes the check establishes about its program. -/
structure Guarantees (c : Certificate) : Prop where
  ddl : renderDDL c.names c.schema = c.ddl
  stmts : ∀ i e, c.stmt? i = some e → e.Sound c
  decisions : ∀ d ∈ c.decisions, d.Sound c
  rowByRow : ∀ q ∈ c.rowByRow, lower c.schema c.rules q = .residual
  routes : ∀ r ∈ c.routes, r.Sound c

/-- **Soundness of the certificate check.** -/
theorem certify_sound {c : Certificate} (h : certify c = true) : Guarantees c := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hddl, hstmts⟩, hdec⟩, hrb⟩, hroutes⟩ := h
  refine ⟨hddl, ?_, fun d hd => JsDecision.ok_sound (hdec d hd), ?_,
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
  have hs : LabelsSound guardCert.schema guardCert.rules [Slot.guard 3 0 .tt]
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

end Noon
