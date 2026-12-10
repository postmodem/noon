import Noon.LowerSound

/-
Route loads and confinement. A route load runs statements of the statement
table and sends their wire-projected results to the client. `erase` hides the
`server` data a load is not stated to reveal; the confinement theorem says
that a load whose statements pass the syntactic check `Route.low` returns the
same wire-projected results on any two databases that agree after erasure.
-/
namespace Noon

/-! ## Server data and erasure -/

/-- Whether a column is `server` data: a `server` column, or any column of a
`server` entity or component. -/
def Schema.serverCol (S : Schema) (t : Table) (c : Col) : Bool :=
  match S.table? t with
  | some td => td.server || td.cols.any (fun col => col.name == c && col.server)
  | none => false

/-- Whether a table is a `server` entity or component. -/
def Schema.serverTable (S : Schema) (t : Table) : Bool :=
  match S.table? t with
  | some td => td.server
  | none => false

/-- Whether a column stays visible when everything `server` outside `R` is
erased. An entry of `R` naming a table covers its columns. -/
def Reads.showsCol (S : Schema) (R : Reads) (t : Table) (c : Col) : Bool :=
  !S.serverCol t c || R.cols.contains (t, c) || R.tables.contains t

def Reads.showsTable (S : Schema) (R : Reads) (t : Table) : Bool :=
  !S.serverTable t || R.tables.contains t

def eraseRow (S : Schema) (R : Reads) (t : Table) (r : Row) : Row :=
  r.map fun p => if R.showsCol S t p.1 then p else (p.1, .null)

/-- The database with every `server` column outside `R` replaced by `NULL`
and every `server` table outside `R` emptied. -/
def erase (S : Schema) (R : Reads) (db : DB) : DB := fun t =>
  if R.showsTable S t then (db t).map (eraseRow S R t) else []

theorem eraseRow_col (S : Schema) (R : Reads) (t : Table) (r : Row) (c : Col) :
    (eraseRow S R t r).col c = if R.showsCol S t c then r.col c else .null := by
  induction r with
  | nil => simp [eraseRow, Row.col]
  | cons p r ih =>
    simp only [eraseRow, List.map_cons, Row.col] at ih ⊢
    by_cases hpc : p.1 = c
    · subst hpc
      by_cases hs : R.showsCol S t p.1 = true
      · simp [hs]
      · simp [hs]
    · have h1 : (p.1 == c) = false := by simpa using hpc
      have h2 : ((if R.showsCol S t p.1 = true then p else (p.1, Val.null)).1 == c) = false := by
        split <;> simpa using hpc
      simp only [List.find?_cons, h1, h2]
      exact ih

/-- Two rows of table `t` agree on every column that stays visible. -/
def RowSim (S : Schema) (R : Reads) (t : Table) (r r' : Row) : Prop :=
  ∀ c, R.showsCol S t c = true → r'.col c = r.col c

theorem RowSim.erase (S : Schema) (R : Reads) (t : Table) (r : Row) :
    RowSim S R t r (eraseRow S R t r) := by
  intro c hc
  rw [eraseRow_col, hc]
  rfl

theorem RowSim.refl (S : Schema) (R : Reads) (t : Table) (r : Row) : RowSim S R t r r :=
  fun _ _ => rfl

/-- A tuple with each row erased as a row of its source's table. -/
def eraseTup (S : Schema) (R : Reads) : List Table → List Row → List Row
  | t :: ts, r :: rs => eraseRow S R t r :: eraseTup S R ts rs
  | _, rs => rs

theorem eraseTup_length (S : Schema) (R : Reads) :
    ∀ (ts : List Table) (tup : List Row), (eraseTup S R ts tup).length = tup.length
  | [], _ => by simp [eraseTup]
  | _ :: _, [] => by simp [eraseTup]
  | t :: ts, r :: rs => by simp [eraseTup, eraseTup_length S R ts rs]

theorem eraseTup_sim (S : Schema) (R : Reads) :
    ∀ (ts : List Table) (tup : List Row) (k : Nat) (t : Table), ts[k]? = some t →
      RowSim S R t (tup.getD k []) ((eraseTup S R ts tup).getD k [])
  | [], _, k, t, h => by simp at h
  | t0 :: ts, [], k, t, _ => by
    simp only [eraseTup, List.getD_eq_getElem?_getD, List.getElem?_nil]
    exact RowSim.refl S R t _
  | t0 :: ts, r :: rs, 0, t, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa [eraseTup] using RowSim.erase S R t0 r
  | t0 :: ts, r :: rs, k + 1, t, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [eraseTup] using eraseTup_sim S R ts rs k t h

theorem eraseTup_append (S : Schema) (R : Reads) :
    ∀ (ts : List Table) (tup : List Row) (r : Row),
      eraseTup S R ts (tup ++ [r]) = eraseTup S R ts tup ++
        [match ts[tup.length]? with
         | some t => eraseRow S R t r
         | none => r]
  | [], tup, r => by simp [eraseTup]
  | t :: ts, [], r => by simp [eraseTup]
  | t :: ts, r0 :: rs, r => by
    simp only [List.cons_append, eraseTup, List.length_cons, List.getElem?_cons_succ]
    rw [eraseTup_append S R ts rs r]

/-! ## Evaluation sees only what it reads -/

def Reads.shown (S : Schema) (R : Reads) (rd : Reads) : Bool :=
  rd.cols.all (fun p => R.showsCol S p.1 p.2) && rd.tables.all (fun t => R.showsTable S t)

theorem Reads.shown_append {S : Schema} {R : Reads} {a b : Reads} :
    R.shown S (a ++ b) = (R.shown S a && R.shown S b) := by
  show R.shown S (Reads.append a b) = _
  simp only [Reads.shown, Reads.append, List.all_append]
  cases (a.cols.all fun p => R.showsCol S p.1 p.2) <;>
    cases (b.cols.all fun p => R.showsCol S p.1 p.2) <;>
    cases (a.tables.all fun t => R.showsTable S t) <;> simp

/-- Two viewer rows agree on every column of the `auth` entity that stays
visible. -/
def ViewerRowSim (S : Schema) (R : Reads) (r r' : Row) : Prop :=
  match S.authUser with
  | some u => RowSim S R u r r'
  | none => r' = r

/-- Two environments of a policy boolean agree on what stays visible. -/
structure Sim (S : Schema) (R : Reads) (cx : TCtx) (ρ ρ' : BEnv) : Prop where
  subj : RowSim S R cx.subj ρ.subj ρ'.subj
  len : ρ.locals.length = cx.locals.length
  len' : ρ'.locals.length = cx.locals.length
  locals : ∀ k t, cx.locals[k]? = some t →
    RowSim S R t (ρ.locals.getD k []) (ρ'.locals.getD k [])
  viewerId : ρ'.viewerId = ρ.viewerId
  viewerRow : ViewerRowSim S R ρ.viewerRow ρ'.viewerRow
  consts : ρ'.consts = ρ.consts

theorem Sim.push {S : Schema} {R : Reads} {cx : TCtx} {ρ ρ' : BEnv} (h : Sim S R cx ρ ρ')
    (t : Table) {r r' : Row} (hr : RowSim S R t r r') :
    Sim S R { cx with locals := cx.locals ++ [t] } (ρ.push r) (ρ'.push r') := by
  refine ⟨h.subj, by simp [BEnv.push, h.len], by simp [BEnv.push, h.len'], ?_, h.viewerId,
    h.viewerRow, h.consts⟩
  intro k t' hk
  by_cases hlt : k < cx.locals.length
  · rw [List.getElem?_append_left hlt] at hk
    have h1 : (ρ.push r).locals.getD k [] = ρ.locals.getD k [] := by
      simp [BEnv.push, List.getD_eq_getElem?_getD, List.getElem?_append_left (h.len ▸ hlt)]
    have h2 : (ρ'.push r').locals.getD k [] = ρ'.locals.getD k [] := by
      simp [BEnv.push, List.getD_eq_getElem?_getD, List.getElem?_append_left (h.len' ▸ hlt)]
    rw [h1, h2]
    exact h.locals k t' hk
  · have hkeq : k = cx.locals.length := by
      have : k < (cx.locals ++ [t]).length := (List.getElem?_eq_some_iff.mp hk).1
      simp at this
      omega
    subst hkeq
    simp at hk
    subst hk
    have h1 : (ρ.push r).locals.getD cx.locals.length [] = r := by
      rw [← h.len]
      exact BEnv.push_last ρ r
    have h2 : (ρ'.push r').locals.getD cx.locals.length [] = r' := by
      rw [← h.len']
      exact BEnv.push_last ρ' r'
    rw [h1, h2]
    exact hr

theorem Term.eval_sim {S : Schema} {R : Reads} {cx : TCtx} {ρ ρ' : BEnv} (h : Sim S R cx ρ ρ')
    {t : Term} (hs : (t.reads S cx).all (fun p => R.showsCol S p.1 p.2) = true) :
    t.eval ρ' = t.eval ρ := by
  cases t with
  | subj c =>
    simp only [Term.reads, List.all_cons, List.all_nil, Bool.and_true] at hs
    exact h.subj c hs
  | loc k c =>
    simp only [Term.reads] at hs
    cases hk : cx.locals[k]? with
    | some t =>
      simp only [hk, List.all_cons, List.all_nil, Bool.and_true] at hs
      exact h.locals k t hk c hs
    | none =>
      have hge : cx.locals.length ≤ k := by
        rcases Nat.lt_or_ge k cx.locals.length with hlt | hge
        · have := List.getElem?_eq_getElem hlt
          rw [hk] at this
          cases this
        · exact hge
      have h1 : ρ.locals.getD k [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len]; exact hge)]
      have h2 : ρ'.locals.getD k [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len']; exact hge)]
      show (ρ'.locals.getD k []).col c = (ρ.locals.getD k []).col c
      rw [h1, h2]
  | viewer => simp [Term.eval, h.viewerId]
  | viewerCol c =>
    have hv := h.viewerRow
    simp only [Term.reads] at hs
    simp only [ViewerRowSim] at hv
    cases ha : S.authUser with
    | some u =>
      simp only [ha, List.all_cons, List.all_nil, Bool.and_true] at hs hv
      exact hv c hs
    | none =>
      simp only [ha] at hv
      simp [Term.eval, hv]
  | lit x => rfl
  | const i => simp [Term.eval, h.consts]

/-- A policy boolean evaluates the same on the erased database when
everything it reads stays visible. -/
theorem SqlB.eval_erase {S : Schema} {R : Reads} (db : DB) :
    ∀ (b : SqlB) {cx : TCtx} {ρ ρ' : BEnv}, Sim S R cx ρ ρ' → R.shown S (b.reads S cx) = true →
      b.eval (erase S R db) ρ' = b.eval db ρ := by
  intro b
  induction b with
  | tt => intro cx ρ ρ' _ _; rfl
  | ff => intro cx ρ ρ' _ _; rfl
  | cmp a op b =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads, Reads.shown, List.all_append, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hs
    simp [Term.eval_sim h hs.1, Term.eval_sim h hs.2]
  | inList a xs =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads, Reads.shown, List.all_append, List.all_nil, Bool.and_true,
      Bool.and_eq_true, List.all_flatMap] at hs
    have hxs : xs.map (·.eval ρ') = xs.map (·.eval ρ) := by
      apply List.map_congr_left
      intro x hx
      exact Term.eval_sim h (List.all_eq_true.mp hs.2 x hx)
    simp [Term.eval_sim h hs.1, hxs]
  | truthy a =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads, Reads.shown, List.all_nil, Bool.and_true] at hs
    simp [Term.eval_sim h hs]
  | isNull a neg =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads, Reads.shown, List.all_nil, Bool.and_true] at hs
    simp [Term.eval_sim h hs]
  | exist t c ih =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads] at hs
    rw [Reads.shown_append, Bool.and_eq_true] at hs
    obtain ⟨ht, hc⟩ := hs
    simp only [Reads.shown, List.all_nil, List.all_cons, Bool.and_true, Bool.true_and] at ht
    simp only [SqlB.eval_exist, erase, ht, ite_true, List.any_map]
    congr 1
    apply any_congr_mem
    intro r _
    simp only [Function.comp]
    rw [ih (h.push t (RowSim.erase S R t r)) hc]
  | viewerPresent => intro cx ρ ρ' h _; simp [h.viewerId]
  | and a b iha ihb =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads] at hs
    rw [Reads.shown_append, Bool.and_eq_true] at hs
    simp [iha h hs.1, ihb h hs.2]
  | or a b iha ihb =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads] at hs
    rw [Reads.shown_append, Bool.and_eq_true] at hs
    simp [iha h hs.1, ihb h hs.2]
  | not a iha =>
    intro cx ρ ρ' h hs
    simp only [SqlB.reads] at hs
    simp [iha h hs]

/-! ## Tuples of a `SELECT` under erasure -/

abbrev colsShown (S : Schema) (R : Reads) (cols : List (Table × Col)) : Bool :=
  cols.all (fun p => R.showsCol S p.1 p.2)

theorem eraseTup_none (S : Schema) (R : Reads) :
    ∀ (ts : List Table) (tup : List Row) (k : Nat), ts[k]? = none →
      (eraseTup S R ts tup).getD k [] = tup.getD k []
  | [], _, _, _ => by simp [eraseTup]
  | _ :: _, [], _, _ => by simp [eraseTup]
  | t0 :: ts, r :: rs, 0, h => by simp at h
  | t0 :: ts, r :: rs, k + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [eraseTup] using eraseTup_none S R ts rs k h

/-- A visible column of a source reads the same in the erased tuple. -/
theorem eraseTup_col (S : Schema) (R : Reads) (ts : List Table) (tup : List Row) (k : Nat)
    (c : Col) (h : colsShown S R (srcCol ts k c) = true) :
    ((eraseTup S R ts tup).getD k []).col c = (tup.getD k []).col c := by
  cases hk : ts[k]? with
  | some t =>
    simp only [colsShown, srcCol, hk, List.all_cons, List.all_nil, Bool.and_true] at h
    exact eraseTup_sim S R ts tup k t hk c h
  | none => rw [eraseTup_none S R ts tup k hk]

/-- Two statement environments agree on what stays visible. -/
structure EnvSim (S : Schema) (R : Reads) (env env' : QEnv) : Prop where
  params : env'.params = env.params
  viewerId : env'.viewerId = env.viewerId
  consts : env'.consts = env.consts
  image : env'.image = env.image
  viewerRow : ViewerRowSim S R env.viewerRow env'.viewerRow

/-- A tuple with one more row, erased as a row of one more table. -/
theorem eraseTup_snoc (S : Schema) (R : Reads) :
    ∀ (ts : List Table) (tup : List Row) (t : Table) (r : Row), tup.length = ts.length →
      eraseTup S R (ts ++ [t]) (tup ++ [r]) = eraseTup S R ts tup ++ [eraseRow S R t r]
  | [], [], _, _, _ => by simp [eraseTup]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | t0 :: ts, r0 :: rs, t, r, h => by
    simp only [List.cons_append, eraseTup, List.cons.injEq, true_and]
    exact eraseTup_snoc S R ts rs t r (by simpa using h)

/-- A relational filter evaluates the same on the erased database and tuple,
when the columns it reads, the tables of its subqueries, and what the policy
booleans of its relational `EXISTS` read stay visible. -/
theorem SqlPredicate.eval_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') :
    ∀ (p : SqlPredicate) (ts : List Table) (tup : List Row), tup.length = ts.length →
      colsShown S R (p.cols ts) = true →
      p.subTables.all (fun t => R.showsTable S t) = true →
      R.shown S (p.policyReads S) = true →
      p.eval (erase S R db) env' (eraseTup S R ts tup) = p.eval db env tup := by
  intro p
  induction p with
  | tt => intro _ _ _ _ _ _; rfl
  | ff => intro _ _ _ _ _ _; rfl
  | cmp src c op v =>
    intro ts tup _ h _ _
    simp only [SqlPredicate.eval]
    rw [eraseTup_col S R ts tup src c h, he.params]
  | inList src c vs =>
    intro ts tup _ h _ _
    simp only [SqlPredicate.eval]
    rw [eraseTup_col S R ts tup src c h, he.params]
  | isNull src c neg =>
    intro ts tup _ h _ _
    simp only [SqlPredicate.eval]
    rw [eraseTup_col S R ts tup src c h]
  | inSelect src c tbl key p ih =>
    intro ts tup _ h ht hpo
    simp only [colsShown, SqlPredicate.cols, List.all_append, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hout, hkey, hin⟩ := h
    simp only [SqlPredicate.subTables, List.all_cons, Bool.and_eq_true] at ht
    simp only [SqlPredicate.policyReads] at hpo
    have hrow : ∀ r, p.eval (erase S R db) env' [eraseRow S R tbl r] = p.eval db env [r] :=
      fun r => by simpa [eraseTup] using ih [tbl] [r] rfl hin ht.2 hpo
    have hrows : ((erase S R db tbl).filter fun r => (p.eval (erase S R db) env' [r]).isTrue).map
          (·.col key)
        = ((db tbl).filter fun r => (p.eval db env [r]).isTrue).map (·.col key) := by
      simp only [erase, ht.1, ite_true, List.filter_map, List.map_map]
      have hfil : ((fun r => (p.eval (erase S R db) env' [r]).isTrue) ∘ eraseRow S R tbl)
          = fun r => (p.eval db env [r]).isTrue := by
        funext r
        simp only [Function.comp, hrow]
      rw [hfil]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp, eraseRow_col]
      rw [ite_eq_left hkey]
    simp only [SqlPredicate.eval]
    rw [hrows, eraseTup_col S R ts tup src c hout]
  | and a b iha ihb =>
    intro ts tup hlen h ht hpo
    simp only [colsShown, SqlPredicate.cols, List.all_append, Bool.and_eq_true] at h
    simp only [SqlPredicate.subTables, List.all_append, Bool.and_eq_true] at ht
    simp only [SqlPredicate.policyReads] at hpo
    rw [Reads.shown_append, Bool.and_eq_true] at hpo
    simp [SqlPredicate.eval, iha ts tup hlen h.1 ht.1 hpo.1, ihb ts tup hlen h.2 ht.2 hpo.2]
  | or a b iha ihb =>
    intro ts tup hlen h ht hpo
    simp only [colsShown, SqlPredicate.cols, List.all_append, Bool.and_eq_true] at h
    simp only [SqlPredicate.subTables, List.all_append, Bool.and_eq_true] at ht
    simp only [SqlPredicate.policyReads] at hpo
    rw [Reads.shown_append, Bool.and_eq_true] at hpo
    simp [SqlPredicate.eval, iha ts tup hlen h.1 ht.1 hpo.1, ihb ts tup hlen h.2 ht.2 hpo.2]
  | cmpCol s1 c1 op s2 c2 =>
    intro ts tup _ h _ _
    simp only [colsShown, SqlPredicate.cols, List.all_append, Bool.and_eq_true] at h
    simp only [SqlPredicate.eval]
    rw [eraseTup_col S R ts tup s1 c1 h.1, eraseTup_col S R ts tup s2 c2 h.2]
  | «exists» tbl p pol neg ih =>
    intro ts tup hlen h ht hpo
    simp only [SqlPredicate.cols] at h
    simp only [SqlPredicate.subTables, List.all_cons, Bool.and_eq_true] at ht
    simp only [SqlPredicate.policyReads] at hpo
    rw [Reads.shown_append, Bool.and_eq_true] at hpo
    rw [SqlPredicate.eval_exists, SqlPredicate.eval_exists]
    simp only [erase, ht.1, ite_true, List.any_map]
    congr 2
    apply any_congr_mem
    intro r _
    simp only [Function.comp]
    have hsim : Sim S R ⟨tbl, []⟩ (env.benv r []) (env'.benv (eraseRow S R tbl r) []) :=
      ⟨RowSim.erase S R tbl r, rfl, rfl, fun k t hk => by simp at hk, he.viewerId,
        he.viewerRow, he.consts⟩
    rw [← eraseTup_snoc S R ts tup tbl r hlen,
      ih (ts ++ [tbl]) (tup ++ [r]) (by simp [hlen]) h ht.2 hpo.1,
      SqlB.eval_erase db pol hsim hpo.2]

@[simp] theorem eraseRow_nil (S : Schema) (R : Reads) (t : Table) : eraseRow S R t [] = [] := rfl

/-- What a join needs visible: its table, its own column, and the column it
joins on. -/
def Join.shown (S : Schema) (R : Reads) (ts : List Table) (j : Join) : Bool :=
  R.showsTable S j.tbl && R.showsCol S j.tbl j.col && colsShown S R (srcCol ts j.onSrc j.onCol)

theorem flatMap_congr_mem {α β} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem joinStep_erase {S : Schema} {R : Reads} {db : DB} {ts : List Table} {j : Join}
    (hj : j.shown S R ts = true) {n : Nat} (hts : ts[n]? = some j.tbl)
    {tups : List (List Row)} (hlen : ∀ tup ∈ tups, tup.length = n) :
    joinStep (erase S R db) j (tups.map (eraseTup S R ts))
      = (joinStep db j tups).map (eraseTup S R ts) := by
  simp only [Join.shown, Bool.and_eq_true] at hj
  obtain ⟨⟨htbl, hcol⟩, hon⟩ := hj
  simp only [joinStep, List.flatMap_map, List.map_flatMap]
  apply flatMap_congr_mem
  intro tup htup
  have hn := hlen tup htup
  have hms : ((erase S R db j.tbl).filter fun r =>
        (Val.eq3 (r.col j.col) (((eraseTup S R ts tup).getD j.onSrc []).col j.onCol)).isTrue)
      = ((db j.tbl).filter fun r =>
        (Val.eq3 (r.col j.col) ((tup.getD j.onSrc []).col j.onCol)).isTrue).map
          (eraseRow S R j.tbl) := by
    simp only [erase, htbl, ite_true, List.filter_map]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [Function.comp]
    rw [eraseRow_col, hcol, eraseTup_col S R ts tup j.onSrc j.onCol hon]
    rfl
  have happ : ∀ r : Row, eraseTup S R ts (tup ++ [r]) = eraseTup S R ts tup ++
      [eraseRow S R j.tbl r] := by
    intro r
    rw [eraseTup_append, hn, hts]
  rw [hms]
  by_cases hmiss : (j.left && ((db j.tbl).filter fun r =>
      (Val.eq3 (r.col j.col) ((tup.getD j.onSrc []).col j.onCol)).isTrue).isEmpty) = true
  · have hmiss' : (j.left && (((db j.tbl).filter fun r =>
        (Val.eq3 (r.col j.col) ((tup.getD j.onSrc []).col j.onCol)).isTrue).map
          (eraseRow S R j.tbl)).isEmpty) = true := by simpa using hmiss
    rw [ite_eq_left hmiss, ite_eq_left hmiss']
    simp [happ]
  · have hmiss' : ¬ (j.left && (((db j.tbl).filter fun r =>
        (Val.eq3 (r.col j.col) ((tup.getD j.onSrc []).col j.onCol)).isTrue).map
          (eraseRow S R j.tbl)).isEmpty) = true := by simpa using hmiss
    rw [ite_eq_right hmiss, ite_eq_right hmiss']
    simp [happ]

theorem joinStep_length {db : DB} {j : Join} {n : Nat} {tups : List (List Row)}
    (hlen : ∀ tup ∈ tups, tup.length = n) : ∀ tup ∈ joinStep db j tups, tup.length = n + 1 := by
  intro tup htup
  simp only [joinStep, List.mem_flatMap] at htup
  obtain ⟨t0, ht0, hin⟩ := htup
  have := hlen t0 ht0
  split at hin
  · simp only [List.mem_singleton] at hin
    simp [hin, this]
  · simp only [List.mem_map] at hin
    obtain ⟨x, _, rfl⟩ := hin
    simp [this]

theorem foldl_joins_length {db : DB} :
    ∀ (js : List Join) (n : Nat) (tups : List (List Row)), (∀ tup ∈ tups, tup.length = n) →
      ∀ tup ∈ js.foldl (fun tups j => joinStep db j tups) tups, tup.length = n + js.length
  | [], n, tups, h => by simpa using h
  | j :: js, n, tups, h => by
    intro tup htup
    simp only [List.foldl_cons] at htup
    have := foldl_joins_length js (n + 1) (joinStep db j tups) (joinStep_length h) tup htup
    simp only [List.length_cons]
    omega

/-- A tuple of a `SELECT` has one row per source. -/
theorem Select.tuples_length {db : DB} {sel : Select} :
    ∀ tup ∈ sel.tuples db, tup.length = sel.tables.length := by
  intro tup htup
  cases hsrc : sel.source with
  | none =>
    simp only [Select.tuples, hsrc] at htup
    have := foldl_joins_length sel.joins 0 [[]] (by simp) tup htup
    simp [Select.tables, hsrc, this]
  | some s =>
    simp only [Select.tuples, hsrc] at htup
    have := foldl_joins_length sel.joins 1 ((db s.tbl).map fun r => [r]) (by simp) tup htup
    simp [Select.tables, hsrc, this]
    omega

theorem foldl_joins_erase {S : Schema} {R : Reads} {db : DB} :
    ∀ (js : List Join) (pre : List Table) (tups : List (List Row)),
      (∀ tup ∈ tups, tup.length = pre.length) →
      js.all (Join.shown S R (pre ++ js.map (·.tbl))) = true →
      js.foldl (fun tups j => joinStep (erase S R db) j tups)
          (tups.map (eraseTup S R (pre ++ js.map (·.tbl))))
        = (js.foldl (fun tups j => joinStep db j tups) tups).map
            (eraseTup S R (pre ++ js.map (·.tbl))) := by
  intro js
  induction js with
  | nil => intro pre tups _ _; rfl
  | cons j js ih =>
    intro pre tups hlen hsh
    simp only [List.all_cons, Bool.and_eq_true] at hsh
    have hts : (pre ++ (j :: js).map (·.tbl))[pre.length]? = some j.tbl := by simp
    simp only [List.foldl_cons]
    rw [joinStep_erase hsh.1 hts hlen]
    have heq : pre ++ (j :: js).map (·.tbl) = (pre ++ [j.tbl]) ++ js.map (·.tbl) := by simp
    rw [heq] at hsh ⊢
    exact ih (pre ++ [j.tbl]) (joinStep db j tups)
      (by simpa using joinStep_length hlen) hsh.2

/-- The tuples of a `SELECT` on the erased database are its tuples erased,
when its tables and join columns stay visible. -/
theorem Select.tuples_erase {S : Schema} {R : Reads} (db : DB) {sel : Select}
    (htbl : sel.tables.all (fun t => R.showsTable S t) = true)
    (hj : sel.joins.all (Join.shown S R sel.tables) = true) :
    sel.tuples (erase S R db) = (sel.tuples db).map (eraseTup S R sel.tables) := by
  cases hsrc : sel.source with
  | none =>
    simp only [Select.tables, hsrc, List.nil_append] at htbl hj
    simp only [Select.tuples, Select.tables, hsrc, List.nil_append]
    have := foldl_joins_erase (S := S) (R := R) (db := db) sel.joins [] [[]]
      (by simp) (by simpa using hj)
    simpa [eraseTup] using this
  | some s =>
    simp only [Select.tables, hsrc] at htbl hj
    simp only [Select.tuples, Select.tables, hsrc]
    have hs : R.showsTable S s.tbl = true := by
      simp only [List.cons_append, List.nil_append, List.all_cons, Bool.and_eq_true] at htbl
      exact htbl.1
    have := foldl_joins_erase (S := S) (R := R) (db := db) sel.joins [s.tbl]
      ((db s.tbl).map fun r => [r]) (by simp) (by simpa using hj)
    rw [← this]
    congr 1
    simp [erase, hs, eraseTup, List.map_map]

/-! ## Results of a `SELECT` under erasure -/

/-- Whether the local rows of the policy booleans of a `SELECT` are sources
of the statement. -/
def Select.localsOK (sel : Select) : Bool :=
  sel.locals.all (fun k => decide (k < sel.tables.length))

theorem locals_sim {S : Schema} {R : Reads} (ts : List Table) (tup : List Row) :
    ∀ (ls : List Nat), (∀ i ∈ ls, i < ts.length) →
      (ls.filterMap (ts[·]?)).length = ls.length ∧
      ∀ k t, (ls.filterMap (ts[·]?))[k]? = some t →
        RowSim S R t ((ls.map (fun i => tup.getD i [])).getD k [])
          ((ls.map (fun i => (eraseTup S R ts tup).getD i [])).getD k []) := by
  intro ls
  induction ls with
  | nil => intro _; exact ⟨rfl, fun k t h => by simp at h⟩
  | cons i ls ih =>
    intro hr
    have hi : i < ts.length := hr i List.mem_cons_self
    obtain ⟨hlen, hsim⟩ := ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))
    have hget : ts[i]? = some ts[i] := List.getElem?_eq_getElem hi
    refine ⟨by simp [hget, hlen], ?_⟩
    intro k t hk
    simp only [List.filterMap_cons, hget] at hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using eraseTup_sim S R ts tup i _ hget
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      simpa using hsim k t hk

/-- The environments of a policy boolean on a tuple and on the erased tuple
agree on what stays visible. -/
theorem Select.benv_sim {S : Schema} {R : Reads} {sel : Select} {env env' : QEnv}
    (he : EnvSim S R env env') (subj : Nat) (tup : List Row) {cx : TCtx}
    (hcx : sel.tctx subj = some cx) (hloc : sel.localsOK = true) :
    Sim S R cx (sel.benv env subj tup) (sel.benv env' subj (eraseTup S R sel.tables tup)) := by
  simp only [Select.tctx] at hcx
  split at hcx
  · rename_i t ht
    simp only [Option.some.injEq] at hcx
    subst hcx
    have hr : ∀ i ∈ sel.locals, i < sel.tables.length := by
      simpa [Select.localsOK] using hloc
    obtain ⟨hlen, hsim⟩ := locals_sim (S := S) (R := R) sel.tables tup sel.locals hr
    exact ⟨eraseTup_sim S R sel.tables tup subj t ht, by simp [Select.benv, QEnv.benv, hlen],
      by simp [Select.benv, QEnv.benv, hlen], hsim, he.viewerId, he.viewerRow, he.consts⟩
  · cases hcx

theorem Select.policy_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {sel : Select} {subj : Nat} {b : SqlB}
    (hloc : sel.localsOK = true) (hsubj : subj < sel.tables.length)
    (h : R.shown S (sel.boolReads S subj b) = true) (tup : List Row) :
    b.eval (erase S R db) (sel.benv env' subj (eraseTup S R sel.tables tup))
      = b.eval db (sel.benv env subj tup) := by
  have hcx : sel.tctx subj
      = some ⟨sel.tables[subj], sel.locals.filterMap (sel.tables[·]?)⟩ := by
    simp [Select.tctx, List.getElem?_eq_getElem hsubj]
  simp only [Select.boolReads, hcx] at h
  exact SqlB.eval_erase db b (Select.benv_sim he subj tup hcx hloc) h

/-- Whether the policy boolean of a result column is asked of a source of
the statement. -/
def Proj.scoped (sel : Select) : Proj → Bool
  | .present _ _ subj _ _ => decide (subj < sel.tables.length)
  | .named _ _ => decide (sel.subj < sel.tables.length)
  | _ => true

def WherePart.scoped (sel : Select) : WherePart → Bool
  | .policy _ => decide (sel.subj < sel.tables.length)
  | .predicate _ => true

/-- Whether the policy booleans of a `SELECT` are asked of sources of the
statement. -/
def Select.scoped (sel : Select) : Bool :=
  sel.localsOK && sel.projs.all (·.scoped sel) && sel.wheres.all (·.scoped sel)

theorem WherePart.holds_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {sel : Select} (hloc : sel.localsOK = true) {w : WherePart}
    (hsc : w.scoped sel = true) (hpl : colsShown S R (w.plainCols sel.tables) = true)
    (hsub : w.subTables.all (fun t => R.showsTable S t) = true)
    (hpo : R.shown S (w.policyReads S sel) = true) (tup : List Row)
    (hlen : tup.length = sel.tables.length) :
    w.holds (erase S R db) env' sel (eraseTup S R sel.tables tup) = w.holds db env sel tup := by
  cases w with
  | predicate p =>
    simp only [WherePart.plainCols] at hpl
    simp only [WherePart.subTables] at hsub
    simp only [WherePart.policyReads] at hpo
    simp only [WherePart.holds]
    rw [SqlPredicate.eval_erase db he p sel.tables tup hlen hpl hsub hpo]
  | policy b =>
    simp only [WherePart.scoped, decide_eq_true_eq] at hsc
    simp only [WherePart.policyReads] at hpo
    simp only [WherePart.holds]
    rw [Select.policy_erase db he hloc hsc hpo tup]

theorem Proj.eval_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {sel : Select} (hloc : sel.localsOK = true) {p : Proj}
    (hsc : p.scoped sel = true) (hpl : colsShown S R (p.plainCols sel.tables) = true)
    (hpo : R.shown S (p.policyReads S sel) = true) (tup : List Row) :
    p.eval (erase S R db) env' sel (eraseTup S R sel.tables tup) = p.eval db env sel tup := by
  cases p with
  | col src c =>
    simp only [Proj.plainCols] at hpl
    simp only [Proj.eval]
    rw [eraseTup_col _ _ _ _ _ _ hpl]
  | colAs src c name =>
    simp only [Proj.plainCols] at hpl
    simp only [Proj.eval]
    rw [eraseTup_col _ _ _ _ _ _ hpl]
  | present src c subj b name =>
    simp only [Proj.scoped, decide_eq_true_eq] at hsc
    simp only [Proj.plainCols] at hpl
    simp only [Proj.policyReads] at hpo
    simp only [Proj.eval]
    rw [eraseTup_col _ _ _ _ _ _ hpl, Select.policy_erase db he hloc hsc hpo tup]
  | named b name =>
    simp only [Proj.scoped, decide_eq_true_eq] at hsc
    simp only [Proj.policyReads] at hpo
    simp only [Proj.eval]
    rw [Select.policy_erase db he hloc hsc hpo tup]
  | one name => rfl
  | count name => rfl

theorem Reads.shown_all_map {S : Schema} {R : Reads} {α} (f : α → Reads) :
    ∀ l : List α, R.shown S (Reads.all (l.map f)) = l.all (fun x => R.shown S (f x))
  | [] => rfl
  | x :: xs => by
    show R.shown S (f x ++ Reads.all (xs.map f)) = _
    rw [Reads.shown_append, Reads.shown_all_map f xs]
    rfl

/-- Everything a `SELECT` reads for its rows, their order, and the result
columns of `outIdx` stays visible. -/
structure Select.Shown (S : Schema) (R : Reads) (sel : Select) (policy : Bool) : Prop where
  locals : sel.localsOK = true
  tables : sel.tables.all (fun t => R.showsTable S t) = true
  joins : sel.joins.all (Join.shown S R sel.tables) = true
  wheres : ∀ w ∈ sel.wheres, w.scoped sel = true
    ∧ colsShown S R (w.plainCols sel.tables) = true
    ∧ w.subTables.all (fun t => R.showsTable S t) = true
    ∧ R.shown S (w.policyReads S sel) = true
  order : sel.order.all (fun k => colsShown S R (srcCol sel.tables k.src k.col)) = true
  out : ∀ i ∈ sel.outIdx policy, ∀ p, sel.projs[i]? = some p → p.scoped sel = true
    ∧ colsShown S R (p.plainCols sel.tables) = true ∧ R.shown S (p.policyReads S sel) = true

theorem Select.shown_of {S : Schema} {R : Reads} {sel : Select} {policy : Bool}
    (hsc : sel.scoped = true)
    (hplain : R.shown S (Stmt.plainReads policy (.select sel)) = true)
    (hpol : R.shown S (Stmt.policyReads S (.select sel)) = true) : sel.Shown S R policy := by
  simp only [Select.scoped, Bool.and_eq_true, List.all_eq_true] at hsc
  obtain ⟨⟨hloc, hps⟩, hws⟩ := hsc
  simp only [Stmt.policyReads, Reads.shown_append, Reads.shown_all_map, Bool.and_eq_true,
    List.all_eq_true] at hpol
  obtain ⟨hpp, hpw⟩ := hpol
  simp only [Stmt.plainReads, Reads.shown, List.all_append, List.all_flatMap,
    Bool.and_eq_true] at hplain
  obtain ⟨⟨⟨⟨hj, hw⟩, ho⟩, hout⟩, htbl, hsubs⟩ := hplain
  refine ⟨hloc, htbl, ?_, ?_, ho, ?_⟩
  · rw [List.all_eq_true] at hj htbl ⊢
    intro j hjm
    have hjs := hj j hjm
    simp only [List.all_cons, Bool.and_eq_true] at hjs
    have htj : R.showsTable S j.tbl = true :=
      htbl j.tbl (by
        simp only [Select.tables, List.mem_append, List.mem_map]
        exact Or.inr ⟨j, hjm, rfl⟩)
    simp only [Join.shown, Bool.and_eq_true]
    exact ⟨⟨htj, hjs.1⟩, hjs.2⟩
  · intro w hwm
    rw [List.all_eq_true] at hw hsubs
    exact ⟨hws w hwm, hw w hwm, hsubs w hwm, hpw w hwm⟩
  · intro i hi p hp
    have hmem : p ∈ sel.projs := List.mem_of_getElem? hp
    rw [List.all_eq_true] at hout
    have hi' := hout i hi
    simp only [hp] at hi'
    exact ⟨hps p hmem, hi', hpp p hmem⟩

theorem all_congr_mem {α} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem Select.kept_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {sel : Select} {policy : Bool} (h : sel.Shown S R policy) :
    sel.kept (erase S R db) env' = (sel.kept db env).map (eraseTup S R sel.tables) := by
  simp only [Select.kept]
  rw [Select.tuples_erase db h.tables h.joins, List.filter_map]
  congr 1
  apply List.filter_congr
  intro tup htup
  simp only [Function.comp]
  apply all_congr_mem
  intro w hwm
  obtain ⟨hsc, hpl, hsub, hpo⟩ := h.wheres w hwm
  exact WherePart.holds_erase db he h.locals hsc hpl hsub hpo tup (Select.tuples_length tup htup)

theorem orderLe_erase {S : Schema} {R : Reads} (ts : List Table) (a b : List Row) :
    ∀ (ks : List OrderKey), ks.all (fun k => colsShown S R (srcCol ts k.src k.col)) = true →
      orderLe ks (eraseTup S R ts a) (eraseTup S R ts b) = orderLe ks a b := by
  intro ks
  induction ks with
  | nil => intro _; rfl
  | cons k ks ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [orderLe]
    rw [eraseTup_col S R ts a k.src k.col h.1, eraseTup_col S R ts b k.src k.col h.1, ih h.2]

theorem Select.window_map {α β} (sel : Select) (params : List Val) (f : α → β) (l : List α) :
    sel.window params (l.map f) = (sel.window params l).map f := by
  simp only [Select.window]
  cases sel.offset.bind (·.count params) <;> cases sel.limit.bind (·.count params) <;>
    simp [List.map_drop, List.map_take]

/-- The result columns `idx` of each result row. -/
def pick (idx : List Nat) (rows : List (List Val)) : List (List Val) :=
  rows.map fun row => idx.map fun i => row.getD i .null

/-- Keeping one element per key commutes with a map that keeps the keys. -/
theorem dedupBy_map {α γ β} [DecidableEq β] (k : α → β) (k' : γ → β) (f : α → γ) :
    ∀ (l : List α) (seen : List β), (∀ x ∈ l, k' (f x) = k x) →
      dedupBy k' seen (l.map f) = (dedupBy k seen l).map f
  | [], _, _ => rfl
  | x :: xs, seen, h => by
    have hx := h x List.mem_cons_self
    have hxs : ∀ y ∈ xs, k' (f y) = k y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, dedupBy, hx]
    split
    · exact dedupBy_map k k' f xs seen hxs
    · simp only [List.map_cons, dedupBy_map k k' f xs (k x :: seen) hxs]

/-- `SELECT DISTINCT` keeps the same tuples, erased, on the erased database:
every projected value, all of which `outIdx` holds, stays visible. -/
theorem Select.dedup_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {sel : Select} {policy : Bool} (h : sel.Shown S R policy)
    (tups : List (List Row)) :
    sel.dedup (erase S R db) env' (tups.map (eraseTup S R sel.tables))
      = (sel.dedup db env tups).map (eraseTup S R sel.tables) := by
  simp only [Select.dedup]
  split
  · rename_i hd
    apply dedupBy_map
    intro tup _
    simp only [Select.rowKey]
    apply List.map_congr_left
    intro p hp
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
    have hin : i ∈ sel.outIdx policy := by
      simp [Select.outIdx, hd, hi]
    obtain ⟨hsc, hpl, hpo⟩ := h.out i hin p (by rw [List.getElem?_eq_getElem hi, hpi])
    rw [Proj.eval_erase db he h.locals hsc hpl hpo tup]
  · rfl

/-- The result columns of `outIdx` of a `SELECT` are the same on the erased
database, when what decides its rows and those columns stays visible. -/
theorem Select.out_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {sel : Select} {policy : Bool} (h : sel.Shown S R policy) :
    pick (sel.outIdx policy) (sel.eval (erase S R db) env')
      = pick (sel.outIdx policy) (sel.eval db env) := by
  have hkept := Select.kept_erase db he h
  simp only [pick, Select.eval, Select.sorted, he.params]
  by_cases hcount : sel.projs.any Proj.isCount = true
  · simp only [hcount, ite_true, hkept, List.length_map]
  · simp only [hcount, Bool.false_eq_true, ite_false, hkept]
    rw [Select.dedup_erase db he h]
    rw [← List.map_mergeSort (r := orderLe sel.order) (s := orderLe sel.order)
      (f := eraseTup S R sel.tables)
      (fun a _ b _ => (orderLe_erase sel.tables a b sel.order h.order).symm),
      Select.window_map, List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro tup _
    simp only [Function.comp]
    apply List.map_congr_left
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hpi : sel.projs[i]? with
    | none => rfl
    | some p =>
      obtain ⟨hsc, hpl, hpo⟩ := h.out i hi p hpi
      simp only [Option.map_some, Option.getD_some]
      exact Proj.eval_erase db he h.locals hsc hpl hpo tup


/-! ## What a load observes -/

/-- Whether a runtime statement performs no write. -/
def RuntimeStmt.readOnly : RuntimeStmt → Bool
  | .sessionGet | .clientGet | .metaProbe | .metaEnv => true
  | _ => false

/-- Whether a statement can be part of a load: it is not a write (including
write-bearing runtime statements), and its policy booleans are asked of
sources of the statement. -/
def Stmt.loads (S : Schema) : Stmt → Bool
  | .select s => s.scoped
  | .viewer v => decide (S.authUser = some v.user) && decide (v.idCol = S.idCol)
  | .tx _ | .guard .. | .image .. => true
  | .runtime r => r.readOnly
  | .insert .. | .update .. | .delete .. => false

/-- What a load observes of a statement's result. Of a `SELECT`: the result
columns of `outIdx`. Of the viewer statement, for the session's user row: the
wire-projected columns of the row, the session's columns, and the policy
columns; no row for a public request. The runtime's statements and
transaction commands return nothing of the program's tables. -/
def Stmt.observed (db : DB) (env : QEnv) (u : Viewer) (session : List Val) (policy : Bool) :
    Stmt → Option (List (List Val))
  | .select s => some (pick (s.outIdx policy) (s.eval db env))
  | .guard tbl key b _ => some [[guardEval db env tbl key b]]
  | .image _ cols => some [imageEval db env cols]
  | .viewer v =>
    match u with
    | none => some []
    | some u =>
      some [v.wire.map (fun i =>
              match v.cols[i]? with
              | some c => u.col c
              | none => .null)
            ++ session ++ v.extraVals db env.consts u]
  | _ => none

/-- The viewers of two databases are the same user and agree on what stays
visible. -/
structure ViewerSim (S : Schema) (R : Reads) (u u' : Viewer) : Prop where
  some : u'.isSome = u.isSome
  id : u'.id S = u.id S
  row : ViewerRowSim S R u.row u'.row

/-- What a load observes of a statement is the same on the erased database,
when everything the statement reads for it stays visible. -/
theorem Stmt.observed_erase {S : Schema} {R : Reads} (db : DB) {env env' : QEnv}
    (he : EnvSim S R env env') {u u' : Viewer} (hv : ViewerSim S R u u') (session : List Val)
    {policy : Bool} {st : Stmt} (hld : st.loads S = true)
    (hplain : R.shown S (st.plainReads policy) = true)
    (hpol : R.shown S (st.policyReads S) = true) :
    st.observed (erase S R db) env' u' session policy = st.observed db env u session policy := by
  cases st with
  | tx c => rfl
  | runtime r => rfl
  | insert mode tbl cols => simp [Stmt.loads] at hld
  | update tbl set key => simp [Stmt.loads] at hld
  | delete tbl key => simp [Stmt.loads] at hld
  | select s =>
    simp only [Stmt.observed]
    rw [Select.out_erase db he (Select.shown_of hld hplain hpol)]
  | guard tbl key b name =>
    simp only [Stmt.plainReads, Reads.shown, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hplain
    simp only [Stmt.policyReads] at hpol
    have hany : ((erase S R db tbl).any fun r =>
          (Val.eq3 (r.col key) (env'.params.getD 0 .null)).isTrue
            && (b.eval (erase S R db) (env'.benv r [])).isTrue)
        = ((db tbl).any fun r =>
          (Val.eq3 (r.col key) (env.params.getD 0 .null)).isTrue
            && (b.eval db (env.benv r [])).isTrue) := by
      simp only [erase, hplain.2, ite_true, List.any_map]
      apply any_congr_mem
      intro r _
      simp only [Function.comp, eraseRow_col, hplain.1, ite_true, he.params]
      have hsim : Sim S R ⟨tbl, []⟩ (env.benv r []) (env'.benv (eraseRow S R tbl r) []) :=
        ⟨RowSim.erase S R tbl r, rfl, rfl, fun k t hk => by simp at hk, he.viewerId,
          he.viewerRow, he.consts⟩
      rw [SqlB.eval_erase db b hsim hpol]
    simp only [Stmt.observed, guardEval, hany]
  | image tbl cols =>
    simp only [Stmt.policyReads, Reads.shown_all_map, List.all_eq_true] at hpol
    have himg : imageEval (erase S R db) env' cols = imageEval db env cols := by
      simp only [imageEval, he.image]
      apply List.map_congr_left
      intro p hp
      have hsim : Sim S R ⟨tbl, []⟩ (env.benv env.image []) (env'.benv env.image []) :=
        ⟨RowSim.refl S R tbl env.image, rfl, rfl, fun k t hk => by simp at hk, he.viewerId,
          he.viewerRow, he.consts⟩
      rw [SqlB.eval_erase db p.1 hsim (hpol p hp)]
    simp only [Stmt.observed, himg]
  | viewer v =>
    simp only [Stmt.loads, Bool.and_eq_true, decide_eq_true_eq] at hld
    obtain ⟨hauth, hid⟩ := hld
    simp only [Stmt.plainReads, Reads.shown, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, List.all_flatMap] at hplain
    obtain ⟨⟨_, hwire⟩, _⟩ := hplain
    simp only [Stmt.policyReads, Reads.shown_all_map, List.all_eq_true] at hpol
    have hsome := hv.some
    have hvid := hv.id
    have hrow := hv.row
    cases u with
    | none =>
      cases u' with
      | none => rfl
      | some r' => simp at hsome
    | some r =>
      cases u' with
      | none => simp at hsome
      | some r' =>
        simp only [ViewerRowSim, hauth, Viewer.row] at hrow
        simp only [Viewer.id] at hvid
        have h1 : (v.wire.map fun i =>
              match v.cols[i]? with
              | some c => r'.col c
              | none => Val.null)
            = (v.wire.map fun i =>
              match v.cols[i]? with
              | some c => r.col c
              | none => Val.null) := by
          apply List.map_congr_left
          intro i hi
          rw [List.all_eq_true] at hwire
          have hw := hwire i hi
          cases hc : v.cols[i]? with
          | none => rfl
          | some c =>
            simp only [hc, List.all_cons, List.all_nil, Bool.and_true] at hw
            exact hrow c hw
        have h2 : v.extraVals (erase S R db) env'.consts r' = v.extraVals db env.consts r := by
          simp only [ViewerStmt.extraVals]
          apply List.map_congr_left
          intro p hp
          have hvr : ViewerRowSim S R r r' := by
            simp only [ViewerRowSim, hauth]
            exact hrow
          have hsim : Sim S R ⟨v.user, []⟩
              { subj := r, locals := [], viewerId := r.col v.idCol, viewerRow := r,
                consts := env.consts }
              { subj := r', locals := [], viewerId := r'.col v.idCol, viewerRow := r',
                consts := env'.consts } :=
            ⟨hrow, rfl, rfl, fun k t hk => by simp at hk, by rw [hid]; exact hvid, hvr,
              he.consts⟩
          rw [SqlB.eval_erase db p.1 hsim (hpol p hp)]
        simp only [Stmt.observed, h1, h2]

/-! ## Reveal points and the syntactic check -/

/-- The `server` part of what is read: the `server` columns of synced
tables, and the `server` tables whose rows or columns are read. -/
def Reads.server (S : Schema) (rd : Reads) : Reads :=
  ⟨rd.cols.filter (fun p => S.serverCol p.1 p.2 && !S.serverTable p.1),
   (rd.tables ++ rd.cols.map (·.1)).filter S.serverTable⟩

/-- Every column and table of `a` is one of `b`. -/
def Reads.Sub (a b : Reads) : Prop :=
  (∀ p ∈ a.cols, p ∈ b.cols) ∧ (∀ t ∈ a.tables, t ∈ b.tables)

theorem Reads.Sub.refl (a : Reads) : a.Sub a := ⟨fun _ h => h, fun _ h => h⟩

theorem Reads.Sub.trans {a b c : Reads} (h1 : a.Sub b) (h2 : b.Sub c) : a.Sub c :=
  ⟨fun p hp => h2.1 p (h1.1 p hp), fun t ht => h2.2 t (h1.2 t ht)⟩

theorem Reads.sub_all {rd : Reads} : ∀ {rds : List Reads}, rd ∈ rds → rd.Sub (Reads.all rds)
  | [], h => by cases h
  | r :: rs, h => by
    show rd.Sub (Reads.append r (Reads.all rs))
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fun p hp => List.mem_append_left _ hp, fun t ht => List.mem_append_left _ ht⟩
    · have ih := Reads.sub_all h
      exact ⟨fun p hp => List.mem_append_right _ (ih.1 p hp),
        fun t ht => List.mem_append_right _ (ih.2 t ht)⟩

/-- What is read stays visible when its `server` part is revealed. -/
theorem Reads.shown_of_server {S : Schema} {R rd : Reads} (h : (rd.server S).Sub R) :
    R.shown S rd = true := by
  simp only [Reads.shown, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro p hp
    simp only [Reads.showsCol, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
    by_cases hs : S.serverCol p.1 p.2 = true
    · by_cases ht : S.serverTable p.1 = true
      · refine Or.inr (h.2 p.1 ?_)
        simp only [Reads.server, List.mem_filter, List.mem_append, List.mem_map]
        exact ⟨Or.inr ⟨p, hp, rfl⟩, ht⟩
      · refine Or.inl (Or.inr (h.1 p ?_))
        simp only [Reads.server, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hp, hs, by simpa using ht⟩
    · exact Or.inl (Or.inl (by simpa using hs))
  · intro t ht
    simp only [Reads.showsTable, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
    by_cases hs : S.serverTable t = true
    · refine Or.inr (h.2 t ?_)
      simp only [Reads.server, List.mem_filter, List.mem_append]
      exact ⟨Or.inl ht, hs⟩
    · exact Or.inl (by simpa using hs)

/-- What reads nothing `server` stays visible whatever is revealed. -/
theorem Reads.shown_mono {S : Schema} {R rd : Reads} (h : Reads.none.shown S rd = true) :
    R.shown S rd = true :=
  Reads.shown_of_server (by
    simp only [Reads.shown, Bool.and_eq_true, List.all_eq_true, Reads.showsCol, Reads.showsTable,
      Reads.none, List.contains_nil, Bool.or_false, Bool.not_eq_true'] at h
    constructor
    · intro p hp
      simp only [Reads.server, List.mem_filter, Bool.and_eq_true] at hp
      have := h.1 p hp.1
      rw [this] at hp
      cases hp.2.1
    · intro t ht
      simp only [Reads.server, List.mem_filter, List.mem_append, List.mem_map] at ht
      obtain ⟨hmem, hsrv⟩ := ht
      rcases hmem with hmem | ⟨p, hp, rfl⟩
      · rw [h.2 t hmem] at hsrv
        cases hsrv
      · exfalso
        have hc := h.1 p hp
        simp only [Schema.serverCol, Schema.serverTable] at hc hsrv
        split at hsrv
        · rename_i td htd
          simp [htd, hsrv] at hc
        · cases hsrv)

/-- A statement of a load, with whether it is a policy statement. -/
structure LoadStmt where
  stmt : Stmt
  policy : Bool
  deriving Repr

/-- A route load: its statements in the order they run. -/
abbrev Load := List LoadStmt

/-- What a statement of a load reveals: the `server` columns and tables its
policy booleans read, and for a policy statement the ones the rest of it
reads too. -/
def LoadStmt.reveals (S : Schema) (ls : LoadStmt) : Reads :=
  (ls.stmt.policyReads S ++ (if ls.policy then ls.stmt.plainReads true else .none)).server S

/-- The `server` columns and tables that the policy booleans and policy
statements of a load read. -/
def revealedBy (S : Schema) (load : Load) : Reads :=
  Reads.all (load.map (·.reveals S))

/-- Whether a statement reads nothing `server` outside its policy booleans:
not in `FROM`, `JOIN`, `WHERE`, or `ORDER BY`, and not in a result column
the load observes. -/
def Stmt.low (S : Schema) (st : Stmt) : Bool :=
  Reads.none.shown S (st.plainReads false)

/-- Whether the `auth` entity and its id are not `server` data. -/
def Schema.authLow (S : Schema) : Bool :=
  match S.authUser with
  | some t => !S.serverTable t && !S.serverCol t S.idCol
  | none => true

/-- The syntactic check on a load: no statement is a write, and outside
policy booleans and policy statements no statement reads a `server` column
or table. -/
def Route.low (S : Schema) (load : Load) : Bool :=
  S.authLow && load.all fun ls => ls.stmt.loads S && (ls.policy || ls.stmt.low S)

theorem Route.low_shown {S : Schema} {load : Load} {R : Reads}
    (hlow : Route.low S load = true) (hR : (revealedBy S load).Sub R) {ls : LoadStmt}
    (hls : ls ∈ load) :
    ls.stmt.loads S = true ∧ R.shown S (ls.stmt.plainReads ls.policy) = true
      ∧ R.shown S (ls.stmt.policyReads S) = true := by
  simp only [Route.low, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hlow
  obtain ⟨hld, hpl⟩ := hlow.2 ls hls
  have hsub : (ls.reveals S).Sub R :=
    (Reads.sub_all (List.mem_map_of_mem hls)).trans hR
  have hsh := Reads.shown_of_server hsub
  rw [Reads.shown_append, Bool.and_eq_true] at hsh
  refine ⟨hld, ?_, hsh.1⟩
  cases hp : ls.policy with
  | true =>
    rw [hp] at hsh
    exact hsh.2
  | false =>
    rw [hp] at hpl
    rcases hpl with hpl | hpl
    · cases hpl
    · exact Reads.shown_mono hpl

/-! ## Confinement -/

/-- What a request brings to a load: the session's user id (`none` for a
public request) and columns, the constants, and the bind list and image row
of each statement by its position in the load, and the parsed route parameters. -/
structure Request where
  user : Option Val
  session : List Val
  consts : Nat → Val
  params : Nat → List Val
  image : Nat → Row
  /-- The parsed route parameters by name, which a route guard reads. -/
  routeParams : Name → Val

/-- The viewer of a request: the row of the `auth` entity with the session's
user id. -/
def Schema.viewerOf (S : Schema) (db : DB) (user : Option Val) : Viewer :=
  match S.authUser with
  | some t => user.bind (getRow S db t)
  | none => none

def Request.env (S : Schema) (req : Request) (u : Viewer) (i : Nat) : QEnv :=
  { params := req.params i, viewerId := u.id S, viewerRow := u.row, consts := req.consts,
    image := req.image i }

def Load.resultsFrom (db : DB) (S : Schema) (req : Request) (u : Viewer) :
    Nat → Load → List (Option (List (List Val)))
  | _, [] => []
  | i, ls :: rest =>
    ls.stmt.observed db (req.env S u i) u req.session ls.policy
      :: Load.resultsFrom db S req u (i + 1) rest

/-- What a load observes of the results of its statements. -/
def Load.results (S : Schema) (load : Load) (db : DB) (req : Request) :
    List (Option (List (List Val))) :=
  Load.resultsFrom db S req (S.viewerOf db req.user) 0 load

theorem Schema.viewerOf_erase {S : Schema} {R : Reads} (db : DB) (user : Option Val)
    (hauth : S.authLow = true) :
    ViewerSim S R (S.viewerOf db user) (S.viewerOf (erase S R db) user) := by
  cases ha : S.authUser with
  | none =>
    simp only [Schema.viewerOf, ha]
    exact ⟨rfl, rfl, by simp [ViewerRowSim, ha]⟩
  | some t =>
    simp only [Schema.authLow, ha, Bool.and_eq_true, Bool.not_eq_true'] at hauth
    have htbl : R.showsTable S t = true := by simp [Reads.showsTable, hauth.1]
    have hcol : R.showsCol S t S.idCol = true := by simp [Reads.showsCol, hauth.2]
    cases user with
    | none =>
      simp only [Schema.viewerOf, ha, Option.bind_none]
      exact ⟨rfl, rfl, by simp only [ViewerRowSim, ha]; exact RowSim.refl S R t _⟩
    | some id =>
      have hget : getRow S (erase S R db) t id = (getRow S db t id).map (eraseRow S R t) := by
        simp only [getRow, erase, htbl, ite_true, List.find?_map]
        congr 2
        funext r
        simp [Function.comp, eraseRow_col, hcol]
      simp only [Schema.viewerOf, ha, Option.bind_some, hget]
      cases getRow S db t id with
      | none => exact ⟨rfl, rfl, by simp only [ViewerRowSim, ha]; exact RowSim.refl S R t _⟩
      | some r =>
        exact ⟨rfl, by simp [Viewer.id, eraseRow_col, hcol],
          by simp only [ViewerRowSim, ha]; exact RowSim.erase S R t r⟩

theorem Load.resultsFrom_erase {S : Schema} {R : Reads} (db : DB) (req : Request)
    {u u' : Viewer} (hv : ViewerSim S R u u') :
    ∀ (load : Load) (i : Nat),
      (∀ ls ∈ load, ls.stmt.loads S = true ∧ R.shown S (ls.stmt.plainReads ls.policy) = true
        ∧ R.shown S (ls.stmt.policyReads S) = true) →
      Load.resultsFrom (erase S R db) S req u' i load = Load.resultsFrom db S req u i load
  | [], _, _ => rfl
  | ls :: rest, i, h => by
    obtain ⟨h1, h2, h3⟩ := h ls List.mem_cons_self
    simp only [Load.resultsFrom]
    rw [Stmt.observed_erase db (env := req.env S u i) (env' := req.env S u' i)
        ⟨rfl, hv.id, rfl, rfl, hv.row⟩ hv req.session h1 h2 h3,
      Load.resultsFrom_erase db req hv rest (i + 1)
        (fun ls hls => h ls (List.mem_cons_of_mem _ hls))]

/-- A load that passes the syntactic check observes the same results on the
erased database, when everything its policy booleans and policy statements
read is revealed. -/
theorem Load.results_erase {S : Schema} {load : Load} (hlow : Route.low S load = true)
    {R : Reads} (hR : (revealedBy S load).Sub R) (db : DB) (req : Request) :
    Load.results S load (erase S R db) req = Load.results S load db req := by
  have hauth : S.authLow = true := by
    simp only [Route.low, Bool.and_eq_true] at hlow
    exact hlow.1
  exact Load.resultsFrom_erase db req (S.viewerOf_erase db req.user hauth) load 0
    (fun _ hls => Route.low_shown hlow hR hls)

/-- **Confinement**, for any reveal points that include `revealedBy`. -/
theorem confinement_of_sub {S : Schema} {load : Load} (hlow : Route.low S load = true)
    {R : Reads} (hR : (revealedBy S load).Sub R) {db₁ db₂ : DB}
    (h : erase S R db₁ = erase S R db₂) (req : Request) :
    Load.results S load db₁ req = Load.results S load db₂ req := by
  rw [← Load.results_erase hlow hR db₁ req, ← Load.results_erase hlow hR db₂ req, h]

/-- **Confinement.** If a load passes the syntactic check, then on any two
databases that are equal once every `server` column and table outside
`revealedBy` is erased, for every viewer and every bind list, what the load
observes of the results of its statements is equal. -/
theorem confinement {S : Schema} {load : Load} (hlow : Route.low S load = true) {db₁ db₂ : DB}
    (h : erase S (revealedBy S load) db₁ = erase S (revealedBy S load) db₂) (req : Request) :
    Load.results S load db₁ req = Load.results S load db₂ req :=
  confinement_of_sub hlow (Reads.Sub.refl _) h req

/-! ## Conditional route guards -/

/-- A route guard condition: literals, route parameters, constants, unary
`-` and `!`, `&&`, `||`, and comparisons (the `Bool` marks `String`
operands). `Some(e)` is `e`, and `None` is `.lit .null`. A `Bool` is the
integer `1` or `0`. -/
inductive GuardExpr where
  | lit (v : Val)
  | bool (b : Bool)
  | param (n : Name)
  | const (i : Nat)
  | neg (e : GuardExpr)
  | not (e : GuardExpr)
  | and (a b : GuardExpr)
  | or (a b : GuardExpr)
  | cmp (op : CmpOp) (str : Bool) (a b : GuardExpr)
  deriving DecidableEq, Repr

def Val.ofBool (b : Bool) : Val := if b then .int 1 else .int 0

def Val.truthy (v : Val) : Bool := v == .int 1

/-- The value of a guard condition. It reads route parameters and constants
only, never the database. -/
def GuardExpr.eval (consts : Nat → Val) (params : Name → Val) : GuardExpr → Val
  | .lit v => v
  | .bool b => Val.ofBool b
  | .param n => params n
  | .const i => consts i
  | .neg e =>
    match e.eval consts params with
    | .int i => .int (-i)
    | v => v
  | .not e => Val.ofBool !(e.eval consts params).truthy
  | .and a b => Val.ofBool ((a.eval consts params).truthy && (b.eval consts params).truthy)
  | .or a b => Val.ofBool ((a.eval consts params).truthy || (b.eval consts params).truthy)
  | .cmp op _ a b => Val.ofBool (op.holds (a.eval consts params) (b.eval consts params))

/-- One gate: its condition and its redirect URL. An unconditional gate has
the condition `.bool true`. -/
structure Gate where
  cond : GuardExpr
  target : Bytes
  deriving DecidableEq, Repr

/-- A route's gates: the one for a public request and the one for a
signed-in viewer. -/
structure RouteGuard where
  unauth : Option Gate
  auth : Option Gate
  deriving DecidableEq, Repr

def Gate.fires (consts : Nat → Val) (params : Name → Val) : Option Gate → Bool
  | none => false
  | some g => (g.cond.eval consts params).truthy

/-- Whether the guard redirects a request: by the viewer's presence alone,
and the route parameters and constants. -/
def RouteGuard.blocks (g : RouteGuard) (u : Viewer) (consts : Nat → Val)
    (params : Name → Val) : Bool :=
  if u.isSome then Gate.fires consts params g.auth else Gate.fires consts params g.unauth

/-- What a guarded load gives: a redirect, or the results of its statements. -/
inductive LoadOutcome where
  | blocked
  | ok (results : List (Option (List (List Val))))
  deriving DecidableEq

def Load.exec (S : Schema) (g : RouteGuard) (load : Load) (db : DB) (req : Request) :
    LoadOutcome :=
  if g.blocks (S.viewerOf db req.user) req.consts req.routeParams then .blocked
  else .ok (Load.results S load db req)

/-- A redirected request runs no statement. -/
theorem route_guard_blocked_no_load (S : Schema) (g : RouteGuard) (load : Load) (db : DB)
    (req : Request)
    (h : g.blocks (S.viewerOf db req.user) req.consts req.routeParams = true) :
    Load.exec S g load db req = .blocked := by
  simp [Load.exec, h]

/-- Guard confinement for any reveal points that include `revealedBy`. -/
theorem route_guard_confinement_of_sub {S : Schema} {load : Load} (g : RouteGuard)
    (hlow : Route.low S load = true) {R : Reads} (hR : (revealedBy S load).Sub R)
    {db₁ db₂ : DB} (h : erase S R db₁ = erase S R db₂) (req : Request) :
    Load.exec S g load db₁ req = Load.exec S g load db₂ req := by
  have hauth : S.authLow = true := by
    simp only [Route.low, Bool.and_eq_true] at hlow
    exact hlow.1
  have h1 := (S.viewerOf_erase (R := R) db₁ req.user hauth).some
  have h2 := (S.viewerOf_erase (R := R) db₂ req.user hauth).some
  rw [h] at h1
  have hsome : (S.viewerOf db₁ req.user).isSome = (S.viewerOf db₂ req.user).isSome := by
    rw [← h1, h2]
  have hb : g.blocks (S.viewerOf db₁ req.user) req.consts req.routeParams =
      g.blocks (S.viewerOf db₂ req.user) req.consts req.routeParams := by
    simp only [RouteGuard.blocks, hsome]
  simp only [Load.exec, hb, confinement_of_sub hlow hR h req]

/-- **Guard confinement.** On two databases equal once every `server` column
and table outside `revealedBy` is erased, a guarded load gives the same
outcome: the guard reveals nothing beyond the unguarded load. -/
theorem route_guard_confinement {S : Schema} {load : Load} (g : RouteGuard)
    (hlow : Route.low S load = true) {db₁ db₂ : DB}
    (h : erase S (revealedBy S load) db₁ = erase S (revealedBy S load) db₂)
    (req : Request) :
    Load.exec S g load db₁ req = Load.exec S g load db₂ req :=
  route_guard_confinement_of_sub g hlow (Reads.Sub.refl _) h req

end Noon

