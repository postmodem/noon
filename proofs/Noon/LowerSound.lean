import Noon.Lower

/-
Soundness of the lowering in `Noon/Lower.lean` for every schema, rules,
database satisfying the schema, and viewer, signed in or not; soundness of
the normal form `check` compares; and the bridges from soundness to what
each statement shape holding a policy boolean returns.
-/
namespace Noon

/-! ## The normal form preserves meaning -/

/-- The conjunction of a list of booleans. -/
def evalAll (db : DB) (ρ : BEnv) (cs : List SqlB) : TV :=
  cs.foldr (fun c acc => (c.eval db ρ).and acc) .tt

/-- The disjunction of a list of booleans. -/
def evalAny (db : DB) (ρ : BEnv) (ds : List SqlB) : TV :=
  ds.foldr (fun c acc => (c.eval db ρ).or acc) .ff

theorem evalAll_append (db : DB) (ρ : BEnv) (xs ys : List SqlB) :
    evalAll db ρ (xs ++ ys) = (evalAll db ρ xs).and (evalAll db ρ ys) := by
  induction xs with
  | nil => simp [evalAll]
  | cons x xs ih =>
    simp only [evalAll, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, TV.and_assoc]

theorem evalAny_append (db : DB) (ρ : BEnv) (xs ys : List SqlB) :
    evalAny db ρ (xs ++ ys) = (evalAny db ρ xs).or (evalAny db ρ ys) := by
  induction xs with
  | nil => simp [evalAny]
  | cons x xs ih =>
    simp only [evalAny, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, TV.or_assoc]

theorem evalAll_ff (db : DB) (ρ : BEnv) {cs : List SqlB} (h : SqlB.ff ∈ cs) :
    evalAll db ρ cs = .ff := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    simp only [evalAll, List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp
    · have := ih h
      simp only [evalAll] at this
      rw [this]
      simp

theorem evalAny_tt (db : DB) (ρ : BEnv) {ds : List SqlB} (h : SqlB.tt ∈ ds) :
    evalAny db ρ ds = .tt := by
  induction ds with
  | nil => cases h
  | cons c cs ih =>
    simp only [evalAny, List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp
    · have := ih h
      simp only [evalAny] at this
      rw [this]
      simp

theorem andList_eval (db : DB) (ρ : BEnv) (cs : List SqlB) :
    (andList cs).eval db ρ = evalAll db ρ cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [andList, evalAll]
    | cons c' cs =>
      simp only [andList, SqlB.eval_and, ih]
      rfl

theorem orList_eval (db : DB) (ρ : BEnv) (ds : List SqlB) :
    (orList ds).eval db ρ = evalAny db ρ ds := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [orList, evalAny]
    | cons c' cs =>
      simp only [orList, SqlB.eval_or, ih]
      rfl

theorem conj_eval (db : DB) (ρ : BEnv) (b : SqlB) : evalAll db ρ b.conj = b.eval db ρ := by
  induction b with
  | and a b iha ihb => simp [SqlB.conj, evalAll_append, iha, ihb]
  | tt => rfl
  | _ => simp [SqlB.conj, evalAll]

theorem disj_eval (db : DB) (ρ : BEnv) (b : SqlB) : evalAny db ρ b.disj = b.eval db ρ := by
  induction b with
  | or a b iha ihb => simp [SqlB.disj, evalAny_append, iha, ihb]
  | ff => rfl
  | _ => simp [SqlB.disj, evalAny]

theorem mkAnd_sound (db : DB) (ρ : BEnv) (a b : SqlB) :
    (mkAnd a b).eval db ρ = (a.eval db ρ).and (b.eval db ρ) := by
  rw [← conj_eval db ρ a, ← conj_eval db ρ b, ← evalAll_append]
  simp only [mkAnd]
  split
  · rename_i h
    rw [evalAll_ff db ρ (by simpa using h)]
    rfl
  · exact andList_eval db ρ _

theorem mkOr_sound (db : DB) (ρ : BEnv) (a b : SqlB) :
    (mkOr a b).eval db ρ = (a.eval db ρ).or (b.eval db ρ) := by
  rw [← disj_eval db ρ a, ← disj_eval db ρ b, ← evalAny_append]
  simp only [mkOr]
  split
  · rename_i h
    rw [evalAny_tt db ρ (by simpa using h)]
    rfl
  · exact orList_eval db ρ _

theorem mkNot_sound (db : DB) (ρ : BEnv) (a : SqlB) :
    (mkNot a).eval db ρ = (a.eval db ρ).not := by
  cases a <;> simp [mkNot] <;> rfl

theorem inChain_eval (db : DB) (ρ : BEnv) (x : Term) (ys : List Term) :
    evalAny db ρ (ys.map (fun y => SqlB.cmp x .eq y)) = Val.in3 (x.eval ρ) (ys.map (·.eval ρ)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [evalAny, List.map_cons, List.foldr_cons, Val.in3] at ih ⊢
    rw [ih]
    rfl

theorem norm_sound (db : DB) : ∀ (b : SqlB) (ρ : BEnv), (norm b).eval db ρ = b.eval db ρ := by
  intro b
  induction b with
  | and a b iha ihb => intro ρ; simp [norm, mkAnd_sound, iha, ihb]
  | or a b iha ihb => intro ρ; simp [norm, mkOr_sound, iha, ihb]
  | not a iha => intro ρ; simp [norm, mkNot_sound, iha]
  | exist t c ih =>
    intro ρ
    simp only [norm]
    split
    · rename_i h
      have : ∀ ρ', c.eval db ρ' = .ff := fun ρ' => by rw [← ih ρ', h]; rfl
      have hany : ((db t).any fun _ => false) = false := by
        induction db t with
        | nil => rfl
        | cons x xs _ => simp
      simp [this, hany]
    · simp [ih]
  | inList x ys => intro ρ; simp [norm, orList_eval, inChain_eval]
  | _ => intro ρ; rfl

theorem assumeViewer_sound (db : DB) :
    ∀ (b : SqlB) (ρ : BEnv), ρ.viewerId ≠ .null → (assumeViewer b).eval db ρ = b.eval db ρ := by
  intro b
  induction b with
  | and a b iha ihb => intro ρ h; simp [assumeViewer, iha ρ h, ihb ρ h]
  | or a b iha ihb => intro ρ h; simp [assumeViewer, iha ρ h, ihb ρ h]
  | not a iha => intro ρ h; simp [assumeViewer, iha ρ h]
  | exist t c ih =>
    intro ρ h
    have : ∀ r, (assumeViewer c).eval db (ρ.push r) = c.eval db (ρ.push r) := fun r => ih _ h
    simp [assumeViewer, this]
  | viewerPresent => intro ρ h; simp [assumeViewer, h]
  | _ => intro ρ _; rfl

/-- If `check` accepts, the emitted boolean means what the lowering means. -/
theorem check_sound {l : Lowered} {e : SqlB} (h : check l e = true) :
    ∃ g, l = .sql g ∧ ∀ db ρ, e.eval db ρ = g.eval db ρ := by
  cases l with
  | residual => simp [check] at h
  | sql g =>
    refine ⟨g, rfl, fun db ρ => ?_⟩
    simp only [check, decide_eq_true_eq] at h
    rw [← norm_sound db e ρ, ← norm_sound db g ρ, h]

theorem checkViewer_sound {l : Lowered} {e : SqlB} (h : checkViewer l e = true) :
    ∃ g, l = .sql g ∧ ∀ db ρ, ρ.viewerId ≠ .null → e.eval db ρ = g.eval db ρ := by
  cases l with
  | residual => simp [checkViewer] at h
  | sql g =>
    refine ⟨g, rfl, fun db ρ hv => ?_⟩
    simp only [checkViewer, decide_eq_true_eq] at h
    rw [← norm_sound db e ρ, ← h, norm_sound, assumeViewer_sound db g ρ hv]

/-! ## Rule variables and SQL rows -/

/-- A term reads only the first `d` local rows. -/
def Term.bound (d : Nat) : Term → Bool
  | .loc k _ => decide (k < d)
  | _ => true

theorem Term.eval_push {t : Term} {ρ : BEnv} (h : t.bound ρ.locals.length = true) (r : Row) :
    t.eval (ρ.push r) = t.eval ρ := by
  cases t with
  | loc k c =>
    simp only [Term.bound, decide_eq_true_eq] at h
    simp [Term.eval, BEnv.push, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | _ => rfl

theorem Term.bound_succ {t : Term} {d : Nat} (h : t.bound d = true) : t.bound (d + 1) = true := by
  cases t with
  | loc k c =>
    simp only [Term.bound, decide_eq_true_eq] at h ⊢
    omega
  | _ => rfl

@[simp] theorem Row.col_single (c : Col) (x : Val) : Row.col [(c, x)] c = x := by
  simp [Row.col]

@[simp] theorem BEnv.push_last (ρ : BEnv) (r : Row) :
    (ρ.push r).locals.getD ρ.locals.length [] = r := by
  simp [BEnv.push, List.getD_eq_getElem?_getD]

@[simp] theorem BEnv.push_length (ρ : BEnv) (r : Row) :
    (ρ.push r).locals.length = ρ.locals.length + 1 := by
  simp [BEnv.push]

/-- A row of a database that satisfies the schema satisfies its table's
column constraints. -/
theorem Schema.WF.rowOK_of_mem {S : Schema} {db : DB} (hwf : S.WF db) (t : Table) {r : Row}
    (hr : r ∈ db t) : S.RowOK db t r := by
  cases htd : S.table? t with
  | some td => exact hwf.rowOK htd hr
  | none =>
    refine ⟨fun c k h => ?_, fun c target h => ?_⟩
    · simp [Schema.colInfo, htd] at h
    · simp [Schema.refOf, Schema.colInfo, htd] at h

/-- A statement's environment carries the world's viewer and constants. -/
def Agree (S : Schema) (w : World) (ρ : BEnv) : Prop :=
  ρ.viewerId = w.viewer.id S ∧ ρ.viewerRow = w.viewer.row ∧ ρ.consts = w.consts

theorem Agree.push {S : Schema} {w : World} {ρ : BEnv} (h : Agree S w ρ) (r : Row) :
    Agree S w (ρ.push r) := h

/-- A binding describes a rule's row in a statement's environment. -/
def VBind.ok (S : Schema) (db : DB) (ρ : BEnv) (b : VBind) (row : Row) : Prop :=
  match b with
  | .row .subj t => row = ρ.subj ∧ S.RowOK db t row
  | .row (.loc k) t => ρ.locals[k]? = some row ∧ S.RowOK db t row
  | .id term nn t =>
    row.col S.idCol = term.eval ρ ∧ term.bound ρ.locals.length = true
      ∧ (nn = true → term.eval ρ ≠ .null)
      ∧ (term.eval ρ ≠ .null → ∃ p ∈ db t, p.col S.idCol = term.eval ρ)

def Rel (S : Schema) (db : DB) (σ : List VBind) (rows : List Row) (ρ : BEnv) : Prop :=
  σ.length = rows.length ∧ ∀ i b, σ[i]? = some b → VBind.ok S db ρ b (rows.getD i [])

theorem VBind.ok_push {S : Schema} {db : DB} {ρ : BEnv} {b : VBind} {row : Row}
    (h : VBind.ok S db ρ b row) (r : Row) : VBind.ok S db (ρ.push r) b row := by
  cases b with
  | row rr t =>
    cases rr with
    | subj => exact h
    | loc k =>
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, h2⟩
      have hlt : k < ρ.locals.length := (List.getElem?_eq_some_iff.mp h1).1
      simp [BEnv.push, List.getElem?_append_left hlt, h1]
  | id term nn t =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Term.eval_push h2]; exact h1
    · rw [BEnv.push_length]; exact Term.bound_succ h2
    · rw [Term.eval_push h2]; exact h3
    · rw [Term.eval_push h2]; exact h4

theorem Rel.push {S : Schema} {db : DB} {σ : List VBind} {rows : List Row} {ρ : BEnv}
    (h : Rel S db σ rows ρ) (r : Row) : Rel S db σ rows (ρ.push r) :=
  ⟨h.1, fun i b hb => VBind.ok_push (h.2 i b hb) r⟩

theorem Rel.snoc {S : Schema} {db : DB} {σ : List VBind} {rows : List Row} {ρ : BEnv}
    (h : Rel S db σ rows ρ) {t : Table} {r : Row} (hr : S.RowOK db t r) :
    Rel S db (σ ++ [.row (.loc ρ.locals.length) t]) (rows ++ [r]) (ρ.push r) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i b hb
  by_cases hi : i < σ.length
  · rw [List.getElem?_append_left hi] at hb
    have := VBind.ok_push (h.2 i b hb) r
    have hi' : i < rows.length := h.1 ▸ hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi'] using this
  · have hi' : i = σ.length := by
      have : i < (σ ++ [VBind.row (.loc ρ.locals.length) t]).length :=
        (List.getElem?_eq_some_iff.mp hb).1
      simp at this
      omega
    subst hi'
    simp at hb
    subst hb
    have hget : (rows ++ [r]).getD σ.length [] = r := by
      rw [h.1]
      simp [List.getD_eq_getElem?_getD]
    rw [hget]
    exact ⟨by simp [BEnv.push], hr⟩

theorem Rel.single {S : Schema} {db : DB} {ρ : BEnv} {b : VBind} {row : Row}
    (hb : VBind.ok S db ρ b row) : Rel S db [b] [row] ρ := by
  refine ⟨rfl, ?_⟩
  intro i b' hb'
  cases i with
  | zero =>
    simp at hb'
    subst hb'
    simpa using hb
  | succ i => simp at hb'

theorem Rel.cons {S : Schema} {db : DB} {σ : List VBind} {rows : List Row} {ρ : BEnv}
    {b : VBind} {row : Row} (hb : VBind.ok S db ρ b row) (h : Rel S db σ rows ρ) :
    Rel S db (b :: σ) (row :: rows) ρ := by
  refine ⟨by simp [h.1], ?_⟩
  intro i b' hb'
  cases i with
  | zero =>
    simp at hb'
    subst hb'
    simpa using hb
  | succ i =>
    simp at hb'
    simpa using h.2 i b' hb'

theorem Rel.nil {S : Schema} {db : DB} {ρ : BEnv} : Rel S db [] [] ρ :=
  ⟨rfl, fun i b hb => by simp at hb⟩

/-! ## Scalars and arguments -/

/-- What the theorems assume of a request: the database satisfies the schema,
a signed-in viewer is a user row, and constants have their declared
nullability. -/
structure Fits (S : Schema) (w : World) : Prop where
  wf : S.WF w.db
  viewer : S.ViewerOK w.db w.viewer
  consts : S.ConstsOK w.consts

theorem Schema.WF.pk_of_isRowTable {S : Schema} {db : DB} (hwf : S.WF db) {t : Table}
    (h : S.isRowTable t = true) :
    (db t).Pairwise fun r s => (r.col S.idCol).same (s.col S.idCol) = false := by
  simp only [Schema.isRowTable] at h
  split at h
  · rename_i td htd
    have hmem : td ∈ S.tables := List.mem_of_find?_eq_some htd
    have hname : td.name = t := by
      have := List.find?_some htd
      simpa using this
    have hpk := hwf.pk td hmem
    rw [hname] at hpk
    cases hk : td.kind <;> simp [hk] at h <;> simpa [Schema.pk, hk] using hpk
  · cases h

/-- With unique ids, the row with a given id is found by `getRow`. -/
theorem getRow_of_mem {S : Schema} {db : DB} {t : Table} {p : Row} {x : Val}
    (hpk : (db t).Pairwise fun r s => (r.col S.idCol).same (s.col S.idCol) = false)
    (hp : p ∈ db t) (hid : p.col S.idCol = x) (hx : x ≠ .null) : getRow S db t x = some p := by
  unfold getRow
  generalize db t = l at hpk hp
  induction l with
  | nil => cases hp
  | cons a l ih =>
    rw [List.pairwise_cons] at hpk
    have hpm : (Val.eq3 (p.col S.idCol) x).isTrue = true := by simp [hid, hx]
    by_cases hm : (Val.eq3 (a.col S.idCol) x).isTrue = true
    · simp only [List.find?_cons, hm]
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exfalso
        have h1 := hpk.1 p hp'
        simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at hm
        rw [← hid] at hm
        rw [hm.2] at h1
        cases h1
    · have hm' : (Val.eq3 (a.col S.idCol) x).isTrue = false := by simpa using hm
      simp only [List.find?_cons, hm']
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd hpm hm
      · exact ih hpk.2 hp'

theorem trT_sound {S : Schema} {w : World} (hf : Fits S w) {σ : List VBind} {rows : List Row}
    {ρ : BEnv} (hag : Agree S w ρ) (hrel : Rel S w.db σ rows ρ)
    {t : NT} {term : Term} {nn : Bool} {k : ColKind} (h : trT S σ t = some (term, nn, k)) :
    term.eval ρ = t.eval S w rows ∧ term.bound ρ.locals.length = true
      ∧ (nn = true → (w.viewer.isSome = true ∨ t.usesViewer = false) →
          t.eval S w rows ≠ .null)
      ∧ (∀ target, k = .ref target → t.eval S w rows ≠ .null →
          ∃ p ∈ w.db target, p.col S.idCol = t.eval S w rows) := by
  cases t with
  | col v c =>
    simp only [trT] at h
    split at h
    · rename_i r tb hσ
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨nn', k'⟩, hci, rfl, rfl, rfl⟩ := h
      have hok := hrel.2 v _ hσ
      cases r with
      | subj =>
        obtain ⟨h1, h2⟩ := hok
        refine ⟨by simp only [Term.eval, RowRef.col, NT.eval]; rw [h1], rfl, ?_, ?_⟩
        · intro hnn _
          subst hnn
          exact h2.1 c k' hci
        · intro target hk hne
          subst hk
          exact h2.2 c target (by simp [Schema.refOf, hci]) hne
      | loc j =>
        obtain ⟨h1, h2⟩ := hok
        have hlt : j < ρ.locals.length := (List.getElem?_eq_some_iff.mp h1).1
        refine ⟨?_, by simpa [Term.bound, RowRef.col] using hlt, ?_, ?_⟩
        · simp [Term.eval, RowRef.col, NT.eval, List.getD_eq_getElem?_getD, h1]
        · intro hnn _
          subst hnn
          exact h2.1 c k' hci
        · intro target hk hne
          subst hk
          exact h2.2 c target (by simp [Schema.refOf, hci]) hne
    · rename_i term' nn' tb hσ
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3, h4⟩ := hrel.2 v _ hσ
        subst hc
        refine ⟨by simp only [NT.eval]; exact h1.symm, h2, ?_, ?_⟩
        · intro hnn _
          simp only [NT.eval]
          rw [h1]
          exact h3 hnn
        · intro target hk hne
          cases hk
          simp only [NT.eval, h1] at hne ⊢
          exact h4 hne
      · cases h
    · cases h
  | viewerId =>
    simp only [trT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨by simp [Term.eval, NT.eval, hag.1], rfl, ?_, fun _ hk => by cases hk⟩
    intro _ hv
    rcases hv with hv | hv
    · cases hvw : w.viewer with
      | none => simp [hvw] at hv
      | some u => simpa [NT.eval, Viewer.id, hvw] using (hf.viewer u hvw).1
    · simp [NT.usesViewer] at hv
  | viewerCol c =>
    simp only [trT] at h
    split at h
    · rename_i u hu
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨nn', k'⟩, hci, rfl, rfl, rfl⟩ := h
      refine ⟨by simp [Term.eval, NT.eval, hag.2.1], rfl, ?_, ?_⟩
      · intro hnn hv
        subst hnn
        rcases hv with hv | hv
        · cases hvw : w.viewer with
          | none => simp [hvw] at hv
          | some row =>
            obtain ⟨_, t, ht, hmem⟩ := hf.viewer row hvw
            rw [hu] at ht
            cases ht
            simpa [NT.eval, Viewer.row, hvw] using (hf.wf.rowOK_of_mem u hmem).1 c k' hci
        · simp [NT.usesViewer] at hv
      · intro target hk hne
        subst hk
        cases hvw : w.viewer with
        | none => simp [NT.eval, Viewer.row, hvw] at hne
        | some row =>
          obtain ⟨_, t, ht, hmem⟩ := hf.viewer row hvw
          rw [hu] at ht
          cases ht
          simp only [NT.eval, Viewer.row, hvw] at hne ⊢
          exact (hf.wf.rowOK_of_mem u hmem).2 c target (by simp [Schema.refOf, hci]) hne
    · cases h
  | lit x =>
    simp only [trT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, fun _ _ => x.val_ne_null, fun _ hk => ?_⟩
    cases x <;> simp [Lit.kind] at hk
  | const i =>
    simp only [trT] at h
    split at h
    · rename_i d hd
      cases hk : d.kind with
      | ref _ => simp [hk] at h
      | _ =>
        simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨by simp [Term.eval, NT.eval, hag.2.2], rfl, ?_, fun _ hkr => by cases hkr⟩
        intro hnn _
        exact hf.consts i d hd (by simpa using hnn)
    · cases h

theorem trArgs_sound {S : Schema} {w : World} (hf : Fits S w) {σ : List VBind}
    {rows : List Row} {ρ : BEnv} (hag : Agree S w ρ) (hrel : Rel S w.db σ rows ρ) :
    ∀ {args : List NArg} {σ' : List VBind},
      (w.viewer.isSome = true ∨ args.any (·.usesViewer) = false) →
      trArgs S σ args = some σ' → Rel S w.db σ' (args.map (·.eval S w rows)) ρ := by
  intro args
  induction args with
  | nil =>
    intro σ' _ h
    simp only [trArgs, Option.some.injEq] at h
    subst h
    exact Rel.nil
  | cons a as ih =>
    intro σ' hv h
    simp only [trArgs] at h
    split at h
    · rename_i b bs hb hbs
      simp only [Option.some.injEq] at h
      subst h
      have hv' : w.viewer.isSome = true ∨ as.any (·.usesViewer) = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [List.any_cons, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.2
      have hrest := ih hv' hbs
      simp only [List.map_cons]
      refine Rel.cons ?_ hrest
      cases a with
      | row v =>
        simp only [trArg] at hb
        simpa [NArg.eval] using hrel.2 v b hb
      | idOf t tbl =>
        simp only [trArg] at hb
        split at hb
        · rename_i term target ht
          split at hb
          · rename_i hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            obtain ⟨rfl, hrt⟩ := hchk
            simp only [Option.some.injEq] at hb
            subst hb
            obtain ⟨h1, h2, h3, h4⟩ := trT_sound hf hag hrel ht
            have hvt : w.viewer.isSome = true ∨ t.usesViewer = false := by
              rcases hv with hv | hv
              · exact Or.inl hv
              · simp only [List.any_cons, Bool.or_eq_false_iff] at hv
                exact Or.inr hv.1
            have hnn : t.eval S w rows ≠ .null := h3 rfl hvt
            obtain ⟨p, hpm, hpid⟩ := h4 target rfl hnn
            have hget : getRow S w.db target (t.eval S w rows) = some p :=
              getRow_of_mem (hf.wf.pk_of_isRowTable hrt) hpm hpid hnn
            refine ⟨by simp [NArg.eval, hget, hpid, h1], h2,
              fun _ => by rw [h1]; exact hnn,
              fun _ => ⟨p, hpm, by rw [h1]; exact hpid⟩⟩
          · cases hb
        · cases hb
    · cases h

/-! ## Conditions -/

theorem any_congr_mem {α} {l : List α} {f g : α → Bool} (h : ∀ r ∈ l, f r = g r) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (List.mem_cons_self), ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]

theorem memberSql_sound {S : Schema} {w : World} (hf : Fits S w) {σ : List VBind}
    {rows : List Row} {ρ : BEnv} (hag : Agree S w ρ) (hrel : Rel S w.db σ rows ρ)
    {m : Table} {wantTag : Bool} {a : NT} {b : SqlB}
    (h : memberSql S σ m wantTag a ρ.locals.length = some b) :
    b.eval w.db ρ = .ofBool (attached S w.db m (a.eval S w rows)) := by
  simp only [memberSql] at h
  split at h
  · rename_i a' k ht
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, _⟩ := trT_sound hf hag hrel ht
      have hterm : ∀ r, a'.eval (ρ.push r) = a.eval S w rows := fun r => by
        rw [Term.eval_push h2, h1]
      simp only [SqlB.eval_exist, SqlB.eval_cmp, attached, Val.eq3]
      congr 1
      apply any_congr_mem
      intro r _
      rw [hterm r]
      show (CmpOp.eq.eval (((ρ.push r).locals.getD ρ.locals.length []).col S.entityIdCol)
        _).isTrue = _
      rw [BEnv.push_last]
    · cases h
  · cases h

theorem tr_sound {S : Schema} {w : World} (hf : Fits S w) :
    ∀ (c : NE) {σ : List VBind} {rows : List Row} {ρ : BEnv} {q : SqlB},
      Agree S w ρ → Rel S w.db σ rows ρ →
      (w.viewer.isSome = true ∨ c.usesViewer = false) →
      tr S c σ ρ.locals.length = some q →
      q.eval w.db ρ = .ofBool (c.eval S w rows) := by
  intro c
  induction c with
  | tt =>
    intro σ rows ρ q _ _ _ h
    simp only [tr, Option.some.injEq] at h
    subst h
    rfl
  | ff =>
    intro σ rows ρ q _ _ _ h
    simp only [tr, Option.some.injEq] at h
    subst h
    rfl
  | cmp op a b =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i a' na ka b' nb kb ha hb
      obtain ⟨ea, _, nna, _⟩ := trT_sound hf hag hrel ha
      obtain ⟨eb, _, nnb, _⟩ := trT_sound hf hag hrel hb
      have hva : w.viewer.isSome = true ∨ a.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.1
      have hvb : w.viewer.isSome = true ∨ b.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.2
      have both : na = true → nb = true →
          ∀ op : CmpOp, op.eval (a'.eval ρ) (b'.eval ρ)
            = .ofBool (op.holds (a.eval S w rows) (b.eval S w rows)) := by
        intro h1 h2 op
        rw [ea, eb]
        exact CmpOp.eval_of_ne_null (nna h1 hva) (nnb h2 hvb)
      cases op with
      | eq =>
        simp only [cmpSql, Option.some.injEq] at h
        subst h
        cases na <;> cases nb <;>
          first
          | exact both rfl rfl .eq
          | simp [NE.eval, ea, eb, CmpOp.holds]
      | ne =>
        simp only [cmpSql, Option.some.injEq] at h
        subst h
        cases na <;> cases nb <;>
          first
          | exact both rfl rfl .ne
          | simp [NE.eval, ea, eb, CmpOp.holds]
      | is => simp [cmpSql] at h
      | isNot => simp [cmpSql] at h
      | lt =>
        simp only [cmpSql] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at h
          subst h
          exact both hc.1.1.1 hc.1.1.2 .lt
        · cases h
      | le =>
        simp only [cmpSql] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at h
          subst h
          exact both hc.1.1.1 hc.1.1.2 .le
        · cases h
      | gt =>
        simp only [cmpSql] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at h
          subst h
          exact both hc.1.1.1 hc.1.1.2 .gt
        · cases h
      | ge =>
        simp only [cmpSql] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at h
          subst h
          exact both hc.1.1.1 hc.1.1.2 .ge
        · cases h
    · cases h
  | isNone a neg =>
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    split at h
    · rename_i a' nn k ha
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ea, _, _⟩ := trT_sound hf hag hrel ha
      simp [NE.eval, ea]
    · cases h
  | truthy a =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i a' k ha
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨ea, _, nna, _⟩ := trT_sound hf hag hrel ha
        have hne := nna rfl (by simpa [NE.usesViewer] using hv)
        simp only [SqlB.eval_truthy, NE.eval, ea]
        exact Val.eq3_of_ne_null hne (by simp)
      · cases h
    · cases h
  | and a b iha ihb =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h
      subst h
      have hva : w.viewer.isSome = true ∨ a.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.1
      have hvb : w.viewer.isSome = true ∨ b.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.2
      simp [NE.eval, iha hag hrel hva ha, ihb hag hrel hvb hb]
    · cases h
  | or a b iha ihb =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h
      subst h
      have hva : w.viewer.isSome = true ∨ a.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.1
      have hvb : w.viewer.isSome = true ∨ b.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.2
      simp [NE.eval, iha hag hrel hva ha, ihb hag hrel hvb hb]
    · cases h
  | not a iha =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i a' ha
      simp only [Option.some.injEq] at h
      subst h
      simp [NE.eval, iha hag hrel (by simpa [NE.usesViewer] using hv) ha]
    · cases h
  | has tag a =>
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    simpa [NE.eval] using memberSql_sound hf hag hrel h
  | present comp a =>
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    simpa [NE.eval] using memberSql_sound hf hag hrel h
  | any t c ih =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · split at h
      · rename_i c' hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [SqlB.eval_exist, NE.eval]
        congr 1
        apply any_congr_mem
        intro r hr
        have hc' : tr S c (σ ++ [.row (.loc ρ.locals.length) t]) (ρ.push r).locals.length
            = some c' := by
          rw [BEnv.push_length]
          exact hc
        rw [ih (hag.push r) (hrel.snoc (hf.wf.rowOK_of_mem t hr))
          (by simpa [NE.usesViewer] using hv) hc']
        simp
      · cases h
    · cases h
  | call args body ih =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i σ' hargs
      have hv2 : w.viewer.isSome = true ∨ args.any (·.usesViewer) = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.1
      have hv3 : w.viewer.isSome = true ∨ body.usesViewer = false := by
        rcases hv with hv | hv
        · exact Or.inl hv
        · simp only [NE.usesViewer, Bool.or_eq_false_iff] at hv
          exact Or.inr hv.2
      simpa [NE.eval] using ih hag (trArgs_sound hf hag hrel hv2 hargs) hv3 h
    · cases h
  | other i =>
    intro σ rows ρ q _ _ _ h
    simp [tr] at h

/-! ## Rules -/

theorem any_false_of {α} {l : List α} {f : α → Bool} (h : ∀ r, f r = false) : l.any f = false := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [h x, ih]

/-- A conjunction that compares with the viewer id by `=` is not true for a
public request. -/
theorem rejects_sound {db : DB} {c : SqlB} {ρ : BEnv} (h : rejects c = true)
    (hv : ρ.viewerId = .null) : (c.eval db ρ).isTrue = false := by
  induction c with
  | cmp a op b =>
    simp only [rejects, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    rcases h with h | h
    · cases a <;> simp [Term.isViewer] at h
      simp [Term.eval, hv, CmpOp.eval]
    · cases b <;> simp [Term.isViewer] at h
      simp [Term.eval, hv, CmpOp.eval]
  | and a b iha ihb =>
    simp only [rejects, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [iha h]
    · simp [ihb h]
  | _ => simp [rejects] at h

theorem viewerId_ne_null {S : Schema} {w : World} {ρ : BEnv} (hf : Fits S w) (hag : Agree S w ρ) :
    decide (ρ.viewerId ≠ .null) = w.viewer.isSome := by
  rw [hag.1]
  cases hvw : w.viewer with
  | none => simp [Viewer.id]
  | some u => simp [Viewer.id, (hf.viewer u hvw).1]

/-- A rule's guarded body is definite and says whether the rule's audience
and condition hold. -/
theorem ruleSql_sound {S : Schema} {w : World} (hf : Fits S w) {r : Rule} {bnd : VBind}
    {row : Row} {ρ : BEnv} {q : SqlB} (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row)
    (h : ruleSql S r bnd ρ.locals.length = some q) :
    q.eval w.db ρ = .ofBool ((r.audience = .pub || w.viewer.isSome) && r.holds S w row) := by
  simp only [ruleSql] at h
  simp only [Rule.holds]
  cases hc : r.cond with
  | none =>
    simp only [hc, Option.some.injEq] at h
    subst h
    cases haud : r.audience with
    | viewer => simp [viewerId_ne_null hf hag]
    | pub => simp
  | some c =>
    simp only [hc] at h
    split at h
    · cases h
    · rename_i hpub
      split at h
      · cases h
      · rename_i body hbody
        simp only [Option.some.injEq] at h
        subst h
        have hrel : Rel S w.db [bnd] [row] ρ := Rel.single hok
        cases haud : r.audience with
        | pub =>
          have hnu : c.usesViewer = false := by simpa [haud] using hpub
          have hb := tr_sound hf c hag hrel (Or.inr hnu) hbody
          simp [norm_sound, hb]
        | viewer =>
          cases hvw : w.viewer with
          | some u =>
            have hb := tr_sound hf c hag hrel (Or.inl (by simp [hvw])) hbody
            have hvp : decide (ρ.viewerId ≠ .null) = true := by
              rw [viewerId_ne_null hf hag, hvw]
              rfl
            split <;> simp [norm_sound, hb, hvp]
          | none =>
            have hvn : ρ.viewerId = .null := by
              rw [hag.1, hvw]
              rfl
            by_cases hrej : viewerNullRejecting (norm body) = true
            · simp only [hrej, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
              cases hnb : norm body with
              | exist t c' =>
                rw [hnb] at hrej
                simp only [viewerNullRejecting] at hrej
                have : ∀ r, (c'.eval w.db (ρ.push r)).isTrue = false :=
                  fun r => rejects_sound hrej hvn
                simp [any_false_of this]
              | _ =>
                rw [hnb] at hrej
                simp [viewerNullRejecting] at hrej
            · simp [hrej, hvn]

theorem rulesSql_sound {S : Schema} {w : World} (hf : Fits S w) {eff : Effect} {a : Action}
    {bnd : VBind} {row : Row} {ρ : BEnv} (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row) :
    ∀ {rules : List Rule} {qs : List SqlB},
      rulesSql S eff a bnd ρ.locals.length rules = some qs →
      evalAny w.db ρ qs
        = .ofBool (rules.any (fun r => decide (r.effect = eff) && r.fires S w a row)) := by
  intro rules
  induction rules with
  | nil =>
    intro qs h
    simp only [rulesSql, Option.some.injEq] at h
    subst h
    rfl
  | cons r rs ih =>
    intro qs h
    simp only [rulesSql] at h
    split at h
    · rename_i hsel
      split at h
      · rename_i q qs' hq hqs
        simp only [Option.some.injEq] at h
        subst h
        have h1 := ruleSql_sound hf hag hok hq
        have h2 := ih hqs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsel
        simp only [evalAny, List.foldr_cons] at h2 ⊢
        rw [h1, h2]
        have hmem : a ∈ r.actions := by simpa using hsel.2
        simp [Rule.fires, hsel.1, hmem]
      · cases h
    · rename_i hsel
      rw [ih h]
      have hno : (decide (r.effect = eff) && r.fires S w a row) = false := by
        by_cases he : r.effect = eff
        · have hnm : a ∉ r.actions := by simpa [he] using hsel
          simp [Rule.fires, hnm]
        · simp [he]
      simp [hno]

/-- The own rules of a table as SQL are definite and equal its own rules'
meaning. -/
theorem ownSql_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {t : Table}
    {a : Action} {bnd : VBind} {row : Row} {ρ : BEnv} {q : SqlB} (hag : Agree S w ρ)
    (hok : VBind.ok S w.db ρ bnd row) (h : ownSql S R t a bnd ρ.locals.length = some q) :
    q.eval w.db ρ = .ofBool (own S R w t a row) := by
  simp only [ownSql] at h
  cases hp : R.policy? t with
  | none =>
    simp only [hp, Option.some.injEq] at h
    subst h
    simp [own, hp]
  | some p =>
    simp only [hp] at h
    split at h
    · rename_i al fb hal hfb
      simp only [Option.some.injEq] at h
      subst h
      have ha := rulesSql_sound hf hag hok hal
      have hb := rulesSql_sound hf hag hok hfb
      simp only [own, hp, PolicyDef.allows]
      split
      · rename_i hemp
        have hnil : fb = [] := by simpa using hemp
        subst hnil
        have hb' : (p.rules.any fun r => decide (r.effect = .forbid) && r.fires S w a row)
            = false := by
          simpa [evalAny] using hb.symm
        rw [orList_eval, ha, hb']
        simp
      · simp [orList_eval, ha, hb]
    · cases h

theorem withOwn_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {t : Table}
    {a : Action} {bnd : VBind} {row : Row} {ρ : BEnv} {parent q : SqlB} {P : Bool}
    (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row)
    (hp : parent.eval w.db ρ = .ofBool P)
    (h : withOwn S R t a bnd ρ.locals.length parent = some q) :
    q.eval w.db ρ = .ofBool (P && ownOrInherit S R w t a row) := by
  simp only [withOwn] at h
  cases hpol : R.policy? t with
  | none =>
    simp only [hpol, Option.some.injEq] at h
    subst h
    simp [ownOrInherit, hpol, hp]
  | some p =>
    simp only [hpol, Option.map_eq_some_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    have := ownSql_sound hf hag hok ho
    simp [hp, this, ownOrInherit, own, hpol]

/-! ## A parent's question by id -/

theorem Schema.colInfo_id_of_isRowTable {S : Schema} {t : Table} (h : S.isRowTable t = true) :
    S.colInfo t S.idCol = some (true, .id) := by
  simp only [Schema.isRowTable] at h
  split at h
  · rename_i td htd
    cases hk : td.kind with
    | scope => simp [Schema.colInfo, htd, hk]
    | entity sc => cases sc <;> simp [Schema.colInfo, htd, hk]
    | component target => simp [hk] at h
    | tag target => simp [hk] at h
  · cases h

/-- With unique ids, an `EXISTS` on the id is the question on the row
`getRow` finds. -/
theorem any_id_eq_rowQ {S : Schema} {db : DB} {t : Table}
    (hpk : (db t).Pairwise fun r s => (r.col S.idCol).same (s.col S.idCol) = false)
    (x : Val) (Q : Row → Bool) :
    (db t).any (fun r => (Val.eq3 (r.col S.idCol) x).isTrue && Q r) = rowQ S db t x Q := by
  unfold rowQ getRow
  generalize db t = l at hpk
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hpk
    by_cases hm : (Val.eq3 (a.col S.idCol) x).isTrue = true
    · simp only [List.find?_cons, hm]
      have hrest : (l.any fun r => (Val.eq3 (r.col S.idCol) x).isTrue && Q r) = false := by
        apply List.any_eq_false.mpr
        intro s hs
        have h1 := hpk.1 s hs
        have hm2 := hm
        simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at hm2
        intro hcon
        simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at hcon
        have h2 : (a.col S.idCol).same (s.col S.idCol) = true :=
          Val.same_trans hm2.2 (by rw [Val.same_symm]; exact hcon.1.2)
        rw [h2] at h1
        cases h1
      rw [List.any_cons, hrest, hm]
      simp
    · have hm' : (Val.eq3 (a.col S.idCol) x).isTrue = false := by simpa using hm
      simp only [List.find?_cons, List.any_cons, hm', Bool.false_and, Bool.false_or]
      exact ih hpk.2

/-- A term that reads only the first local rows reads the same whatever
follows them. -/
theorem Term.eval_bound_append {t : Term} (ρ : BEnv) (pre post : List Row)
    (h : t.bound pre.length = true) :
    t.eval { ρ with locals := pre ++ post } = t.eval { ρ with locals := pre } := by
  cases t with
  | loc k c =>
    simp only [Term.bound, decide_eq_true_eq] at h
    simp [Term.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | _ => rfl

/-- A term with local row `d` replaced by the id it holds reads what the
term reads with the row in place. -/
theorem Term.eval_substId {d : Nat} {c : Col} {id : Term} (ρ : BEnv) {pre : List Row}
    (post : List Row) {r : Row} (hpre : pre.length = d) (hid : id.bound d = true)
    (hr : r.col c = id.eval { ρ with locals := pre }) {t : Term} (ht : t.onlyId d c = true) :
    (t.substId d id).eval { ρ with locals := pre ++ post }
      = t.eval { ρ with locals := pre ++ r :: post } := by
  subst hpre
  cases t with
  | loc k c' =>
    simp only [Term.onlyId, Bool.or_eq_true, decide_eq_true_eq] at ht
    simp only [Term.substId]
    by_cases hk : k = pre.length
    · subst hk
      have hc : c' = c := by
        rcases ht with h | h
        · exact absurd rfl h
        · exact h
      subst hc
      rw [ite_eq_left rfl, Term.eval_bound_append ρ pre post hid, ← hr]
      simp [Term.eval, List.getD_eq_getElem?_getD]
    · by_cases hlt : pre.length < k
      · have hget : (pre ++ post)[k - 1]? = (pre ++ r :: post)[k]? := by
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have hk' : k - pre.length = (k - 1 - pre.length) + 1 := by omega
          rw [hk', List.getElem?_cons_succ]
        simp [hk, hlt, Term.eval, List.getD_eq_getElem?_getD, hget]
      · have hlt' : k < pre.length := by omega
        simp [hk, hlt, Term.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
  | _ => rfl

/-- A boolean with local row `d` replaced by the id it holds evaluates as
the boolean with the row in place, when it reads only that id of the row. -/
theorem SqlB.eval_substId {d : Nat} {c : Col} {id : Term} (db : DB) (ρ : BEnv) {pre : List Row}
    {r : Row} (hpre : pre.length = d) (hid : id.bound d = true)
    (hr : r.col c = id.eval { ρ with locals := pre }) :
    ∀ (b : SqlB) (post : List Row), b.onlyId d c = true →
      (b.substId d id).eval db { ρ with locals := pre ++ post }
        = b.eval db { ρ with locals := pre ++ r :: post } := by
  intro b
  induction b with
  | tt => intro post _; rfl
  | ff => intro post _; rfl
  | viewerPresent => intro post _; rfl
  | cmp a op b =>
    intro post h
    simp only [SqlB.onlyId, Bool.and_eq_true] at h
    simp only [SqlB.substId, SqlB.eval_cmp, Term.eval_substId ρ post hpre hid hr h.1,
      Term.eval_substId ρ post hpre hid hr h.2]
  | inList a xs =>
    intro post h
    simp only [SqlB.onlyId, Bool.and_eq_true, List.all_eq_true] at h
    have hxs : (xs.map (·.substId d id)).map (·.eval { ρ with locals := pre ++ post })
        = xs.map (·.eval { ρ with locals := pre ++ r :: post }) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      exact Term.eval_substId ρ post hpre hid hr (h.2 x hx)
    simp only [SqlB.substId, SqlB.eval_inList, Term.eval_substId ρ post hpre hid hr h.1, hxs]
  | truthy a =>
    intro post h
    simp only [SqlB.onlyId] at h
    simp only [SqlB.substId, SqlB.eval_truthy, Term.eval_substId ρ post hpre hid hr h]
  | isNull a neg =>
    intro post h
    simp only [SqlB.onlyId] at h
    simp only [SqlB.substId, SqlB.eval_isNull, Term.eval_substId ρ post hpre hid hr h]
  | exist t b ih =>
    intro post h
    simp only [SqlB.onlyId] at h
    simp only [SqlB.substId, SqlB.eval_exist]
    congr 1
    apply any_congr_mem
    intro x _
    have hx := ih (post ++ [x]) h
    simp only [BEnv.push, List.append_assoc, List.cons_append]
    rw [hx]
  | and a b iha ihb =>
    intro post h
    simp only [SqlB.onlyId, Bool.and_eq_true] at h
    simp only [SqlB.substId, SqlB.eval_and, iha post h.1, ihb post h.2]
  | or a b iha ihb =>
    intro post h
    simp only [SqlB.onlyId, Bool.and_eq_true] at h
    simp only [SqlB.substId, SqlB.eval_or, iha post h.1, ihb post h.2]
  | not a iha =>
    intro post h
    simp only [SqlB.onlyId] at h
    simp only [SqlB.substId, SqlB.eval_not, iha post h]

theorem byId_sound {S : Schema} {w : World} (hf : Fits S w) {t : Table}
    {qf : VBind → Nat → Option SqlB} {Q : Row → Bool}
    (hq : ∀ {bnd : VBind} {row : Row} {ρ' : BEnv} {b' : SqlB}, bnd.table = t → Agree S w ρ' →
      VBind.ok S w.db ρ' bnd row → qf bnd ρ'.locals.length = some b' →
      b'.eval w.db ρ' = .ofBool (Q row))
    {id : Term} {ρ : BEnv} {b : SqlB} (hag : Agree S w ρ)
    (hbound : id.bound ρ.locals.length = true) (hnn : id.eval ρ ≠ .null)
    (hpar : ∃ p ∈ w.db t, p.col S.idCol = id.eval ρ)
    (h : byId S t qf id ρ.locals.length = some b) :
    b.eval w.db ρ = .ofBool (rowQ S w.db t (id.eval ρ) Q) := by
  simp only [byId] at h
  split at h
  · rename_i hrt
    have hpk := hf.wf.pk_of_isRowTable hrt
    split at h
    · rename_i b0 hb0
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨p, hp, hpid⟩ := hpar
      rw [hq (bnd := .id id true t) (row := p) rfl hag ⟨hpid, hbound, fun _ => hnn, fun _ => ⟨p, hp, hpid⟩⟩ hb0]
      simp [rowQ, getRow_of_mem hpk hp hpid hnn]
    · split at h
      · rename_i b1 hb1
        have hrow : ∀ r ∈ w.db t, b1.eval w.db (ρ.push r) = .ofBool (Q r) := by
          intro r hr
          have hb1' : qf (.row (.loc ρ.locals.length) t) (ρ.push r).locals.length = some b1 := by
            rw [BEnv.push_length]
            exact hb1
          exact hq (bnd := .row (.loc ρ.locals.length) t) (row := r) rfl (hag.push r)
            ⟨by simp [BEnv.push], hf.wf.rowOK_of_mem t hr⟩ hb1'
        split at h
        · rename_i honly
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨p, hp, hpid⟩ := hpar
          have key := SqlB.eval_substId w.db ρ (pre := ρ.locals) (r := p) rfl hbound hpid
            (norm b1) [] honly
          rw [List.append_nil] at key
          have key' : ((norm b1).substId ρ.locals.length id).eval w.db ρ
              = (norm b1).eval w.db (ρ.push p) := key
          rw [key', norm_sound, hrow p hp]
          simp [rowQ, getRow_of_mem hpk hp hpid hnn]
        · simp only [Option.some.injEq] at h
          subst h
          rw [← any_id_eq_rowQ hpk]
          simp only [SqlB.eval_exist, SqlB.eval_and, SqlB.eval_cmp]
          congr 1
          apply any_congr_mem
          intro r hr
          rw [hrow r hr, Term.eval_push hbound]
          show ((CmpOp.eq.eval (((ρ.push r).locals.getD ρ.locals.length []).col S.idCol)
            (id.eval ρ)).and _).isTrue = _
          rw [BEnv.push_last]
          simp [Val.eq3]
      · cases h
  · cases h

/-! ## Questions -/

/-- What a row binding says about the row it reads. -/
theorem VBind.ok_row {S : Schema} {db : DB} {ρ : BEnv} {r : RowRef} {t : Table} {row : Row}
    (h : VBind.ok S db ρ (.row r t) row) :
    S.RowOK db t row ∧ (∀ c, (r.col c).eval ρ = row.col c)
      ∧ (∀ c, (r.col c).bound ρ.locals.length = true) := by
  cases r with
  | subj =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h2, fun c => by simp [RowRef.col, Term.eval, h1], fun _ => rfl⟩
  | loc k =>
    obtain ⟨h1, h2⟩ := h
    have hlt : k < ρ.locals.length := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨h2, fun c => by simp [RowRef.col, Term.eval, List.getD_eq_getElem?_getD, h1],
      fun c => by simpa [RowRef.col, Term.bound] using hlt⟩

/-- The question on a row of a scope or an entity as SQL is definite and
equals its meaning. -/
theorem tableSql_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {t : Table}
    {a : Action} {bnd : VBind} {row : Row} {ρ : BEnv} {b : SqlB} (hbt : bnd.table = t)
    (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row)
    (h : tableSql S R t a bnd ρ.locals.length = some b) :
    b.eval w.db ρ = .ofBool (tableQ S R w t a row) := by
  simp only [tableSql] at h
  cases htd : S.table? t with
  | none => simp [htd] at h
  | some td =>
    simp only [htd] at h
    cases hk : td.kind with
    | scope =>
      simp only [hk] at h
      simpa [tableQ, htd, hk] using ownSql_sound hf hag hok h
    | component target => simp [hk] at h
    | tag target => simp [hk] at h
    | entity sc =>
      cases sc with
      | none =>
        simp only [hk] at h
        simpa [tableQ, htd, hk] using ownSql_sound hf hag hok h
      | some s =>
        simp only [hk] at h
        cases bnd with
        | id term nn t' => simp at h
        | row r t' =>
          simp only [VBind.table] at hbt
          subst hbt
          simp only at h
          split at h
          · cases h
          · rename_i hne
            split at h
            · cases h
            · rename_i parent hpar
              obtain ⟨hrok, heval, hbound⟩ := VBind.ok_row hok
              have hci : S.colInfo t' S.scopeCol = some (true, .ref s) := by
                simp [Schema.colInfo, htd, hk, hne]
              have hnn : row.col S.scopeCol ≠ .null := hrok.1 _ _ hci
              have href : S.refOf t' S.scopeCol = some s := by simp [Schema.refOf, hci]
              have hparent := byId_sound hf (qf := ownSql S R s (parentAction a))
                (Q := fun p => own S R w s (parentAction a) p)
                (fun _ hag' hok' hq' => ownSql_sound hf hag' hok' hq') hag
                (hbound S.scopeCol) (by rw [heval]; exact hnn)
                (by rw [heval]; exact hrok.2 _ _ href hnn) hpar
              rw [withOwn_sound hf hag hok hparent h]
              simp [tableQ, htd, hk, rowQ, heval]

theorem Schema.isRowTable_of_tableSql {S : Schema} {R : Rules} {t : Table} {a : Action}
    {bnd : VBind} {d : Nat} {b : SqlB} (h : tableSql S R t a bnd d = some b) :
    S.isRowTable t = true := by
  simp only [tableSql] at h
  cases htd : S.table? t with
  | none => simp [htd] at h
  | some td =>
    simp only [htd] at h
    cases hk : td.kind <;> simp [hk] at h <;> simp [Schema.isRowTable, htd, hk]

/-- What a question assumes of the row it is asked about: the row satisfies
the column constraints of its table, and the row of a tag question (the
tagged row) is a row of the database. -/
def Schema.SubjOK (S : Schema) (db : DB) (q : Question) (row : Row) : Prop :=
  S.RowOK db (S.rowTable q.table) row ∧
    (∀ td target, S.table? q.table = some td → td.kind = .tag target → q.own = false →
      row ∈ db target)

/-- A row of a question's table in a database that satisfies the schema. -/
theorem Schema.WF.subjOK {S : Schema} {db : DB} (hwf : S.WF db) {q : Question} {row : Row}
    (hrow : row ∈ db (S.rowTable q.table)) : S.SubjOK db q row := by
  refine ⟨hwf.rowOK_of_mem _ hrow, ?_⟩
  intro td target htd hk _
  simpa [Schema.rowTable, htd, hk] using hrow

/-- **Soundness of the lowering.** For every schema, rules, question,
database satisfying the schema, viewer (signed in or not), and subject row:
if `lower` returns a boolean, it evaluates under SQL's semantics to a
definite true or false, never unknown, equal to the question's meaning. -/
theorem lower_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (h : lower S R q = .sql b) {row : Row} (hrow : S.SubjOK w.db q row)
    {ρ : BEnv} (hag : Agree S w ρ) (hsubj : ρ.subj = row) (hloc : ρ.locals = []) :
    b.eval w.db ρ = .ofBool (meaning S R w q row) := by
  have hq : questionSql S R q = some b := by
    simp only [lower] at h
    split at h
    · rename_i b' hb'
      cases h
      exact hb'
    · cases h
  have hd : ρ.locals.length = 0 := by simp [hloc]
  have hok : VBind.ok S w.db ρ (.row .subj (S.rowTable q.table)) row := ⟨hsubj.symm, hrow.1⟩
  simp only [questionSql] at hq
  cases htd : S.table? q.table with
  | none => simp [htd] at hq
  | some td =>
    simp only [htd] at hq
    rw [← hd] at hq
    by_cases hown : q.own = true
    · simp only [hown, ite_true] at hq
      simpa [meaning, hown] using ownSql_sound hf hag hok hq
    · have hown' : q.own = false := by simpa using hown
      simp only [hown', Bool.false_eq_true, ite_false] at hq
      cases hk : td.kind with
      | scope =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = q.table := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        simpa [meaning, hown', htd, hk] using tableSql_sound hf (t := q.table) rfl hag hok hq
      | entity sc =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = q.table := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        simpa [meaning, hown', htd, hk] using tableSql_sound hf (t := q.table) rfl hag hok hq
      | component target =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = q.table := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        split at hq
        · cases hq
        · rename_i parent hpar
          have hrok : S.RowOK w.db q.table row := by simpa [hrt] using hrow.1
          have hci : S.colInfo q.table S.entityIdCol = some (true, .ref target) := by
            simp [Schema.colInfo, htd, hk]
          have hnn : row.col S.entityIdCol ≠ .null := hrok.1 _ _ hci
          have href : S.refOf q.table S.entityIdCol = some target := by
            simp [Schema.refOf, hci]
          have heval : (Term.subj S.entityIdCol).eval ρ = row.col S.entityIdCol := by
            simp [Term.eval, hsubj]
          have hparent := byId_sound hf
            (qf := tableSql S R target (parentAction q.action))
            (Q := fun p => tableQ S R w target (parentAction q.action) p)
            (fun hbt hag' hok' hq' => tableSql_sound hf hbt hag' hok' hq') hag
            (id := .subj S.entityIdCol) rfl (by rw [heval]; exact hnn)
            (by rw [heval]; exact hrok.2 _ _ href hnn) hpar
          rw [withOwn_sound hf hag hok hparent hq]
          simp [meaning, hown', htd, hk, rowQ, heval]
      | tag target =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = target := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        split at hq
        · cases hq
        · rename_i parent hpar
          have hparent := tableSql_sound hf (t := target) rfl hag hok hpar
          have hirt := Schema.isRowTable_of_tableSql hpar
          have hmem : row ∈ w.db target := hrow.2 td target htd hk hown'
          have hrok : S.RowOK w.db target row := by simpa [hrt] using hrow.1
          have hidnn : row.col S.idCol ≠ .null :=
            hrok.1 _ _ (Schema.colInfo_id_of_isRowTable hirt)
          have hget : getRow S w.db target (row.col S.idCol) = some row :=
            getRow_of_mem (hf.wf.pk_of_isRowTable hirt) hmem rfl hidnn
          rw [withOwn_sound hf hag hok hparent hq]
          simp [meaning, hown', htd, hk, hget]

/-- An emitted boolean that `check` accepts for a question is definite and
equals the question's meaning. -/
theorem emitted_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {e : SqlB} (hc : check (lower S R q) e = true) {row : Row} (hrow : S.SubjOK w.db q row)
    {ρ : BEnv} (hag : Agree S w ρ) (hsubj : ρ.subj = row) (hloc : ρ.locals = []) :
    e.eval w.db ρ = .ofBool (meaning S R w q row) := by
  obtain ⟨g, hg, he⟩ := check_sound hc
  rw [he, lower_sound hf hg hrow hag hsubj hloc]

theorem Schema.isRowTable_of_byId {S : Schema} {t : Table} {qf : VBind → Nat → Option SqlB}
    {id : Term} {d : Nat} {b : SqlB} (h : byId S t qf id d = some b) : S.isRowTable t = true := by
  simp only [byId] at h
  split at h
  · assumption
  · cases h

/-- The meaning of a question on a scope or entity. -/
theorem meaning_of_isRowTable {S : Schema} {R : Rules} {w : World} {q : Question}
    (h : S.isRowTable q.table = true) (row : Row) :
    meaning S R w q row
      = if q.own then own S R w q.table q.action row else tableQ S R w q.table q.action row := by
  simp only [Schema.isRowTable] at h
  split at h
  · rename_i td htd
    cases hk : td.kind <;> simp [hk] at h <;> simp [meaning, htd, hk]
  · cases h

/-- **Question by id.** The lowering of a question asked of the row with a
given id is definite and equals the question's meaning on that row, when the
row exists. -/
theorem lowerById_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {c : Col} {b : SqlB} (h : lowerById S R q c = .sql b) {ρ : BEnv} (hag : Agree S w ρ)
    (hloc : ρ.locals = []) (hnn : ρ.subj.col c ≠ .null)
    (hpar : ∃ p ∈ w.db q.table, p.col S.idCol = ρ.subj.col c) :
    b.eval w.db ρ
      = .ofBool (rowQ S w.db q.table (ρ.subj.col c) (meaning S R w q)) := by
  have hq : byId S q.table
      (if q.own then ownSql S R q.table q.action else tableSql S R q.table q.action)
      (.subj c) ρ.locals.length = some b := by
    simp only [lowerById] at h
    rw [hloc]
    split at h
    · rename_i b' hb'
      cases h
      exact hb'
    · cases h
  have hirt := Schema.isRowTable_of_byId hq
  have hmean : meaning S R w q = fun row =>
      if q.own then own S R w q.table q.action row else tableQ S R w q.table q.action row :=
    funext (meaning_of_isRowTable hirt)
  rw [hmean]
  apply byId_sound hf (id := .subj c) _ hag rfl hnn hpar hq
  intro bnd row ρ' b' hbt hag' hok' hq'
  by_cases hown : q.own = true
  · simp only [hown, ite_true] at hq' ⊢
    exact ownSql_sound hf hag' hok' hq'
  · have hown' : q.own = false := by simpa using hown
    simp only [hown', Bool.false_eq_true, ite_false] at hq' ⊢
    exact tableSql_sound hf hbt hag' hok' hq'

/-! ## Policy positions

Each statement shape that holds a policy boolean returns what the question
means. `env.Fits S w` says the statement runs with the request's viewer and
constants. -/

/-- A statement runs with the world's viewer and constants as its binds. -/
def QEnv.Fits (env : QEnv) (S : Schema) (w : World) : Prop :=
  env.viewerId = w.viewer.id S ∧ env.viewerRow = w.viewer.row ∧ env.consts = w.consts

theorem QEnv.Fits.agree {env : QEnv} {S : Schema} {w : World} (h : env.Fits S w) (subj : Row)
    (locals : List Row) : Agree S w (env.benv subj locals) := h

/-- **Guard and standalone point check.** `SELECT EXISTS (SELECT 1 FROM t AS t
WHERE t.id = ? AND b) AS ok` returns 1 exactly when the row with the bound id
exists and the question's meaning is true on it, and 0 otherwise. -/
theorem guard_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    (hirt : S.isRowTable (S.rowTable q.table) = true) :
    guardEval w.db env (S.rowTable q.table) S.idCol b
      = (TV.ofBool (rowQ S w.db (S.rowTable q.table) (env.params.getD 0 .null)
          (meaning S R w q))).toVal := by
  simp only [guardEval]
  rw [← any_id_eq_rowQ (hf.wf.pk_of_isRowTable hirt)]
  congr 2
  apply any_congr_mem
  intro r hr
  rw [emitted_sound hf hc (hf.wf.subjOK hr) (henv.agree r []) rfl rfl]
  simp

/-- **Fused point check.** A policy column `b AS read_ok` of a `SELECT` is 1
when the question's meaning is true on the subject row and 0 otherwise. -/
theorem named_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    {sel : Select} (hloc : sel.locals = []) {tup : List Row}
    (hrow : S.SubjOK w.db q (tup.getD sel.subj [])) (name : Name) :
    (Proj.named b name).eval w.db env sel tup
      = (TV.ofBool (meaning S R w q (tup.getD sel.subj []))).toVal := by
  simp only [Proj.eval]
  rw [emitted_sound hf hc hrow (ρ := sel.benv env sel.subj tup) (henv.agree _ _) rfl
    (by simp [Select.benv, QEnv.benv, hloc])]

/-- **Image point check.** A column of `SELECT b AS ok, …` over the binds of
a row image is 1 when the question's meaning is true on the row the binds
describe and 0 otherwise. -/
theorem image_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    (hrow : S.SubjOK w.db q env.image) :
    (b.eval w.db (env.benv env.image [])).toVal
      = (TV.ofBool (meaning S R w q env.image)).toVal := by
  rw [emitted_sound hf hc hrow (henv.agree _ _) rfl rfl]

/-- A policy part of a `WHERE` keeps a tuple exactly when the question's
meaning is true on its subject row. -/
theorem where_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    {sel : Select} (hloc : sel.locals = []) {tup : List Row}
    (hrow : S.SubjOK w.db q (tup.getD sel.subj [])) :
    (WherePart.policy b).holds w.db env sel tup = meaning S R w q (tup.getD sel.subj []) := by
  simp only [WherePart.holds]
  rw [emitted_sound hf hc hrow (ρ := sel.benv env sel.subj tup) (henv.agree _ _) rfl
    (by simp [Select.benv, QEnv.benv, hloc])]
  simp

/-- **Relational `EXISTS`.** With the inner table's read question as its
policy boolean, `EXISTS (SELECT 1 FROM tbl AS eN WHERE p AND b LIMIT 1)` is
true exactly when some row of `tbl` passes `p` (over the outer sources and
the row) and the question's meaning is true on it, and `NOT EXISTS` exactly
when no row does; neither is ever unknown. -/
theorem exists_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    {tbl : Table} (htbl : tbl = S.rowTable q.table) (p : SqlPredicate) (srcs : List Row)
    (neg : Bool) :
    (SqlPredicate.exists tbl p b neg).eval w.db env srcs
      = .ofBool (((w.db tbl).any fun r =>
          (p.eval w.db env (srcs ++ [r])).isTrue && meaning S R w q r) != neg) := by
  rw [SqlPredicate.eval_exists]
  congr 2
  apply any_congr_mem
  intro r hr
  rw [htbl] at hr
  rw [emitted_sound hf hc (hf.wf.subjOK hr) (henv.agree r []) rfl rfl]
  cases meaning S R w q r <;> rfl

theorem joinStep_head {db : DB} {T : Table} (j : Join) {tups : List (List Row)}
    (h : ∀ tup ∈ tups, ∃ r rest, tup = r :: rest ∧ r ∈ db T) :
    ∀ tup ∈ joinStep db j tups, ∃ r rest, tup = r :: rest ∧ r ∈ db T := by
  intro tup htup
  simp only [joinStep, List.mem_flatMap] at htup
  obtain ⟨t0, ht0, hin⟩ := htup
  obtain ⟨r, rest, rfl, hr⟩ := h t0 ht0
  split at hin
  · simp only [List.mem_singleton] at hin
    exact ⟨r, rest ++ [[]], by simp [hin], hr⟩
  · simp only [List.mem_map] at hin
    obtain ⟨x, _, rfl⟩ := hin
    exact ⟨r, rest ++ [x], by simp, hr⟩

/-- The first row of every tuple of a `SELECT` is a row of its `FROM` table. -/
theorem Select.tuples_head {db : DB} {sel : Select} {s : Source} (hsrc : sel.source = some s) :
    ∀ tup ∈ sel.tuples db, tup.getD 0 [] ∈ db s.tbl := by
  have key : ∀ (joins : List Join) (tups : List (List Row)),
      (∀ tup ∈ tups, ∃ r rest, tup = r :: rest ∧ r ∈ db s.tbl) →
      ∀ tup ∈ joins.foldl (fun tups j => joinStep db j tups) tups,
        ∃ r rest, tup = r :: rest ∧ r ∈ db s.tbl := by
    intro joins
    induction joins with
    | nil => intro tups h; exact h
    | cons j js ih => intro tups h; exact ih _ (joinStep_head j h)
  intro tup htup
  simp only [Select.tuples, hsrc] at htup
  obtain ⟨r, rest, rfl, hr⟩ := key sel.joins _ (by
    intro tup htup
    simp only [List.mem_map] at htup
    obtain ⟨r, hr, rfl⟩ := htup
    exact ⟨r, [], rfl, hr⟩) tup htup
  simpa using hr

theorem foldl_joins_inv {db : DB} : ∀ (rest done : List Join) (tups : List (List Row)),
    (∀ tup ∈ tups, tup.length = done.length + 1 ∧ ∀ k j, done[k]? = some j →
      (tup.getD (k + 1) [] = [] ∧ j.left = true ∨ tup.getD (k + 1) [] ∈ db j.tbl)) →
    ∀ tup ∈ rest.foldl (fun tups j => joinStep db j tups) tups, ∀ k j,
      (done ++ rest)[k]? = some j →
      (tup.getD (k + 1) [] = [] ∧ j.left = true ∨ tup.getD (k + 1) [] ∈ db j.tbl) := by
  intro rest
  induction rest with
  | nil =>
    intro done tups h tup htup k j hk
    rw [List.append_nil] at hk
    exact (h tup htup).2 k j hk
  | cons j0 rest ih =>
    intro done tups h tup htup k j hk
    have hk' : ((done ++ [j0]) ++ rest)[k]? = some j := by simpa using hk
    refine ih (done ++ [j0]) (joinStep db j0 tups) ?_ tup htup k j hk'
    intro t1 ht1
    simp only [joinStep, List.mem_flatMap] at ht1
    obtain ⟨t0, ht0, hin⟩ := ht1
    obtain ⟨hlen, hold⟩ := h t0 ht0
    have key : ∀ x : Row, (x = [] ∧ j0.left = true ∨ x ∈ db j0.tbl) →
        (t0 ++ [x]).length = (done ++ [j0]).length + 1 ∧ ∀ k j, (done ++ [j0])[k]? = some j →
          ((t0 ++ [x]).getD (k + 1) [] = [] ∧ j.left = true ∨ (t0 ++ [x]).getD (k + 1) [] ∈ db j.tbl) := by
      intro x hx
      refine ⟨by simp [hlen], ?_⟩
      intro k j hkj
      by_cases hlt : k < done.length
      · rw [List.getElem?_append_left hlt] at hkj
        have hget : (t0 ++ [x]).getD (k + 1) [] = t0.getD (k + 1) [] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k + 1 < t0.length)]
        rw [hget]
        exact hold k j hkj
      · have hkeq : k = done.length := by
          have : k < (done ++ [j0]).length := (List.getElem?_eq_some_iff.mp hkj).1
          simp at this
          omega
        subst hkeq
        simp at hkj
        subst hkj
        have hget : (t0 ++ [x]).getD (done.length + 1) [] = x := by
          simp [List.getD_eq_getElem?_getD, ← hlen]
        rw [hget]
        exact hx
    split at hin
    · rename_i hcond
      simp only [List.mem_singleton] at hin
      subst hin
      simp only [Bool.and_eq_true] at hcond
      exact key [] (Or.inl ⟨rfl, hcond.1⟩)
    · simp only [List.mem_map, List.mem_filter] at hin
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hin
      exact key x (Or.inr hx)

/-- A row of a tuple of a `SELECT` after the first is a row of its join's
table, or the all-`NULL` row of a `LEFT JOIN` without a match. -/
theorem Select.tuples_join {db : DB} {sel : Select} {s : Source} (hsrc : sel.source = some s)
    {tup : List Row} (htup : tup ∈ sel.tuples db) {k : Nat} {j : Join}
    (hj : sel.joins[k]? = some j) :
    tup.getD (k + 1) [] = [] ∧ j.left = true ∨ tup.getD (k + 1) [] ∈ db j.tbl := by
  simp only [Select.tuples, hsrc] at htup
  refine foldl_joins_inv sel.joins [] _ ?_ tup htup k j (by simpa using hj)
  intro t0 ht0
  simp only [List.mem_map] at ht0
  obtain ⟨r, _, rfl⟩ := ht0
  exact ⟨rfl, fun k j hk => by simp at hk⟩

/-- **Filter slice and count slice.** With the question's boolean as a part
of the `WHERE` of a `SELECT` from the question's table, the kept tuples are
exactly those that pass the other parts and whose row's meaning is true, in
table order. `Select.eval` orders, windows, and projects them, and `COUNT(*)`
counts them. -/
theorem filter_slice {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    {sel : Select} {s : Source} (hsrc : sel.source = some s)
    (htbl : s.tbl = S.rowTable q.table) (hsubj : sel.subj = 0) (hloc : sel.locals = [])
    {pre post : List WherePart} (hw : sel.wheres = pre ++ .policy b :: post) :
    sel.kept w.db env = (sel.tuples w.db).filter fun tup =>
      (pre ++ post).all (·.holds w.db env sel tup) && meaning S R w q (tup.getD 0 []) := by
  simp only [Select.kept]
  apply List.filter_congr
  intro tup htup
  have hmem := Select.tuples_head hsrc tup htup
  rw [htbl] at hmem
  have hb := where_bridge hf hc henv hloc (tup := tup) (by rw [hsubj]; exact hf.wf.subjOK hmem)
  rw [hsubj] at hb
  rw [hw]
  simp only [List.all_append, List.all_cons, hb]
  cases (pre.all fun x => x.holds w.db env sel tup) <;>
    cases (post.all fun x => x.holds w.db env sel tup) <;>
    cases meaning S R w q (tup.getD 0 []) <;> rfl

/-- **Count slice.** `SELECT COUNT(*)` with the question's boolean in its
`WHERE` returns the number of rows that pass the other parts and whose
meaning is true. -/
theorem count_slice {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    {sel : Select} {s : Source} (hsrc : sel.source = some s)
    (htbl : s.tbl = S.rowTable q.table) (hsubj : sel.subj = 0) (hloc : sel.locals = [])
    {pre post : List WherePart} (hw : sel.wheres = pre ++ .policy b :: post)
    (hcount : sel.projs.any Proj.isCount = true) :
    sel.eval w.db env = sel.window env.params [[.int (((sel.tuples w.db).filter fun tup =>
      (pre ++ post).all (·.holds w.db env sel tup)
        && meaning S R w q (tup.getD 0 [])).length)]] := by
  simp only [Select.eval, hcount, ite_true]
  rw [filter_slice hf hc henv hsrc htbl hsubj hloc hw]

/-- **A page of a filter slice passes its read policy.** With the
question's boolean as a part of the `WHERE` of a `SELECT` from the question's
table, every tuple whose row the statement returns, with `LIMIT` and `OFFSET`
and after `DISTINCT`, satisfies the question's meaning and every part of the
`WHERE`, its relational filters and their `EXISTS` included: paging never
returns a row the policy denies. -/
theorem filter_slice_window_policy {S : Schema} {R : Rules} {w : World} (hf : Fits S w)
    {q : Question} {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv}
    (henv : env.Fits S w) {sel : Select} {s : Source} (hsrc : sel.source = some s)
    (htbl : s.tbl = S.rowTable q.table) (hsubj : sel.subj = 0) (hloc : sel.locals = [])
    {pre post : List WherePart} (hw : sel.wheres = pre ++ .policy b :: post) :
    ∀ tup ∈ sel.window env.params (sel.sorted w.db env),
      meaning S R w q (tup.getD 0 []) = true
        ∧ ∀ wp ∈ sel.wheres, wp.holds w.db env sel tup = true := by
  intro tup htup
  have hkept := Select.mem_sorted (Select.mem_window htup)
  simp only [Select.kept, List.mem_filter, List.all_eq_true] at hkept
  obtain ⟨hmem, hall⟩ := hkept
  refine ⟨?_, hall⟩
  have hrow := Select.tuples_head hsrc tup hmem
  rw [htbl] at hrow
  have hb := where_bridge hf hc henv hloc (tup := tup) (by rw [hsubj]; exact hf.wf.subjOK hrow)
  rw [hsubj] at hb
  rw [← hb]
  exact hall _ (by rw [hw]; simp)

/-- **Tag or component presence column.** `(m.entity_id IS NOT NULL AND b) AS
has_T` is 1 exactly when the attached row exists and the question's meaning
is true on the boolean's subject row, and 0 otherwise. -/
theorem present_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : check (lower S R q) b = true) {env : QEnv} (henv : env.Fits S w)
    {sel : Select} (hloc : sel.locals = []) {tup : List Row} {src subj : Nat} {c : Col}
    (hrow : (tup.getD src []).col c ≠ .null → S.SubjOK w.db q (tup.getD subj [])) (name : Name) :
    (Proj.present src c subj b name).eval w.db env sel tup
      = (TV.ofBool (decide ((tup.getD src []).col c ≠ .null)
          && meaning S R w q (tup.getD subj []))).toVal := by
  simp only [Proj.eval]
  by_cases hp : (tup.getD src []).col c = .null
  · have hd : decide ((tup.getD src []).col c ≠ .null) = false :=
      decide_eq_false (fun h => h hp)
    rw [hd]
    rfl
  · have hd : decide ((tup.getD src []).col c ≠ .null) = true := decide_eq_true hp
    rw [emitted_sound hf hc (hrow hp) (ρ := sel.benv env subj tup) (henv.agree _ _) rfl
      (by simp [Select.benv, QEnv.benv, hloc]), hd]
    simp

/-- **Viewer `read_ok`.** A policy column of the viewer statement, checked
with the viewer present, is 1 when the question's meaning is true for the
session's user asking about their own row, and 0 otherwise. -/
theorem viewer_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : checkViewer (lower S R q) b = true) {u : Row} (hu : w.viewer = some u)
    (hrow : S.SubjOK w.db q u) :
    (b.eval w.db { subj := u, locals := [], viewerId := u.col S.idCol, viewerRow := u,
                   consts := w.consts }).toVal
      = (TV.ofBool (meaning S R w q u)).toVal := by
  obtain ⟨g, hg, he⟩ := checkViewer_sound hc
  have hag : Agree S w { subj := u, locals := [], viewerId := u.col S.idCol, viewerRow := u,
                         consts := w.consts } := by
    refine ⟨?_, ?_, rfl⟩ <;> simp [Viewer.id, Viewer.row, hu]
  rw [he _ _ (hf.viewer u hu).1, lower_sound hf hg hrow hag rfl rfl]

/-! ## Booleans of a statement with local rows of its own -/

theorem Term.eval_lift (ρ : BEnv) (pre post : List Row) (t : Term) :
    (t.lift pre.length).eval { ρ with locals := pre ++ post }
      = t.eval { ρ with locals := post } := by
  cases t with
  | loc k c =>
    simp [Term.lift, Term.eval, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_left pre.length k)]
  | _ => rfl

/-- A lifted boolean evaluates as the boolean without the rows before its
own. -/
theorem SqlB.eval_lift (db : DB) (ρ : BEnv) (pre : List Row) :
    ∀ (b : SqlB) (post : List Row),
      (b.lift pre.length).eval db { ρ with locals := pre ++ post }
        = b.eval db { ρ with locals := post } := by
  intro b
  induction b with
  | tt => intro post; rfl
  | ff => intro post; rfl
  | viewerPresent => intro post; rfl
  | cmp a op b =>
    intro post
    simp only [SqlB.lift, SqlB.eval_cmp, Term.eval_lift]
  | inList a xs =>
    intro post
    have hxs : (xs.map (·.lift pre.length)).map (·.eval { ρ with locals := pre ++ post })
        = xs.map (·.eval { ρ with locals := post }) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact Term.eval_lift ρ pre post x
    simp only [SqlB.lift, SqlB.eval_inList, Term.eval_lift, hxs]
  | truthy a =>
    intro post
    simp only [SqlB.lift, SqlB.eval_truthy, Term.eval_lift]
  | isNull a neg =>
    intro post
    simp only [SqlB.lift, SqlB.eval_isNull, Term.eval_lift]
  | exist t b ih =>
    intro post
    simp only [SqlB.lift, SqlB.eval_exist]
    congr 1
    apply any_congr_mem
    intro x _
    have hx := ih (post ++ [x])
    simp only [BEnv.push, List.append_assoc]
    rw [hx]
  | and a b iha ihb =>
    intro post
    simp only [SqlB.lift, SqlB.eval_and, iha post, ihb post]
  | or a b iha ihb =>
    intro post
    simp only [SqlB.lift, SqlB.eval_or, iha post, ihb post]
  | not a iha =>
    intro post
    simp only [SqlB.lift, SqlB.eval_not, iha post]

theorem checkLift_sound {l : Lowered} {n : Nat} {e : SqlB} (h : checkLift l n e = true) :
    ∃ g, l = .sql g ∧ ∀ db ρ, e.eval db ρ = (g.lift n).eval db ρ := by
  cases l with
  | residual => simp [checkLift] at h
  | sql g =>
    refine ⟨g, rfl, fun db ρ => ?_⟩
    simp only [checkLift, decide_eq_true_eq] at h
    rw [← norm_sound db e ρ, ← norm_sound db (g.lift n) ρ, h]

/-- A boolean that `checkLift` accepts is the question's meaning on its
subject row, whatever local rows the statement has before the boolean's. -/
theorem lifted_sound {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {e : SqlB} {ρ : BEnv} (hc : checkLift (lower S R q) ρ.locals.length e = true) {row : Row}
    (hrow : S.SubjOK w.db q row) (hag : Agree S w ρ) (hsubj : ρ.subj = row) :
    e.eval w.db ρ = .ofBool (meaning S R w q row) := by
  obtain ⟨g, hg, he⟩ := checkLift_sound hc
  have hl := SqlB.eval_lift w.db ρ ρ.locals g []
  rw [List.append_nil] at hl
  have hl' : (g.lift ρ.locals.length).eval w.db ρ = g.eval w.db { ρ with locals := [] } := hl
  rw [he, hl']
  exact lower_sound hf hg hrow (ρ := { ρ with locals := [] }) hag hsubj rfl

end Noon
