import Noon.LowerSound

/-
JavaScript decisions. A policy question whose boolean reads only the subject
row, the viewer, and constants may be decided without a statement, by a
JavaScript expression over a row image the server holds. This file holds the
two-valued reading of a boolean that such an expression computes (`eval2`),
its agreement with the question's meaning for lowered booleans, the model of
the printed JavaScript fragment (`evalJs`, with `idOf`, strict equality, and
`includes`), its printer `renderJs`, and the bridge from a checked decision
to the question's meaning.
-/
namespace Noon

/-! ## The two-valued reading -/

/-- A boolean read two-valued: `=` and `!=` answer as `IS` and `IS NOT`. This
is what `===` and `!==` compute. -/
def SqlB.eval2 (db : DB) : SqlB → BEnv → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .cmp a op b, ρ => op.holds (a.eval ρ) (b.eval ρ)
  | .inList a xs, ρ => xs.any (fun x => (a.eval ρ).same (x.eval ρ))
  | .truthy a, ρ => (a.eval ρ).same (.int 1)
  | .isNull a neg, ρ => decide (a.eval ρ = .null) != neg
  | .exist t c, ρ => (db t).any (fun r => c.eval2 db (ρ.push r))
  | .viewerPresent, ρ => decide (ρ.viewerId ≠ .null)
  | .and a b, ρ => a.eval2 db ρ && b.eval2 db ρ
  | .or a b, ρ => a.eval2 db ρ || b.eval2 db ρ
  | .not a, ρ => !a.eval2 db ρ

theorem andList_eval2 (db : DB) (ρ : BEnv) (cs : List SqlB) :
    (andList cs).eval2 db ρ = cs.all (·.eval2 db ρ) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [andList]
    | cons c' cs => simp only [andList, SqlB.eval2, ih, List.all_cons]

theorem orList_eval2 (db : DB) (ρ : BEnv) (ds : List SqlB) :
    (orList ds).eval2 db ρ = ds.any (·.eval2 db ρ) := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [orList]
    | cons c' cs => simp only [orList, SqlB.eval2, ih, List.any_cons]

theorem conj_eval2 (db : DB) (ρ : BEnv) (b : SqlB) :
    b.conj.all (·.eval2 db ρ) = b.eval2 db ρ := by
  induction b with
  | and a b iha ihb => simp [SqlB.conj, SqlB.eval2, iha, ihb]
  | tt => rfl
  | _ => simp [SqlB.conj]

theorem disj_eval2 (db : DB) (ρ : BEnv) (b : SqlB) :
    b.disj.any (·.eval2 db ρ) = b.eval2 db ρ := by
  induction b with
  | or a b iha ihb => simp [SqlB.disj, SqlB.eval2, iha, ihb]
  | ff => rfl
  | _ => simp [SqlB.disj]

theorem mkAnd_sound2 (db : DB) (ρ : BEnv) (a b : SqlB) :
    (mkAnd a b).eval2 db ρ = (a.eval2 db ρ && b.eval2 db ρ) := by
  rw [← conj_eval2 db ρ a, ← conj_eval2 db ρ b, ← List.all_append]
  simp only [mkAnd]
  split
  · rename_i h
    have hmem : SqlB.ff ∈ a.conj ++ b.conj := by simpa using h
    have : (a.conj ++ b.conj).all (·.eval2 db ρ) = false :=
      List.all_eq_false.mpr ⟨.ff, hmem, by simp [SqlB.eval2]⟩
    rw [this]
    rfl
  · exact andList_eval2 db ρ _

theorem mkOr_sound2 (db : DB) (ρ : BEnv) (a b : SqlB) :
    (mkOr a b).eval2 db ρ = (a.eval2 db ρ || b.eval2 db ρ) := by
  rw [← disj_eval2 db ρ a, ← disj_eval2 db ρ b, ← List.any_append]
  simp only [mkOr]
  split
  · rename_i h
    have hmem : SqlB.tt ∈ a.disj ++ b.disj := by simpa using h
    have : (a.disj ++ b.disj).any (·.eval2 db ρ) = true :=
      List.any_eq_true.mpr ⟨.tt, hmem, rfl⟩
    rw [this]
    rfl
  · exact orList_eval2 db ρ _

theorem mkNot_sound2 (db : DB) (ρ : BEnv) (a : SqlB) :
    (mkNot a).eval2 db ρ = !a.eval2 db ρ := by
  cases a <;> simp [mkNot, SqlB.eval2]

/-- The normal form preserves the two-valued reading. -/
theorem norm_sound2 (db : DB) : ∀ (b : SqlB) (ρ : BEnv), (norm b).eval2 db ρ = b.eval2 db ρ := by
  intro b
  induction b with
  | and a b iha ihb => intro ρ; simp [norm, mkAnd_sound2, SqlB.eval2, iha, ihb]
  | or a b iha ihb => intro ρ; simp [norm, mkOr_sound2, SqlB.eval2, iha, ihb]
  | not a iha => intro ρ; simp [norm, mkNot_sound2, SqlB.eval2, iha]
  | exist t c ih =>
    intro ρ
    simp only [norm]
    split
    · rename_i h
      have : ∀ ρ', c.eval2 db ρ' = false := fun ρ' => by rw [← ih ρ', h]; rfl
      simp [SqlB.eval2, this, any_false_of]
    · simp [SqlB.eval2, ih]
  | inList x ys =>
    intro ρ
    simp only [norm, orList_eval2, SqlB.eval2, List.any_map]
    rfl
  | _ => intro ρ; rfl

/-! ## Lowered booleans read two-valued -/

theorem Schema.colInfo_entityId_of_isMember {S : Schema} {m : Table} {wantTag : Bool}
    (h : S.isMember m wantTag = true) : ∃ k, S.colInfo m S.entityIdCol = some (true, k) := by
  simp only [Schema.isMember] at h
  split at h
  · rename_i td htd
    cases hk : td.kind with
    | scope => simp [hk] at h
    | entity sc => simp [hk] at h
    | component target => exact ⟨.ref target, by simp [Schema.colInfo, htd, hk]⟩
    | tag target => exact ⟨.ref target, by simp [Schema.colInfo, htd, hk]⟩
  · cases h

theorem memberSql_sound2 {S : Schema} {w : World} (hf : Fits S w) {σ : List VBind}
    {rows : List Row} {ρ : BEnv} (hag : Agree S w ρ) (hrel : Rel S w.db σ rows ρ)
    {m : Table} {wantTag : Bool} {a : NT} {b : SqlB}
    (h : memberSql S σ m wantTag a ρ.locals.length = some b) :
    b.eval2 w.db ρ = attached S w.db m (a.eval S w rows) := by
  simp only [memberSql] at h
  split at h
  · rename_i a' k ht
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, _⟩ := trT_sound hf hag hrel ht
      obtain ⟨k', hci⟩ := Schema.colInfo_entityId_of_isMember hcond.2
      simp only [SqlB.eval2, attached]
      apply any_congr_mem
      intro r hr
      have hnn : r.col S.entityIdCol ≠ .null := (hf.wf.rowOK_of_mem m hr).1 _ _ hci
      rw [Term.eval_push h2, h1]
      show CmpOp.eq.holds (((ρ.push r).locals.getD ρ.locals.length []).col S.entityIdCol) _ = _
      rw [BEnv.push_last]
      simp [CmpOp.holds, hnn]
    · cases h
  · cases h

/-- A lowered condition read two-valued is the condition's value. -/
theorem tr_sound2 {S : Schema} {w : World} (hf : Fits S w) :
    ∀ (c : NE) {σ : List VBind} {rows : List Row} {ρ : BEnv} {q : SqlB},
      Agree S w ρ → Rel S w.db σ rows ρ →
      (w.viewer.isSome = true ∨ c.usesViewer = false) →
      tr S c σ ρ.locals.length = some q →
      q.eval2 w.db ρ = c.eval S w rows := by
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
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    split at h
    · rename_i a' na ka b' nb kb ha hb
      obtain ⟨ea, _, _⟩ := trT_sound hf hag hrel ha
      obtain ⟨eb, _, _⟩ := trT_sound hf hag hrel hb
      cases op with
      | eq =>
        simp only [cmpSql, Option.some.injEq] at h
        subst h
        cases na <;> cases nb <;> simp [SqlB.eval2, NE.eval, CmpOp.holds, ea, eb]
      | ne =>
        simp only [cmpSql, Option.some.injEq] at h
        subst h
        cases na <;> cases nb <;> simp [SqlB.eval2, NE.eval, CmpOp.holds, ea, eb]
      | is => simp [cmpSql] at h
      | isNot => simp [cmpSql] at h
      | lt =>
        simp only [cmpSql] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [SqlB.eval2, NE.eval, ea, eb]
        · cases h
      | le =>
        simp only [cmpSql] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [SqlB.eval2, NE.eval, ea, eb]
        · cases h
      | gt =>
        simp only [cmpSql] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [SqlB.eval2, NE.eval, ea, eb]
        · cases h
      | ge =>
        simp only [cmpSql] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [SqlB.eval2, NE.eval, ea, eb]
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
      simp [SqlB.eval2, NE.eval, ea]
    · cases h
  | truthy a =>
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    split at h
    · rename_i a' k ha
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨ea, _, _⟩ := trT_sound hf hag hrel ha
        simp [SqlB.eval2, NE.eval, ea]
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
      simp [SqlB.eval2, NE.eval, iha hag hrel hva ha, ihb hag hrel hvb hb]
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
      simp [SqlB.eval2, NE.eval, iha hag hrel hva ha, ihb hag hrel hvb hb]
    · cases h
  | not a iha =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · rename_i a' ha
      simp only [Option.some.injEq] at h
      subst h
      simp [SqlB.eval2, NE.eval, iha hag hrel (by simpa [NE.usesViewer] using hv) ha]
    · cases h
  | has tag a =>
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    simpa [NE.eval] using memberSql_sound2 hf hag hrel h
  | present comp a =>
    intro σ rows ρ q hag hrel _ h
    simp only [tr] at h
    simpa [NE.eval] using memberSql_sound2 hf hag hrel h
  | any t c ih =>
    intro σ rows ρ q hag hrel hv h
    simp only [tr] at h
    split at h
    · split at h
      · rename_i c' hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [SqlB.eval2, NE.eval]
        apply any_congr_mem
        intro r hr
        have hc' : tr S c (σ ++ [.row (.loc ρ.locals.length) t]) (ρ.push r).locals.length
            = some c' := by
          rw [BEnv.push_length]
          exact hc
        exact ih (hag.push r) (hrel.snoc (hf.wf.rowOK_of_mem t hr))
          (by simpa [NE.usesViewer] using hv) hc'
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

theorem orList_pure {qs : List SqlB} (h : (orList qs).pure = true) : ∀ q ∈ qs, q.pure = true := by
  induction qs with
  | nil => intro q hq; cases hq
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact h
    | cons y ys =>
      simp only [orList, SqlB.pure, Bool.and_eq_true] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.1
      · exact ih h.2 q hq

/-- A rule's guarded body without an `EXISTS`, read two-valued, says whether
the rule's audience and condition hold. -/
theorem ruleSql_sound2 {S : Schema} {w : World} (hf : Fits S w) {r : Rule} {bnd : VBind}
    {row : Row} {ρ : BEnv} {q : SqlB} (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row)
    (h : ruleSql S r bnd ρ.locals.length = some q) (hp : q.pure = true) :
    q.eval2 w.db ρ = ((r.audience = .pub || w.viewer.isSome) && r.holds S w row) := by
  simp only [ruleSql] at h
  simp only [Rule.holds]
  cases hc : r.cond with
  | none =>
    simp only [hc, Option.some.injEq] at h
    subst h
    cases haud : r.audience with
    | viewer => simp [SqlB.eval2, viewerId_ne_null hf hag]
    | pub => simp [SqlB.eval2]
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
          simp [norm_sound2, tr_sound2 hf c hag hrel (Or.inr hnu) hbody]
        | viewer =>
          by_cases hrej : viewerNullRejecting (norm body) = true
          · exfalso
            simp only [haud, hrej, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ite_false] at hp
            cases hnb : norm body with
            | exist t c' =>
              rw [hnb] at hp
              simp [SqlB.pure] at hp
            | _ =>
              rw [hnb] at hrej
              simp [viewerNullRejecting] at hrej
          · have hrej' : viewerNullRejecting (norm body) = false := by simpa using hrej
            cases hvw : w.viewer with
            | some u =>
              have hb := tr_sound2 hf c hag hrel (Or.inl (by simp [hvw])) hbody
              have hvp : decide (ρ.viewerId ≠ .null) = true := by
                rw [viewerId_ne_null hf hag, hvw]
                rfl
              simp [hrej', SqlB.eval2, norm_sound2, hb, hvp]
            | none =>
              have hvp : decide (ρ.viewerId ≠ .null) = false := by
                rw [viewerId_ne_null hf hag, hvw]
                rfl
              simp [hrej', SqlB.eval2, hvp]

theorem rulesSql_sound2 {S : Schema} {w : World} (hf : Fits S w) {eff : Effect} {a : Action}
    {bnd : VBind} {row : Row} {ρ : BEnv} (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row) :
    ∀ {rules : List Rule} {qs : List SqlB},
      rulesSql S eff a bnd ρ.locals.length rules = some qs → (∀ q ∈ qs, q.pure = true) →
      qs.any (·.eval2 w.db ρ)
        = rules.any (fun r => decide (r.effect = eff) && r.fires S w a row) := by
  intro rules
  induction rules with
  | nil =>
    intro qs h _
    simp only [rulesSql, Option.some.injEq] at h
    subst h
    rfl
  | cons r rs ih =>
    intro qs h hp
    simp only [rulesSql] at h
    split at h
    · rename_i hsel
      split at h
      · rename_i q qs' hq hqs
        simp only [Option.some.injEq] at h
        subst h
        have h1 := ruleSql_sound2 hf hag hok hq (hp q (List.mem_cons_self))
        have h2 := ih hqs (fun q' hq' => hp q' (List.mem_cons_of_mem _ hq'))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsel
        have hmem : a ∈ r.actions := by simpa using hsel.2
        simp only [List.any_cons, h1, h2]
        simp [Rule.fires, hsel.1, hmem]
      · cases h
    · rename_i hsel
      rw [ih h hp]
      have hno : (decide (r.effect = eff) && r.fires S w a row) = false := by
        by_cases he : r.effect = eff
        · have hnm : a ∉ r.actions := by simpa [he] using hsel
          simp [Rule.fires, hnm]
        · simp [he]
      simp [hno]

theorem ownSql_sound2 {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {t : Table}
    {a : Action} {bnd : VBind} {row : Row} {ρ : BEnv} {q : SqlB} (hag : Agree S w ρ)
    (hok : VBind.ok S w.db ρ bnd row) (h : ownSql S R t a bnd ρ.locals.length = some q)
    (hp : q.pure = true) : q.eval2 w.db ρ = own S R w t a row := by
  simp only [ownSql] at h
  cases hpol : R.policy? t with
  | none =>
    simp only [hpol, Option.some.injEq] at h
    subst h
    simp [own, hpol, SqlB.eval2]
  | some p =>
    simp only [hpol] at h
    split at h
    · rename_i al fb hal hfb
      simp only [Option.some.injEq] at h
      subst h
      simp only [own, hpol, PolicyDef.allows]
      by_cases hemp : fb.isEmpty = true
      · have hnil : fb = [] := by simpa using hemp
        subst hnil
        simp only [List.isEmpty_nil, ite_true] at hp ⊢
        have ha := rulesSql_sound2 hf hag hok hal (orList_pure hp)
        have hb := rulesSql_sound2 hf hag hok hfb (by intro q hq; cases hq)
        rw [orList_eval2, ha, ← hb]
        simp
      · simp only [hemp, Bool.false_eq_true, ite_false, SqlB.pure, Bool.and_eq_true] at hp ⊢
        have ha := rulesSql_sound2 hf hag hok hal (orList_pure hp.1)
        have hb := rulesSql_sound2 hf hag hok hfb (orList_pure hp.2)
        simp [SqlB.eval2, orList_eval2, ha, hb]
    · cases h

theorem withOwn_sound2 {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {t : Table}
    {a : Action} {bnd : VBind} {row : Row} {ρ : BEnv} {parent q : SqlB} {P : Bool}
    (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row)
    (hpar : parent.pure = true → parent.eval2 w.db ρ = P)
    (h : withOwn S R t a bnd ρ.locals.length parent = some q) (hp : q.pure = true) :
    q.eval2 w.db ρ = (P && ownOrInherit S R w t a row) := by
  simp only [withOwn] at h
  cases hpol : R.policy? t with
  | none =>
    simp only [hpol, Option.some.injEq] at h
    subst h
    simp [ownOrInherit, hpol, hpar hp]
  | some p =>
    simp only [hpol, Option.map_eq_some_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    simp only [SqlB.pure, Bool.and_eq_true] at hp
    have := ownSql_sound2 hf hag hok ho hp.2
    simp [SqlB.eval2, hpar hp.1, this, ownOrInherit, own, hpol]

theorem byId_sound2 {S : Schema} {w : World} (hf : Fits S w) {t : Table}
    {qf : VBind → Nat → Option SqlB} {Q : Row → Bool}
    (hq : ∀ {bnd : VBind} {row : Row} {ρ' : BEnv} {b' : SqlB}, bnd.table = t → Agree S w ρ' →
      VBind.ok S w.db ρ' bnd row → qf bnd ρ'.locals.length = some b' → b'.pure = true →
      b'.eval2 w.db ρ' = Q row)
    {id : Term} {ρ : BEnv} {b : SqlB} (hag : Agree S w ρ)
    (hbound : id.bound ρ.locals.length = true) (hnn : id.eval ρ ≠ .null)
    (hpar : ∃ p ∈ w.db t, p.col S.idCol = id.eval ρ)
    (h : byId S t qf id ρ.locals.length = some b) (hp : b.pure = true) :
    b.eval2 w.db ρ = rowQ S w.db t (id.eval ρ) Q := by
  simp only [byId] at h
  split at h
  · rename_i hrt
    have hpk := hf.wf.pk_of_isRowTable hrt
    split at h
    · rename_i b0 hb0
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨p, hpm, hpid⟩ := hpar
      rw [hq (bnd := .id id true t) (row := p) rfl hag ⟨hpid, hbound, fun _ => hnn⟩ hb0 hp]
      simp [rowQ, getRow_of_mem hpk hpm hpid hnn]
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp [SqlB.pure] at hp
      · cases h
  · cases h

theorem tableSql_sound2 {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {t : Table}
    {a : Action} {bnd : VBind} {row : Row} {ρ : BEnv} {b : SqlB} (hbt : bnd.table = t)
    (hag : Agree S w ρ) (hok : VBind.ok S w.db ρ bnd row)
    (h : tableSql S R t a bnd ρ.locals.length = some b) (hp : b.pure = true) :
    b.eval2 w.db ρ = tableQ S R w t a row := by
  simp only [tableSql] at h
  cases htd : S.table? t with
  | none => simp [htd] at h
  | some td =>
    simp only [htd] at h
    cases hk : td.kind with
    | scope =>
      simp only [hk] at h
      simpa [tableQ, htd, hk] using ownSql_sound2 hf hag hok h hp
    | component target => simp [hk] at h
    | tag target => simp [hk] at h
    | entity sc =>
      cases sc with
      | none =>
        simp only [hk] at h
        simpa [tableQ, htd, hk] using ownSql_sound2 hf hag hok h hp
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
              have hparent := fun hpp => byId_sound2 hf (qf := ownSql S R s (parentAction a))
                (Q := fun p => own S R w s (parentAction a) p)
                (fun _ hag' hok' hq' hp' => ownSql_sound2 hf hag' hok' hq' hp') hag
                (hbound S.scopeCol) (by rw [heval]; exact hnn)
                (by rw [heval]; exact hrok.2 _ _ href hnn) hpar hpp
              rw [withOwn_sound2 hf hag hok hparent h hp]
              simp [tableQ, htd, hk, rowQ, heval]

/-- A lowered boolean without an `EXISTS`, read two-valued, is the
question's meaning. -/
theorem lower_sound2 {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (h : lower S R q = .sql b) (hp : b.pure = true) {row : Row}
    (hrow : S.SubjOK w.db q row) {ρ : BEnv} (hag : Agree S w ρ) (hsubj : ρ.subj = row)
    (hloc : ρ.locals = []) : b.eval2 w.db ρ = meaning S R w q row := by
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
      simpa [meaning, hown] using ownSql_sound2 hf hag hok hq hp
    · have hown' : q.own = false := by simpa using hown
      simp only [hown', Bool.false_eq_true, ite_false] at hq
      cases hk : td.kind with
      | scope =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = q.table := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        simpa [meaning, hown', htd, hk] using
          tableSql_sound2 hf (t := q.table) rfl hag hok hq hp
      | entity sc =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = q.table := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        simpa [meaning, hown', htd, hk] using
          tableSql_sound2 hf (t := q.table) rfl hag hok hq hp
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
          have hparent := fun hpp => byId_sound2 hf
            (qf := tableSql S R target (parentAction q.action))
            (Q := fun p => tableQ S R w target (parentAction q.action) p)
            (fun hbt hag' hok' hq' hp' => tableSql_sound2 hf hbt hag' hok' hq' hp') hag
            (id := .subj S.entityIdCol) rfl (by rw [heval]; exact hnn)
            (by rw [heval]; exact hrok.2 _ _ href hnn) hpar hpp
          rw [withOwn_sound2 hf hag hok hparent hq hp]
          simp [meaning, hown', htd, hk, rowQ, heval]
      | tag target =>
        simp only [hk] at hq
        have hrt : S.rowTable q.table = target := by simp [Schema.rowTable, htd, hk]
        rw [hrt] at hq hok
        split at hq
        · cases hq
        · rename_i parent hpar
          have hparent := fun hpp => tableSql_sound2 hf (t := target) rfl hag hok hpar hpp
          have hirt := Schema.isRowTable_of_tableSql hpar
          have hmem : row ∈ w.db target := hrow.2 td target htd hk hown'
          have hrok : S.RowOK w.db target row := by simpa [hrt] using hrow.1
          have hidnn : row.col S.idCol ≠ .null :=
            hrok.1 _ _ (Schema.colInfo_id_of_isRowTable hirt)
          have hget : getRow S w.db target (row.col S.idCol) = some row :=
            getRow_of_mem (hf.wf.pk_of_isRowTable hirt) hmem rfl hidnn
          rw [withOwn_sound2 hf hag hok hparent hq hp]
          simp [meaning, hown', htd, hk, hget]

/-! ## The JavaScript fragment -/

/-- The values a row image, the viewer, and constants hold in JavaScript:
`null`, booleans, numbers, strings, and row handles (objects with a string
`id`). Numbers are exact, and `-0` is `0`. -/
inductive JsVal where
  | null
  | bool (b : Bool)
  | num (d : Dyadic)
  | str (s : Bytes)
  | row (id : Bytes)
  deriving DecidableEq, Repr

/-- The runtime helper `idOf` of `runtime/core.mjs`: the `id` of a row
handle, and any other value itself. -/
def JsVal.idOf : JsVal → JsVal
  | .row id => .str id
  | v => v

/-- `a === b`, which is also SameValueZero here (no `NaN`). Two row handles
are never the same object. -/
def JsVal.strictEq : JsVal → JsVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => decide (a.norm = b.norm)
  | .str a, .str b => decide (a = b)
  | _, _ => false

/-- `__viewer`: its `id` and the fields of `__viewer.user`. -/
structure JsViewer where
  id : JsVal
  user : Col → JsVal

/-- What a decision expression reads: the image's fields, `__viewer`
(`none` is `null`), and the constants. -/
structure JsEnv where
  img : Col → JsVal
  viewer : Option JsViewer
  consts : Nat → JsVal

def Term.js (e : JsEnv) : Term → JsVal
  | .subj c => e.img c
  | .loc _ _ => .null
  | .viewer =>
    match e.viewer with
    | some v => v.id
    | none => .null
  | .viewerCol c =>
    match e.viewer with
    | some v => v.user c
    | none => .null
  | .lit (.str s) => .str s
  | .lit (.int n) => .num (Dyadic.ofInt n)
  | .lit (.bool b) => .bool b
  | .const i => e.consts i

/-- The value of the JavaScript expression `renderJs` prints for a boolean. -/
def SqlB.evalJs (e : JsEnv) : SqlB → Bool
  | .tt => true
  | .ff => false
  | .cmp a op b =>
    match op with
    | .eq | .is => (a.js e).idOf.strictEq (b.js e).idOf
    | .ne | .isNot => !(a.js e).idOf.strictEq (b.js e).idOf
    | _ => false
  | .inList a xs => xs.any (fun x => (x.js e).strictEq (a.js e))
  | .truthy a => (a.js e).strictEq (.bool true)
  | .isNull a neg => (a.js e).strictEq .null != neg
  | .exist _ _ => false
  | .viewerPresent => e.viewer.isSome
  | .and a b => a.evalJs e && b.evalJs e
  | .or a b => a.evalJs e || b.evalJs e
  | .not a => !a.evalJs e

/-! ## Printing -/

def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

/-- The body of a JSON string with its closing quote, then `acc`. -/
def jsonInto : Bytes → Bytes → Bytes
  | [], acc => 34 :: acc
  | c :: cs, acc =>
    if c = 34 then 92 :: 34 :: jsonInto cs acc
    else if c = 92 then 92 :: 92 :: jsonInto cs acc
    else if c = 10 then 92 :: 110 :: jsonInto cs acc
    else if c = 13 then 92 :: 114 :: jsonInto cs acc
    else if c = 9 then 92 :: 116 :: jsonInto cs acc
    else if c = 8 then 92 :: 98 :: jsonInto cs acc
    else if c = 12 then 92 :: 102 :: jsonInto cs acc
    else if c < 32 then
      92 :: 117 :: 48 :: 48 :: hexDigit (c / 16) :: hexDigit (c % 16) :: jsonInto cs acc
    else c :: jsonInto cs acc

/-- A term as JavaScript over the image `img`, `__viewer`, and constants by
name. -/
def Term.jsInto (names : Names) (S : Schema) (img : Bytes) : Term → Bytes → Bytes
  | .subj c, acc => img ++ (46 :: (names.text c ++ acc))
  | .loc _ _, acc => b!"null" ++ acc
  | .viewer, acc => b!"(__viewer ? __viewer.id : null)" ++ acc
  | .viewerCol c, acc =>
    b!"(__viewer ? __viewer.user." ++ (names.text c ++ (b!" : null)" ++ acc))
  | .lit (.str s), acc => 34 :: jsonInto s acc
  | .lit (.int n), acc => Bytes.intInto n acc
  | .lit (.bool b), acc => (if b then b!"true" else b!"false") ++ acc
  | .const i, acc =>
    match S.consts[i]? with
    | some d => names.text d.name ++ acc
    | none => acc

/-- Whether a term has a JavaScript form: it reads no local row. -/
def Term.jsForm : Term → Bool
  | .loc _ _ => false
  | _ => true

/-- Whether a boolean has a JavaScript form: no `EXISTS`, no local row, and
no ordered comparison. -/
def SqlB.jsForm : SqlB → Bool
  | .tt | .ff | .viewerPresent => true
  | .cmp a op b =>
    a.jsForm && b.jsForm
      && (match op with
          | .eq | .ne | .is | .isNot => true
          | _ => false)
  | .inList a xs => a.jsForm && xs.all Term.jsForm
  | .truthy a | .isNull a _ => a.jsForm
  | .exist _ _ => false
  | .and a b | .or a b => a.jsForm && b.jsForm
  | .not a => a.jsForm

/-- A boolean as JavaScript. A chain of `&&` or `||` is one parenthesized
group: `inAnd` and `inOr` say that the boolean is an operand of one. -/
def SqlB.jsInto (names : Names) (S : Schema) (img : Bytes) :
    SqlB → Bool → Bool → Bytes → Bytes
  | .tt, _, _, acc => b!"true" ++ acc
  | .ff, _, _, acc => b!"false" ++ acc
  | .cmp a op b, _, _, acc =>
    b!"(idOf(" ++ a.jsInto names S img
      ((match op with
        | .ne | .isNot => b!") !== idOf("
        | _ => b!") === idOf(") ++ b.jsInto names S img (b!"))" ++ acc))
  | .inList a xs, _, _, acc =>
    91 :: Bytes.joinInto b!", " (Term.jsInto names S img) xs
      (b!"].includes(" ++ a.jsInto names S img (41 :: acc))
  | .truthy a, _, _, acc => 40 :: a.jsInto names S img (b!" === true)" ++ acc)
  | .isNull a neg, _, _, acc =>
    40 :: a.jsInto names S img ((if neg then b!" !== null)" else b!" === null)") ++ acc)
  | .exist _ _, _, _, acc => b!"false" ++ acc
  | .viewerPresent, _, _, acc => b!"(__viewer !== null)" ++ acc
  | .and a b, inAnd, _, acc =>
    parenInto (!inAnd)
      (fun acc => a.jsInto names S img true false
        (b!" && " ++ b.jsInto names S img true false acc)) acc
  | .or a b, _, inOr, acc =>
    parenInto (!inOr)
      (fun acc => a.jsInto names S img false true
        (b!" || " ++ b.jsInto names S img false true acc)) acc
  | .not a, _, _, acc => 33 :: a.jsInto names S img false false acc

/-- The JavaScript text of a decision over the image named `img`, or `none`
when the boolean has no JavaScript form. -/
def renderJs (names : Names) (S : Schema) (img : Bytes) (b : SqlB) : Option Bytes :=
  if b.jsForm then some (b.jsInto names S img false false []) else none

/-! ## Images and rows -/

/-- How a column kind appears in JavaScript. -/
inductive JsKind where
  | bool
  | num
  | str
  /-- A reference: a string id or a row handle. -/
  | ref
  deriving DecidableEq, Repr

def ColKind.js : ColKind → JsKind
  | .int | .real => .num
  | .bool => .bool
  | .text | .id | .enum _ => .str
  | .ref _ => .ref

/-- Kinds whose values `idOf(a) === idOf(b)` compares as SQL compares them. -/
def JsKind.compat : JsKind → JsKind → Bool
  | .bool, .bool | .num, .num => true
  | .str, .str | .str, .ref | .ref, .str | .ref, .ref => true
  | _, _ => false

/-- A JavaScript value holds a SQL value of a kind: `null` for `NULL`, a
boolean for a `Bool` (stored 0 or 1), a number for a number, a string for
`TEXT`, and a string or a row handle for a reference. -/
def Enc (k : JsKind) (j : JsVal) (v : Val) : Prop :=
  (v = .null ∧ j = .null) ∨
    (match k with
     | .bool => ∃ b, j = .bool b ∧ v.key = (Val.int (if b then 1 else 0)).key
     | .num => ∃ d, j = .num d ∧ v.key = .num d.norm
     | .str => ∃ s, j = .str s ∧ v = .text s
     | .ref => ∃ s, (j = .str s ∨ j = .row s) ∧ v = .text s)

/-- The image, viewer, and constants of a decision hold the subject row, the
viewer binds, and the constant binds of the statement environment. -/
structure JsRel (S : Schema) (T : Table) (e : JsEnv) (ρ : BEnv) : Prop where
  img : ∀ c p, S.colInfo T c = some p → Enc p.2.js (e.img c) (ρ.subj.col c)
  viewerNone : e.viewer = none → ρ.viewerId = .null ∧ ∀ c, ρ.viewerRow.col c = .null
  viewerSome : ∀ v, e.viewer = some v →
    ρ.viewerId ≠ .null ∧ Enc .ref v.id ρ.viewerId ∧
      ∀ u c p, S.authUser = some u → S.colInfo u c = some p →
        Enc p.2.js (v.user c) (ρ.viewerRow.col c)
  consts : ∀ i d, S.consts[i]? = some d → Enc d.kind.js (e.consts i) (ρ.consts i)

/-- The kind of a term of a decision about a row of table `T`. -/
def Term.jsKind (S : Schema) (T : Table) : Term → Option JsKind
  | .subj c => (S.colInfo T c).map (·.2.js)
  | .loc _ _ => none
  | .viewer => some .ref
  | .viewerCol c =>
    match S.authUser with
    | some u => (S.colInfo u c).map (·.2.js)
    | none => none
  | .lit x => some x.kind.js
  | .const i => (S.consts[i]?).map (·.kind.js)

def JsKind.isRef : JsKind → Bool
  | .ref => true
  | _ => false

/-- Whether a decision's JavaScript computes its two-valued reading: every
comparison is between values of compatible kinds, `includes` and `=== true`
see no row handle, and there is no `EXISTS` or ordered comparison. -/
def SqlB.jsTyped (S : Schema) (T : Table) : SqlB → Bool
  | .tt | .ff | .viewerPresent => true
  | .cmp a op b =>
    (match op with
     | .eq | .ne | .is | .isNot => true
     | _ => false)
      && (match a.jsKind S T, b.jsKind S T with
          | some ka, some kb => ka.compat kb
          | _, _ => false)
  | .inList a xs =>
    match a.jsKind S T with
    | some ka =>
      !ka.isRef && xs.all fun x =>
        match x.jsKind S T with
        | some kx => !kx.isRef && kx.compat ka
        | none => false
    | none => false
  | .truthy a => decide (a.jsKind S T = some .bool)
  | .isNull a _ => (a.jsKind S T).isSome
  | .exist _ _ => false
  | .and a b | .or a b => a.jsTyped S T && b.jsTyped S T
  | .not a => a.jsTyped S T

theorem Enc.null_iff {k : JsKind} {j : JsVal} {v : Val} (h : Enc k j v) :
    (j = .null ↔ v = .null) := by
  rcases h with ⟨rfl, rfl⟩ | h
  · simp
  · cases k with
    | bool =>
      obtain ⟨b, rfl, hv⟩ := h
      have : v ≠ .null := fun hn => by subst hn; cases b <;> simp [Val.key] at hv
      simp [this]
    | num =>
      obtain ⟨d, rfl, hv⟩ := h
      have : v ≠ .null := fun hn => by subst hn; simp [Val.key] at hv
      simp [this]
    | str =>
      obtain ⟨s, rfl, rfl⟩ := h
      simp
    | ref =>
      obtain ⟨s, hj, rfl⟩ := h
      rcases hj with rfl | rfl <;> simp

theorem strictEq_null (j : JsVal) : j.strictEq .null = decide (j = .null) := by
  cases j <;> simp [JsVal.strictEq]

theorem null_strictEq (j : JsVal) : JsVal.strictEq .null j = decide (j = .null) := by
  cases j <;> simp [JsVal.strictEq]

theorem Enc.idOf_ne_null {k : JsKind} {j : JsVal} {v : Val} (h : Enc k j v) (hv : v ≠ .null) :
    j.idOf ≠ .null := by
  have hj : j ≠ .null := fun hn => hv (h.null_iff.mp hn)
  cases j <;> simp [JsVal.idOf] at hj ⊢

/-- `idOf(a) === idOf(b)` on values of compatible kinds is SQL's `IS`. -/
theorem enc_eq {k1 k2 : JsKind} {j1 j2 : JsVal} {v1 v2 : Val} (h1 : Enc k1 j1 v1)
    (h2 : Enc k2 j2 v2) (hc : k1.compat k2 = true) :
    j1.idOf.strictEq j2.idOf = v1.same v2 := by
  by_cases hv1 : v1 = .null
  · have hj1 : j1 = .null := h1.null_iff.mpr hv1
    subst hv1 hj1
    by_cases hv2 : v2 = .null
    · have hj2 : j2 = .null := h2.null_iff.mpr hv2
      subst hv2 hj2
      rfl
    · have := h2.idOf_ne_null hv2
      show JsVal.strictEq .null j2.idOf = _
      rw [null_strictEq]
      simp [this, hv2]
  · by_cases hv2 : v2 = .null
    · have hj2 : j2 = .null := h2.null_iff.mpr hv2
      subst hv2 hj2
      have := h1.idOf_ne_null hv1
      show j1.idOf.strictEq .null = _
      rw [strictEq_null]
      simp [this, hv1]
    · rcases h1 with ⟨hn, _⟩ | h1
      · exact absurd hn hv1
      · rcases h2 with ⟨hn, _⟩ | h2
        · exact absurd hn hv2
        · cases k1 <;> cases k2 <;> simp [JsKind.compat] at hc
          · obtain ⟨a, rfl, ha⟩ := h1
            obtain ⟨b, rfl, hb⟩ := h2
            simp only [JsVal.idOf, JsVal.strictEq, Val.same, ha, hb]
            cases a <;> cases b <;> decide
          · obtain ⟨a, rfl, ha⟩ := h1
            obtain ⟨b, rfl, hb⟩ := h2
            simp [JsVal.idOf, JsVal.strictEq, Val.same, ha, hb]
          · obtain ⟨a, rfl, rfl⟩ := h1
            obtain ⟨b, rfl, rfl⟩ := h2
            simp [JsVal.idOf, JsVal.strictEq, Val.same, Val.key]
          · obtain ⟨a, rfl, rfl⟩ := h1
            obtain ⟨b, hb, rfl⟩ := h2
            rcases hb with rfl | rfl <;> simp [JsVal.idOf, JsVal.strictEq, Val.same, Val.key]
          · obtain ⟨a, ha, rfl⟩ := h1
            obtain ⟨b, rfl, rfl⟩ := h2
            rcases ha with rfl | rfl <;> simp [JsVal.idOf, JsVal.strictEq, Val.same, Val.key]
          · obtain ⟨a, ha, rfl⟩ := h1
            obtain ⟨b, hb, rfl⟩ := h2
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              simp [JsVal.idOf, JsVal.strictEq, Val.same, Val.key]

theorem Enc.idOf_eq {k : JsKind} {j : JsVal} {v : Val} (h : Enc k j v) (hk : k.isRef = false) :
    j.idOf = j := by
  rcases h with ⟨_, rfl⟩ | h
  · rfl
  · cases k with
    | bool => obtain ⟨b, rfl, _⟩ := h; rfl
    | num => obtain ⟨d, rfl, _⟩ := h; rfl
    | str => obtain ⟨s, rfl, _⟩ := h; rfl
    | ref => simp [JsKind.isRef] at hk

/-- A term's JavaScript value holds its SQL value. -/
theorem Term.js_enc {S : Schema} {T : Table} {e : JsEnv} {ρ : BEnv} (hrel : JsRel S T e ρ)
    {t : Term} {k : JsKind} (h : t.jsKind S T = some k) : Enc k (t.js e) (t.eval ρ) := by
  cases t with
  | subj c =>
    simp only [Term.jsKind, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    exact hrel.img c p hp
  | loc j c => simp [Term.jsKind] at h
  | viewer =>
    simp only [Term.jsKind, Option.some.injEq] at h
    subst h
    cases hv : e.viewer with
    | none => exact Or.inl ⟨by simpa [Term.eval] using (hrel.viewerNone hv).1, by simp [Term.js, hv]⟩
    | some v => simpa [Term.js, Term.eval, hv] using (hrel.viewerSome v hv).2.1
  | viewerCol c =>
    simp only [Term.jsKind] at h
    split at h
    · rename_i u hu
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      cases hv : e.viewer with
      | none =>
        exact Or.inl ⟨by simpa [Term.eval] using (hrel.viewerNone hv).2 c, by simp [Term.js, hv]⟩
      | some v => simpa [Term.js, Term.eval, hv] using (hrel.viewerSome v hv).2.2 u c p hu hp
    · cases h
  | lit x =>
    simp only [Term.jsKind, Option.some.injEq] at h
    subst h
    cases x with
    | str s => exact Or.inr ⟨s, rfl, rfl⟩
    | int n => exact Or.inr ⟨Dyadic.ofInt n, rfl, rfl⟩
    | bool b => exact Or.inr ⟨b, rfl, rfl⟩
  | const i =>
    simp only [Term.jsKind, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact hrel.consts i d hd

/-- A typed decision's JavaScript computes its two-valued reading on the row
the image holds. -/
theorem evalJs_eq_eval2 {S : Schema} {T : Table} {e : JsEnv} {ρ : BEnv} (hrel : JsRel S T e ρ)
    (db : DB) : ∀ {b : SqlB}, b.jsTyped S T = true → b.evalJs e = b.eval2 db ρ := by
  intro b
  induction b with
  | tt => intro _; rfl
  | ff => intro _; rfl
  | cmp a op b =>
    intro h
    simp only [SqlB.jsTyped, Bool.and_eq_true] at h
    obtain ⟨hop, hk⟩ := h
    split at hk
    · rename_i ka kb hka hkb
      have key := enc_eq (Term.js_enc hrel hka) (Term.js_enc hrel hkb) hk
      cases op <;> simp at hop <;> simp [SqlB.evalJs, SqlB.eval2, CmpOp.holds, key]
    · cases hk
  | inList a xs =>
    intro h
    simp only [SqlB.jsTyped] at h
    split at h
    · rename_i ka hka
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      obtain ⟨hnr, hall⟩ := h
      simp only [SqlB.evalJs, SqlB.eval2]
      apply any_congr_mem
      intro x hx
      have hx' := hall x hx
      split at hx'
      · rename_i kx hkx
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx'
        have ex := Term.js_enc hrel hkx
        have ea := Term.js_enc hrel hka
        have key := enc_eq ex ea hx'.2
        rw [ex.idOf_eq hx'.1, ea.idOf_eq hnr] at key
        rw [key, Val.same_symm]
      · cases hx'
    · cases h
  | truthy a =>
    intro h
    simp only [SqlB.jsTyped, decide_eq_true_eq] at h
    have ea := Term.js_enc hrel h
    have eb : Enc .bool (.bool true) (.int 1) := Or.inr ⟨true, rfl, rfl⟩
    have key := enc_eq ea eb rfl
    rw [ea.idOf_eq rfl] at key
    simpa [SqlB.evalJs, SqlB.eval2, JsVal.idOf] using key
  | isNull a neg =>
    intro h
    simp only [SqlB.jsTyped, Option.isSome_iff_exists] at h
    obtain ⟨k, hk⟩ := h
    have ea := Term.js_enc hrel hk
    simp only [SqlB.evalJs, SqlB.eval2, strictEq_null]
    congr 1
    exact decide_eq_decide.mpr ea.null_iff
  | exist t c => intro h; simp [SqlB.jsTyped] at h
  | viewerPresent =>
    intro _
    simp only [SqlB.evalJs, SqlB.eval2]
    cases hv : e.viewer with
    | none => simp [(hrel.viewerNone hv).1]
    | some v => simp [(hrel.viewerSome v hv).1]
  | and a b iha ihb =>
    intro h
    simp only [SqlB.jsTyped, Bool.and_eq_true] at h
    simp [SqlB.evalJs, SqlB.eval2, iha h.1, ihb h.2]
  | or a b iha ihb =>
    intro h
    simp only [SqlB.jsTyped, Bool.and_eq_true] at h
    simp [SqlB.evalJs, SqlB.eval2, iha h.1, ihb h.2]
  | not a iha =>
    intro h
    simp only [SqlB.jsTyped] at h
    simp [SqlB.evalJs, SqlB.eval2, iha h]

/-- Whether a decision's term is the lowering of its question, up to the
normal form, with a JavaScript form that computes it: the lowering has no
`EXISTS` and the term is typed for the question's table `T`. -/
def checkJs (S : Schema) (T : Table) (l : Lowered) (b : SqlB) : Bool :=
  match l with
  | .sql g => g.pure && b.jsTyped S T && decide (norm g = norm b)
  | .residual => false

/-- **JavaScript decision site.** For a decision that `checkJs` accepts, the
JavaScript evaluation of its expression on an image equals the question's
meaning on the row the image holds, for every viewer, signed in or not. -/
theorem js_bridge {S : Schema} {R : Rules} {w : World} (hf : Fits S w) {q : Question}
    {b : SqlB} (hc : checkJs S (S.rowTable q.table) (lower S R q) b = true) {row : Row}
    (hrow : S.SubjOK w.db q row) {e : JsEnv} {ρ : BEnv} (hag : Agree S w ρ)
    (hsubj : ρ.subj = row) (hloc : ρ.locals = [])
    (hrel : JsRel S (S.rowTable q.table) e ρ) :
    b.evalJs e = meaning S R w q row := by
  cases hl : lower S R q with
  | residual => simp [checkJs, hl] at hc
  | sql g =>
    simp only [checkJs, hl, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hpure, hty⟩, hnorm⟩ := hc
    rw [evalJs_eq_eval2 hrel w.db hty, ← norm_sound2 w.db b ρ, ← hnorm, norm_sound2,
      lower_sound2 hf hl hpure hrow hag hsubj hloc]

end Noon
