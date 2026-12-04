import Noon.Lower

/-
Soundness of the lowering in `Noon/Lower.lean` for every schema, policy,
database satisfying the schema, and viewer, signed in or not; soundness of
the normal form `check` compares; and the two theorems that turn one
evaluation of `check` into the equality of an emitted boolean and the rules'
meaning.
-/
namespace Noon

/-! ## Terms under more aliases -/

def Term.bound (d : Nat) : Term → Bool
  | .col a _ => decide (a < d)
  | _ => true

theorem Term.eval_push {t : Term} {ρ : SEnv} (h : t.bound ρ.rows.length = true) (r : Row) :
    t.eval (ρ.push r) = t.eval ρ := by
  cases t with
  | col a c =>
    simp only [Term.bound, decide_eq_true_eq] at h
    simp [Term.eval, SEnv.push, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | viewer => rfl
  | param i => rfl
  | lit x => rfl

theorem Term.bound_succ {t : Term} {d : Nat} (h : t.bound d = true) : t.bound (d + 1) = true := by
  cases t with
  | col a c =>
    simp only [Term.bound, decide_eq_true_eq] at h ⊢
    omega
  | viewer => rfl
  | param i => rfl
  | lit x => rfl

/-! ## The relation between a rule's row variables and SQL aliases -/

def VBind.ok (db : DB) (ρ : SEnv) (b : VBind) (row : Row) : Prop :=
  match b with
  | .row a t => ρ.rows[a]? = some row ∧ row ∈ db t
  | .id term nn =>
    row.col 0 = term.eval ρ ∧ term.bound ρ.rows.length = true
      ∧ (nn = true → term.eval ρ ≠ .null)

def Rel (db : DB) (σ : List VBind) (rows : List Row) (ρ : SEnv) : Prop :=
  σ.length = rows.length ∧ ∀ i b, σ[i]? = some b → VBind.ok db ρ b (rows.getD i [])

theorem VBind.ok_push {db : DB} {ρ : SEnv} {b : VBind} {row : Row} (h : VBind.ok db ρ b row)
    (r : Row) : VBind.ok db (ρ.push r) b row := by
  cases b with
  | row a t =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, h2⟩
    have hlt : a < ρ.rows.length := (List.getElem?_eq_some_iff.mp h1).1
    simp [SEnv.push, List.getElem?_append_left hlt, h1]
  | id term nn =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [Term.eval_push h2]; exact h1
    · simpa [SEnv.push] using Term.bound_succ h2
    · rw [Term.eval_push h2]; exact h3

theorem Rel.push {db : DB} {σ : List VBind} {rows : List Row} {ρ : SEnv}
    (h : Rel db σ rows ρ) (r : Row) : Rel db σ rows (ρ.push r) :=
  ⟨h.1, fun i b hb => VBind.ok_push (h.2 i b hb) r⟩

theorem Rel.snoc {db : DB} {σ : List VBind} {rows : List Row} {ρ : SEnv}
    (h : Rel db σ rows ρ) {t : Table} {r : Row} (hr : r ∈ db t) :
    Rel db (σ ++ [.row ρ.rows.length t]) (rows ++ [r]) (ρ.push r) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i b hb
  by_cases hi : i < σ.length
  · rw [List.getElem?_append_left hi] at hb
    have := VBind.ok_push (h.2 i b hb) r
    have hi' : i < rows.length := h.1 ▸ hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi'] using this
  · have hi' : i = σ.length := by
      have : i < (σ ++ [VBind.row ρ.rows.length t]).length :=
        (List.getElem?_eq_some_iff.mp hb).1
      simp at this
      omega
    subst hi'
    simp at hb
    subst hb
    refine ⟨by simp [SEnv.push, List.getD_eq_getElem?_getD, h.1], ?_⟩
    simpa [List.getD_eq_getElem?_getD, h.1] using hr

theorem Rel.cons {db : DB} {σ : List VBind} {rows : List Row} {ρ : SEnv} {b : VBind} {row : Row}
    (hb : VBind.ok db ρ b row) (h : Rel db σ rows ρ) : Rel db (b :: σ) (row :: rows) ρ := by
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

theorem Rel.nil {db : DB} {ρ : SEnv} : Rel db [] [] ρ :=
  ⟨rfl, fun i b hb => by simp at hb⟩

theorem Viewer.bind_ne_null {v : Viewer} (h : v.isSome = true) : v.bind ≠ .null := by
  cases v with
  | none => simp at h
  | some s => simp [Viewer.bind]

/-! ## Scalars and arguments -/

theorem trT_sound {S : Schema} {db : DB} (hwf : S.WF db) {σ : List VBind} {rows : List Row}
    {ρ : SEnv} {v : Viewer} (hrel : Rel db σ rows ρ) (hv : ρ.viewer = v.bind)
    {t : NT} {term : Term} {nn : Bool} (h : trT S σ t = some (term, nn)) :
    term.eval ρ = t.eval rows v ∧ term.bound ρ.rows.length = true
      ∧ (nn = true → (v.isSome = true ∨ t.usesViewer = false) → t.eval rows v ≠ .null) := by
  cases t with
  | col x c =>
    simp only [trT] at h
    split at h
    · rename_i a tb hσ
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := hrel.2 x _ hσ
      have hlt : a < ρ.rows.length := (List.getElem?_eq_some_iff.mp h1).1
      refine ⟨?_, by simpa [Term.bound] using hlt, ?_⟩
      · simp [Term.eval, NT.eval, List.getD_eq_getElem?_getD, h1]
      · intro hnn _
        exact hwf tb _ h2 c hnn
    · rename_i term' nn' hσ
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2, h3⟩ := hrel.2 x _ hσ
        subst hc
        refine ⟨by simpa [NT.eval] using h1.symm, h2, ?_⟩
        intro hnn _
        show (rows.getD x []).col 0 ≠ .null
        rw [h1]
        exact h3 hnn
      · simp at h
    · simp at h
  | viewerId =>
    simp only [trT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [Term.eval, NT.eval, hv], rfl, ?_⟩
    intro _ hvv
    cases hvv with
    | inl hs => simpa [NT.eval] using Viewer.bind_ne_null hs
    | inr hu => simp [NT.usesViewer] at hu
  | lit x =>
    simp only [trT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    intro hnn _
    simpa [NT.eval] using hnn

theorem trArgs_sound {S : Schema} {db : DB} (hwf : S.WF db) {σ : List VBind} {rows : List Row}
    {ρ : SEnv} {v : Viewer} (hrel : Rel db σ rows ρ) (hv : ρ.viewer = v.bind) :
    ∀ (args : List NArg) (σ' : List VBind), trArgs S σ args = some σ' →
      (v.isSome = true ∨ args.any (·.usesViewer) = false) →
      Rel db σ' (args.map (·.eval rows v)) ρ := by
  intro args
  induction args with
  | nil =>
    intro σ' h _
    simp only [trArgs, Option.some.injEq] at h
    subst h
    exact Rel.nil
  | cons a as ih =>
    intro σ' h hvv
    simp only [trArgs] at h
    split at h
    · rename_i b bs hb hbs
      simp only [Option.some.injEq] at h
      subst h
      have hvv' : v.isSome = true ∨ as.any (·.usesViewer) = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact .inr h.2
      refine Rel.cons ?_ (ih bs hbs hvv')
      cases a with
      | row x =>
        simp only [trArg] at hb
        simpa [NArg.eval] using hrel.2 x b hb
      | idOf t =>
        simp only [trArg] at hb
        split at hb
        · rename_i term nn ht
          simp only [Option.some.injEq] at hb
          subst hb
          obtain ⟨h1, h2, h3⟩ := trT_sound hwf hrel hv ht
          refine ⟨by simp [NArg.eval, Row.col, h1], h2, ?_⟩
          intro hnn
          rw [h1]
          apply h3 hnn
          cases hvv with
          | inl h => exact .inl h
          | inr h =>
            simp only [List.any_cons, Bool.or_eq_false_iff] at h
            exact .inr (by simpa [NArg.usesViewer] using h.1)
        · simp at hb
    · simp at h

/-! ## Conditions -/

theorem any_congr_mem {α} {l : List α} {f g : α → Bool} (h : ∀ r ∈ l, f r = g r) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self), ih (fun r hr => h r (List.mem_cons_of_mem a hr))]

/-- A translated condition evaluates, in SQL's three-valued logic, to the
    two-valued Noon answer: never `NULL`. -/
theorem tr_sound {S : Schema} {db : DB} (hwf : S.WF db) {v : Viewer} :
    ∀ (e : NE) (σ : List VBind) (d : Nat) (q : SqlB) (rows : List Row) (ρ : SEnv),
      tr S e σ d = some q → Rel db σ rows ρ → ρ.rows.length = d → ρ.viewer = v.bind →
      (v.isSome = true ∨ e.usesViewer = false) →
      q.eval db ρ = .ofBool (e.eval db v rows) := by
  intro e
  induction e with
  | tt =>
    intro σ d q rows ρ h _ _ _ _
    simp only [tr, Option.some.injEq] at h
    subst h; rfl
  | ff =>
    intro σ d q rows ρ h _ _ _ _
    simp only [tr, Option.some.injEq] at h
    subst h; rfl
  | eq a b =>
    intro σ d q rows ρ h hrel _ hv hvv
    simp only [tr] at h
    split at h
    · rename_i a' na b' nb ha hb
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ea, _, nna⟩ := trT_sound hwf hrel hv ha
      obtain ⟨eb, _, nnb⟩ := trT_sound hwf hrel hv hb
      have hva : v.isSome = true ∨ a.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.1
      have hvb : v.isSome = true ∨ b.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.2
      simp only [SqlB.eval_cmp, ea, eb, NE.eval]
      by_cases hn : (na && nb) = true
      · simp only [hn, ite_true, CmpOp.eval]
        simp only [Bool.and_eq_true] at hn
        rw [Val.eq3_of_ne_null (nna hn.1 hva) (nnb hn.2 hvb)]
      · simp [hn, CmpOp.eval]
    · simp at h
  | ne a b =>
    intro σ d q rows ρ h hrel _ hv hvv
    simp only [tr] at h
    split at h
    · rename_i a' na b' nb ha hb
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ea, _, nna⟩ := trT_sound hwf hrel hv ha
      obtain ⟨eb, _, nnb⟩ := trT_sound hwf hrel hv hb
      have hva : v.isSome = true ∨ a.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.1
      have hvb : v.isSome = true ∨ b.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.2
      simp only [SqlB.eval_cmp, ea, eb, NE.eval]
      by_cases hn : (na && nb) = true
      · simp only [hn, ite_true, CmpOp.eval]
        simp only [Bool.and_eq_true] at hn
        rw [Val.eq3_of_ne_null (nna hn.1 hva) (nnb hn.2 hvb)]
        simp
      · simp [hn, CmpOp.eval]
    · simp at h
  | and a b iha ihb =>
    intro σ d q rows ρ h hrel hd hv hvv
    simp only [tr] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h
      subst h
      have hva : v.isSome = true ∨ a.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.1
      have hvb : v.isSome = true ∨ b.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.2
      simp [iha σ d a' rows ρ ha hrel hd hv hva, ihb σ d b' rows ρ hb hrel hd hv hvb, NE.eval]
    · simp at h
  | or a b iha ihb =>
    intro σ d q rows ρ h hrel hd hv hvv
    simp only [tr] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h
      subst h
      have hva : v.isSome = true ∨ a.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.1
      have hvb : v.isSome = true ∨ b.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.2
      simp [iha σ d a' rows ρ ha hrel hd hv hva, ihb σ d b' rows ρ hb hrel hd hv hvb, NE.eval]
    · simp at h
  | not a iha =>
    intro σ d q rows ρ h hrel hd hv hvv
    simp only [tr] at h
    split at h
    · rename_i a' ha
      simp only [Option.some.injEq] at h
      subst h
      have hva : v.isSome = true ∨ a.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => exact .inr (by simpa [NE.usesViewer] using h)
      simp [iha σ d a' rows ρ ha hrel hd hv hva, NE.eval]
    · simp at h
  | has tag a =>
    intro σ d q rows ρ h hrel hd hv _
    simp only [tr] at h
    split at h
    · rename_i a' na ha
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ea, hbound, _⟩ := trT_sound hwf hrel hv ha
      simp only [SqlB.eval_exist, SqlB.eval_cmp, NE.eval, TV.ofBool_inj]
      apply any_congr_mem
      intro r _
      rw [Term.eval_push hbound, ea]
      simp [Term.eval, SEnv.push, CmpOp.eval, ← hd]
    · simp at h
  | any t c ih =>
    intro σ d q rows ρ h hrel hd hv hvv
    simp only [tr] at h
    split at h
    · rename_i c' hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [SqlB.eval_exist, NE.eval, TV.ofBool_inj]
      apply any_congr_mem
      intro r hr
      have hrel' := hrel.snoc hr
      rw [hd] at hrel'
      have := ih (σ ++ [.row d t]) (d + 1) c' (rows ++ [r]) (ρ.push r) hc hrel'
        (by simp [SEnv.push, hd]) (by simpa [SEnv.push] using hv)
        (by simpa [NE.usesViewer] using hvv)
      simp [this]
    · simp at h
  | call args body ih =>
    intro σ d q rows ρ h hrel hd hv hvv
    simp only [tr] at h
    split at h
    · rename_i σ' hargs
      have hva : v.isSome = true ∨ args.any (·.usesViewer) = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.1
      have hvb : v.isSome = true ∨ body.usesViewer = false := by
        cases hvv with
        | inl h => exact .inl h
        | inr h => simp only [NE.usesViewer, Bool.or_eq_false_iff] at h; exact .inr h.2
      have hrel' := trArgs_sound hwf hrel hv args σ' hargs hva
      simpa [NE.eval] using ih σ' d q _ ρ h hrel' hd hv hvb
    · simp at h

end Noon


namespace Noon

/-! ## Rules -/

theorem rejects_sound {db : DB} {c : SqlB} {ρ : SEnv} (h : rejects c = true)
    (hv : ρ.viewer = .null) : (c.eval db ρ).isTrue = false := by
  induction c with
  | cmp a op b =>
    simp only [rejects, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    cases h with
    | inl h =>
      cases a <;> simp [Term.isViewer] at h
      simp [Term.eval, CmpOp.eval, hv]
    | inr h =>
      cases b <;> simp [Term.isViewer] at h
      simp [Term.eval, CmpOp.eval, hv]
  | and a b iha ihb =>
    simp only [rejects, Bool.or_eq_true] at h
    cases h with
    | inl h => simp [iha h]
    | inr h => simp [ihb h]
  | _ => simp [rejects] at h

/-- A rule's guarded body is the two-valued "this rule applies and its
    condition holds", for signed-in and public requests alike. -/
theorem ruleSql_sound {S : Schema} {db : DB} (hwf : S.WF db) {v : Viewer} {r : Rule}
    {σ : List VBind} {d : Nat} {q : SqlB} {row : Row} {ρ : SEnv}
    (h : ruleSql S r σ d = some q) (hrel : Rel db σ [row] ρ) (hd : ρ.rows.length = d)
    (hv : ρ.viewer = v.bind) :
    q.eval db ρ = .ofBool ((r.audience = .pub || v.isSome)
      && (match r.cond with
          | none => true
          | some c => c.eval db v [row])) := by
  unfold ruleSql at h
  cases hc : r.cond with
  | none =>
    rw [hc] at h
    simp only [Option.some.injEq] at h
    subst h
    cases ha : r.audience <;> cases v <;> simp [Viewer.bind, hv]
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · simp at h
    · rename_i hpub
      split at h
      · simp at h
      · rename_i body hbody
        simp only [Option.some.injEq] at h
        subst h
        cases ha : r.audience with
        | pub =>
          have hu : c.usesViewer = false := by simpa [ha] using hpub
          have := tr_sound hwf c σ d body [row] ρ hbody hrel hd hv (.inr hu)
          simp [this]
        | viewer =>
          cases v with
          | some u =>
            have := tr_sound hwf c σ d body [row] ρ hbody hrel hd hv (.inl rfl)
            by_cases hr : viewerNullRejecting body = true <;> simp [hr, this, hv, Viewer.bind]
          | none =>
            have hnull : ρ.viewer = .null := by simpa [Viewer.bind] using hv
            by_cases hr : viewerNullRejecting body = true
            · cases body with
              | exist t c' =>
                simp only [viewerNullRejecting] at hr
                have : ∀ r, (c'.eval db (ρ.push r)).isTrue = false := fun r =>
                  rejects_sound hr (by simpa [SEnv.push] using hnull)
                simp [viewerNullRejecting, hr, this]
              | _ => simp [viewerNullRejecting] at hr
            · simp [hr, hnull]

theorem orAll_cons (db : DB) (ρ : SEnv) (q : SqlB) (qs : List SqlB) :
    (orAll (q :: qs)).eval db ρ = (q.eval db ρ).or ((orAll qs).eval db ρ) := by
  cases qs <;> simp [orAll]

theorem rulesSql_sound {S : Schema} {db : DB} (hwf : S.WF db) {v : Viewer} {eff : Effect}
    {a : Action} {σ : List VBind} {d : Nat} {row : Row} {ρ : SEnv}
    (hrel : Rel db σ [row] ρ) (hd : ρ.rows.length = d) (hv : ρ.viewer = v.bind) :
    ∀ (pol : Policy) (qs : List SqlB), rulesSql S eff a σ d pol = some qs →
      (orAll qs).eval db ρ
        = .ofBool (pol.any (fun r => r.effect = eff && r.fires db v a row)) := by
  intro pol
  induction pol with
  | nil =>
    intro qs h
    simp only [rulesSql, Option.some.injEq] at h
    subst h
    rfl
  | cons r rs ih =>
    intro qs h
    simp only [rulesSql] at h
    split at h
    · rename_i hm
      split at h
      · rename_i q qs' hq hqs
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        rw [orAll_cons, ruleSql_sound hwf hq hrel hd hv, ih qs' hqs]
        have hm2 : a ∈ r.actions := by simpa using hm.2
        simp [Rule.fires, hm.1, hm2]
        cases r with
        | mk e ac au c => cases c <;> rfl
      · simp at h
    · rename_i hm
      rw [ih qs h]
      have : (decide (r.effect = eff) && r.fires db v a row) = false := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hm
        by_cases he : r.effect = eff
        · have hna : a ∉ r.actions := by simpa using hm he
          simp [Rule.fires, hna]
        · simp [he]
      simp [this]

/-- `(allow₁ OR …) AND NOT (forbid₁ OR …)` is the general definition of a
    policy's own rules. -/
theorem ownSql_sound {S : Schema} {db : DB} (hwf : S.WF db) {v : Viewer} {pol : Policy}
    {a : Action} {σ : List VBind} {d : Nat} {q : SqlB} {row : Row} {ρ : SEnv}
    (h : ownSql S pol a σ d = some q) (hrel : Rel db σ [row] ρ) (hd : ρ.rows.length = d)
    (hv : ρ.viewer = v.bind) :
    q.eval db ρ = .ofBool (own db v pol a row) := by
  unfold ownSql at h
  split at h
  · rename_i al fb hal hfb
    simp only [Option.some.injEq] at h
    subst h
    have h1 := rulesSql_sound hwf hrel hd hv pol al hal
    have h2 := rulesSql_sound hwf hrel hd hv pol fb hfb
    by_cases he : fb.isEmpty = true
    · have : fb = [] := by simpa using he
      subst this
      simp only [orAll, SqlB.eval_ff] at h2
      have h2' := h2.symm
      simp only [TV.ofBool_eq_ff] at h2'
      simp [he, h1, own, h2']
    · simp [he, h1, h2, own]
  · simp at h

/-! ## Questions -/

/-- A question on a row of a scope (or of a global entity). -/
theorem scopeSql_sound {S : Schema} {db : DB} (hwf : S.WF db) {tbl : Table} {pol : Policy}
    {a : Action} {q : SqlB} (h : scopeSql S tbl pol a = some q) (v : Viewer) {row : Row}
    (hrow : row ∈ db tbl) (params : List Val) :
    q.eval db ⟨[row], v.bind, params⟩ = .ofBool (own db v pol a row) := by
  refine ownSql_sound hwf h ?_ rfl rfl
  exact Rel.cons ⟨rfl, hrow⟩ Rel.nil

/-- A question on a row of a scoped entity, with the scope's question asked
    of `_scope` without fetching the scope row. -/
theorem scopedSql_sound {S : Schema} {db : DB} (hwf : S.WF db) {tbl scopeTbl : Table}
    {scopeCol : Col} {scopePol : Policy} {ownPol : Option Policy} {a : Action} {q : SqlB}
    (h : scopedSql S tbl scopeCol scopePol ownPol a = some q)
    (hfk : FK db tbl scopeCol scopeTbl) (v : Viewer) {row : Row} (hrow : row ∈ db tbl)
    (params : List Val) :
    q.eval db ⟨[row], v.bind, params⟩
      = .ofBool (scopedQ db v scopeTbl scopeCol scopePol ownPol a row) := by
  obtain ⟨p, hp, _, hpc⟩ := getRow_of_fk hfk hrow
  have hnn := (hfk row hrow).1
  have hrelp : Rel db [.id (.col 0 scopeCol) true] [p] ⟨[row], v.bind, params⟩ := by
    refine Rel.cons ⟨?_, ?_, ?_⟩ Rel.nil
    · simpa [Term.eval] using hpc
    · simp [Term.bound]
    · intro _; simpa [Term.eval] using hnn
  have hrelr : Rel db [.row 0 tbl] [row] ⟨[row], v.bind, params⟩ :=
    Rel.cons ⟨rfl, hrow⟩ Rel.nil
  unfold scopedSql at h
  simp only [scopedQ, hp]
  split at h
  · rename_i p' hp'
    simp only [Option.some.injEq] at h
    subst h
    simp [ownSql_sound hwf hp' hrelp rfl rfl]
  · rename_i p' pol hp'
    split at h
    · rename_i q' hq'
      simp only [Option.some.injEq] at h
      subst h
      simp [ownSql_sound hwf hp' hrelp rfl rfl, ownSql_sound hwf hq' hrelr rfl rfl]
    · simp at h
  · simp at h

/-! ## The normal form -/

theorem andApp_sound (db : DB) (ρ : SEnv) (a b : SqlB) :
    (andApp a b).eval db ρ = (a.eval db ρ).and (b.eval db ρ) := by
  induction a with
  | and x y _ ihy => simp [andApp, ihy, TV.and_assoc]
  | tt => simp [andApp]
  | _ => rfl

theorem orApp_sound (db : DB) (ρ : SEnv) (a b : SqlB) :
    (orApp a b).eval db ρ = (a.eval db ρ).or (b.eval db ρ) := by
  induction a with
  | or x y _ ihy => simp [orApp, ihy, TV.or_assoc]
  | ff => simp [orApp]
  | _ => rfl

theorem inChain_sound (db : DB) (ρ : SEnv) (x : Term) (ys : List Term) :
    (inChain x ys).eval db ρ = inEval (x.eval ρ) (ys.map (·.eval ρ)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => simp [inChain, inEval, CmpOp.eval]
    | cons z zs =>
      simp only [inChain, SqlB.eval_or, SqlB.eval_cmp, CmpOp.eval, ih]
      rfl

theorem norm_sound (db : DB) : ∀ (b : SqlB) (ρ : SEnv), (norm b).eval db ρ = b.eval db ρ := by
  intro b
  induction b with
  | and a b iha ihb => intro ρ; simp [norm, andApp_sound, iha, ihb]
  | or a b iha ihb => intro ρ; simp [norm, orApp_sound, iha, ihb]
  | not a iha => intro ρ; simp [norm, iha]
  | exist t c ih => intro ρ; simp [norm, ih]
  | inList x ys => intro ρ; simp [norm, inChain_sound]
  | isNull a neg => intro ρ; cases neg <;> simp [norm, CmpOp.eval, Term.eval]
  | _ => intro ρ; rfl

/-- If `check` accepts, the emitted SQL means what the translation means. -/
theorem check_sound {g : Option SqlB} {e : SqlB} (h : check g e = true) :
    ∃ q, g = some q ∧ ∀ db ρ, e.eval db ρ = q.eval db ρ := by
  cases g with
  | none => simp [check] at h
  | some q =>
    refine ⟨q, rfl, fun db ρ => ?_⟩
    simp only [check, decide_eq_true_eq] at h
    rw [← norm_sound db e ρ, ← norm_sound db q ρ, h]

/-- Translation validation for a scope question: one evaluation of `check`
    on the concrete rules and SQL proves the SQL equal to the general
    definition on every database and for every viewer. -/
theorem scope_valid {S : Schema} {tbl : Table} {pol : Policy} {a : Action} {emitted : SqlB}
    (hc : check (scopeSql S tbl pol a) emitted = true)
    {db : DB} (hwf : S.WF db) (v : Viewer) {row : Row} (hrow : row ∈ db tbl)
    (params : List Val) :
    emitted.eval db ⟨[row], v.bind, params⟩ = .ofBool (own db v pol a row) := by
  obtain ⟨q, hq, he⟩ := check_sound hc
  rw [he, scopeSql_sound hwf hq v hrow params]

/-- Translation validation for a question on a scoped entity. -/
theorem scoped_valid {S : Schema} {tbl : Table} {scopeCol : Col} {scopePol : Policy}
    {ownPol : Option Policy} {a : Action} {emitted : SqlB}
    (hc : check (scopedSql S tbl scopeCol scopePol ownPol a) emitted = true)
    {db : DB} (hwf : S.WF db) {scopeTbl : Table} (hfk : FK db tbl scopeCol scopeTbl)
    (v : Viewer) {row : Row} (hrow : row ∈ db tbl) (params : List Val) :
    emitted.eval db ⟨[row], v.bind, params⟩
      = .ofBool (scopedQ db v scopeTbl scopeCol scopePol ownPol a row) := by
  obtain ⟨q, hq, he⟩ := check_sound hc
  rw [he, scopedSql_sound hwf hq hfk v hrow params]

end Noon
