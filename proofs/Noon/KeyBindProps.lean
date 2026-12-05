import Noon.KeyBind

/-
Properties of the `KeyBind` dispatch model over all dialog stacks, active
element kinds, keyboard events, and binding lists. The eight exported theorems
in `Noon.KeyBind`:

- `dispatch_default_prevented_none`
- `dispatch_composing_none`
- `dispatch_dialog_escape_none`
- `dispatch_dialog_scope_isolation`
- `dispatch_page_scope_when_no_dialog`
- `dispatch_text_field_requires_modifier`
- `dispatch_interactive_skips_bare_enter_space`
- `dispatch_first_eligible`
-/
namespace Noon
namespace KeyBind

private theorem find?_eq_some_iff {α : Type} (p : α → Bool) (xs : List α) (b : α) :
    xs.find? p = some b ↔
      ∃ pre suf, xs = pre ++ b :: suf ∧ p b = true ∧ ∀ x ∈ pre, p x = false := by
  induction xs with
  | nil =>
    constructor
    · intro h
      simp [List.find?] at h
    · rintro ⟨pre, suf, heq, _, _⟩
      cases pre <;> simp at heq
  | cons a as ih =>
    constructor
    · intro h
      simp only [List.find?] at h
      cases hp : p a with
      | true =>
        rw [hp] at h
        injection h with hab
        subst hab
        exact ⟨[], as, rfl, hp, fun _ hx => nomatch hx⟩
      | false =>
        rw [hp] at h
        obtain ⟨pre, suf, heq, hpb, hpre⟩ := ih.mp h
        refine ⟨a :: pre, suf, by simp [heq], hpb, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hp
        · exact hpre x hx'
    · rintro ⟨pre, suf, heq, hpb, hpre⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        simp [List.find?, hpb]
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, htail⟩ := heq
        have hpa : p a = false := hpre a (List.mem_cons_self ..)
        simp only [List.find?, hpa]
        exact ih.mpr ⟨cs, suf, htail, hpb, fun x hx => hpre x (List.mem_cons_of_mem a hx)⟩

private theorem dispatch_some_matches {openDialogs : List Nat} {active : ActiveKind}
    {ev : KeyEvent} {bindings : List Binding} {b : Binding}
    (h : dispatchKey openDialogs active ev bindings = some b) :
    globalSuppressed openDialogs ev = false ∧
      bindingMatches openDialogs.getLast? active ev b = true := by
  unfold dispatchKey at h
  cases hsup : globalSuppressed openDialogs ev with
  | true =>
    rw [hsup] at h
    simp at h
  | false =>
    rw [hsup] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, hm, _⟩ := (find?_eq_some_iff _ _ _).mp h
    exact ⟨rfl, hm⟩

/-- A previously `preventDefault()`-ed keyboard event never matches any binding. -/
theorem dispatch_default_prevented_none (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding)
    (h : ev.defaultPrevented = true) :
    dispatchKey openDialogs active ev bindings = none := by
  simp [dispatchKey, globalSuppressed, h]

/-- Events during IME composition (`isComposing = true` or `keyCode = 229`)
never match any binding. -/
theorem dispatch_composing_none (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding)
    (h : ev.isComposing = true ∨ ev.keyCode = 229) :
    dispatchKey openDialogs active ev bindings = none := by
  rcases h with hc | hk
  · simp [dispatchKey, globalSuppressed, hc]
  · simp [dispatchKey, globalSuppressed, hk]

/-- `Escape` never matches an `on_key` binding while any modal dialog is open. -/
theorem dispatch_dialog_escape_none (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding)
    (hne : openDialogs ≠ []) (hesc : ev.key = "Escape") :
    dispatchKey openDialogs active ev bindings = none := by
  cases openDialogs with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [dispatchKey, globalSuppressed, hesc]

/-- When `openDialogs` has topmost dialog `d`, any matched binding belongs to `d`. -/
theorem dispatch_dialog_scope_isolation (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding) (d : Nat) (b : Binding)
    (htop : openDialogs.getLast? = some d)
    (h : dispatchKey openDialogs active ev bindings = some b) :
    b.scope = some d := by
  have hm := (dispatch_some_matches h).2
  rw [htop] at hm
  simp only [bindingMatches, Bool.and_eq_true] at hm
  exact beq_iff_eq.mp hm.1.1.1.1.1.1.1

/-- When no modal dialog is open, any matched binding belongs to the page scope. -/
theorem dispatch_page_scope_when_no_dialog (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding) (b : Binding)
    (hempty : openDialogs = [])
    (h : dispatchKey openDialogs active ev bindings = some b) :
    b.scope = none := by
  subst hempty
  have hm := (dispatch_some_matches h).2
  simp only [List.getLast?, bindingMatches, Bool.and_eq_true] at hm
  exact beq_iff_eq.mp hm.1.1.1.1.1.1.1

/-- When focus is in a text field, any matched binding has `ctrl`, `alt`, or `meta`. -/
theorem dispatch_text_field_requires_modifier (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding) (b : Binding)
    (hact : active = .text)
    (h : dispatchKey openDialogs active ev bindings = some b) :
    b.ctrl = true ∨ b.alt = true ∨ b.meta = true := by
  subst hact
  have hm := (dispatch_some_matches h).2
  simp only [bindingMatches, beq_self_eq_true, Bool.true_and, Bool.not_not,
    Bool.and_eq_true, Bool.or_eq_true] at hm
  rcases hm.1.1.1.1.1.1.2 with (hc | ha) | hmt
  · exact Or.inl hc
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr hmt)

/-- When focus is on an interactive control (`button` or `a[href]`), dispatch
never matches an unmodified non-character `Enter` or `Space` binding. -/
theorem dispatch_interactive_skips_bare_enter_space (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding) (b : Binding)
    (hact : active = .interactive)
    (h : dispatchKey openDialogs active ev bindings = some b) :
    ¬ (b.isChar = false ∧ (b.key = "Enter" ∨ b.key = " ") ∧
      b.ctrl = false ∧ b.alt = false ∧ b.meta = false ∧ b.shift = false) := by
  subst hact
  have hm := (dispatch_some_matches h).2
  rintro ⟨hchar, hkey, hctrl, halt, hmeta, hshift⟩
  have hkbool : (b.key == "Enter" || b.key == " ") = true := by
    rcases hkey with hk | hk <;> simp [hk]
  simp [bindingMatches, hchar, hkbool, hctrl, halt, hmeta, hshift] at hm

/-- Exact first-eligible-match characterization of `dispatchKey`. -/
theorem dispatch_first_eligible (openDialogs : List Nat) (active : ActiveKind)
    (ev : KeyEvent) (bindings : List Binding) (b : Binding) :
    dispatchKey openDialogs active ev bindings = some b ↔
      (globalSuppressed openDialogs ev = false ∧
        ∃ pre suf,
          bindings = pre ++ b :: suf ∧
          bindingMatches openDialogs.getLast? active ev b = true ∧
          ∀ x ∈ pre, bindingMatches openDialogs.getLast? active ev x = false) := by
  unfold dispatchKey
  cases hsup : globalSuppressed openDialogs ev with
  | true =>
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    exact find?_eq_some_iff (bindingMatches openDialogs.getLast? active ev) bindings b

end KeyBind
end Noon
