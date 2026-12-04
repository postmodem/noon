import Noon.Policy

/-
The policy-join slice returns the same bag of rows as the filter by the
correlated `EXISTS` when the policy table has at most one matching row per
slice row. Schematic in the tables, the columns, and the remaining `WHERE`.
-/
namespace Noon

theorem sum_ite_eq_mul {α} (M : List α) (q : α → Bool) (n : Nat) :
    (M.map (fun p => if q p then n else 0)).sum = n * (M.filter q).length := by
  induction M with
  | nil => simp
  | cons a M ih => by_cases h : q a <;> simp [h, ih, Nat.mul_succ, Nat.add_comm]

theorem count_filter_ite {β} [DecidableEq β] (l : List β) (q : β → Bool) (x : β) :
    (l.filter q).count x = if q x then l.count x else 0 := by
  by_cases h : q x
  · simp [h, List.count_filter]
  · simp [h, List.count_eq_zero, List.mem_filter]

/-- A nested-loop join that keeps the inner row equals a filter by `any`
    (as bags) when each inner row matches at most one outer row. -/
theorem flatMap_filter_perm {α β} [DecidableEq β] (M : List α) (S : List β) (m : α → β → Bool)
    (h : ∀ t ∈ S, (M.filter (fun p => m p t)).length ≤ 1) :
    (M.flatMap (fun p => S.filter (m p))).Perm (S.filter (fun t => M.any (fun p => m p t))) := by
  rw [List.perm_iff_count]
  intro x
  rw [List.count_flatMap]
  have h1 : (List.count x ∘ fun p => S.filter (m p))
      = fun p => if m p x then S.count x else 0 := by
    funext p
    simp only [Function.comp, count_filter_ite]
  rw [h1, sum_ite_eq_mul, count_filter_ite]
  by_cases hx : x ∈ S
  · have hle := h x hx
    by_cases ha : M.any (fun p => m p x)
    · have hpos : 0 < (M.filter (fun p => m p x)).length := by
        obtain ⟨p, hp, hm⟩ := List.any_eq_true.mp ha
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hp, hm⟩)
      have : (M.filter (fun p => m p x)).length = 1 := by omega
      simp [ha, this]
    · have : M.filter (fun p => m p x) = [] := by
        simp only [List.any_eq_true, not_exists, not_and] at ha
        simpa [List.filter_eq_nil_iff] using ha
      simp [ha, this]
  · simp [List.count_eq_zero.mpr hx]

theorem length_filter_le_one {α} (l : List α) (q : α → Bool)
    (h : l.Pairwise (fun a b => ¬(q a = true ∧ q b = true))) : (l.filter q).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : q a
    · have : l.filter q = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hqb
        exact h.1 b hb ⟨ha, hqb⟩
      simp [List.filter, ha, this]
    · simpa [List.filter, ha] using ih h.2

/-- The join form against the `EXISTS` form, for any policy table whose
    `(jc, vc)` pair is unique and whose remaining `WHERE` pins `vc` to one
    value and does not read the slice row. -/
theorem joinSelect_perm (db : DB) (pt tbl : Table) (jc vc sc : Col) (w : SqlB) (viewer : Val)
    (x : Val)
    (hu : Unique2 db pt jc vc)
    (hw : ∀ p t, (w.eval db ⟨[p, t], viewer, []⟩).isTrue = true → p.col vc = x) :
    (joinSelect db pt tbl jc sc w viewer).Perm
      ((db tbl).filter (fun t => (db pt).any (fun p =>
        (Val.eq3 (t.col sc) (p.col jc)).isTrue && (w.eval db ⟨[p, t], viewer, []⟩).isTrue))) := by
  unfold joinSelect
  apply flatMap_filter_perm
  intro t _
  apply length_filter_le_one
  refine List.Pairwise.imp ?_ hu
  intro p q hpq ⟨hp, hq⟩
  simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  exact hpq ⟨by rw [← hp.1.2, ← hq.1.2], by rw [hw p t hp.2, hw q t hq.2]⟩

end Noon
