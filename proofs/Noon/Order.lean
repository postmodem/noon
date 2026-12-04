import Noon.Select

/-
`ORDER BY` is a total preorder. Numbers compare on a common exponent, values
compare as SQLite orders them, and a list of keys compares tuples
lexicographically, so `orderLe` is total and transitive.
-/
namespace Noon

/-! ## Numbers -/

namespace Dyadic

theorem scaled_shift (d : Dyadic) {k k0 : Int} (h1 : k ≤ k0) (h2 : k0 ≤ d.e) :
    d.scaled k = d.scaled k0 * 2 ^ (k0 - k).toNat := by
  have he : (d.e - k).toNat = (d.e - k0).toNat + (k0 - k).toNat := by omega
  simp only [scaled, he, Int.pow_add, Int.mul_assoc]

/-- `lt` compares on any exponent at or below both. -/
theorem lt_eq_scaled (a b : Dyadic) {k : Int} (ha : k ≤ a.e) (hb : k ≤ b.e) :
    a.lt b = decide (a.scaled k < b.scaled k) := by
  have hk : k ≤ min a.e b.e := by omega
  have hpos : (0 : Int) < 2 ^ (min a.e b.e - k).toNat := Int.pow_pos (by decide)
  have h : (a.scaled k < b.scaled k)
      ↔ (a.scaled (min a.e b.e) < b.scaled (min a.e b.e)) := by
    rw [scaled_shift a hk (Int.min_le_left _ _), scaled_shift b hk (Int.min_le_right _ _)]
    exact Int.mul_lt_mul_right hpos
  simp only [lt]
  exact decide_eq_decide.mpr h.symm

/-- Numeric `≤`. -/
def le (a b : Dyadic) : Bool := !b.lt a

theorem le_total (a b : Dyadic) : (a.le b || b.le a) = true := by
  have h1 := lt_eq_scaled a b (Int.min_le_left a.e b.e) (Int.min_le_right a.e b.e)
  have h2 := lt_eq_scaled b a (Int.min_le_right a.e b.e) (Int.min_le_left a.e b.e)
  simp only [le, h1, h2, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem le_trans {a b c : Dyadic} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  have ha : min a.e (min b.e c.e) ≤ a.e := by omega
  have hb : min a.e (min b.e c.e) ≤ b.e := by omega
  have hc : min a.e (min b.e c.e) ≤ c.e := by omega
  simp only [le, lt_eq_scaled b a hb ha, lt_eq_scaled c b hc hb, lt_eq_scaled c a hc ha,
    Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2 ⊢
  omega

end Dyadic

/-! ## Values -/

/-- SQLite's `≤` on values, with `NULL` first. -/
def Val.le (a b : Val) : Bool := !b.lt a

theorem Val.le_total (a b : Val) : (a.le b || b.le a) = true := by
  simp only [Val.le, Val.lt]
  cases ha : a.key <;> cases hb : b.key <;> simp only [Bool.not_false, Bool.not_true,
    Bool.or_true, Bool.true_or]
  · rename_i x y
    exact Dyadic.le_total x y
  · rename_i x y
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact List.le_total x y

theorem Val.le_trans {a b c : Val} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  simp only [Val.le, Val.lt] at h1 h2 ⊢
  cases ha : a.key <;> cases hb : b.key <;> cases hc : c.key <;>
    simp only [ha, hb, hc, Bool.not_false, Bool.not_true, Bool.false_eq_true] at h1 h2 ⊢
  · rename_i x y z
    exact Dyadic.le_trans (a := x) (b := y) (c := z) h1 h2
  · rename_i x y z
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2 ⊢
    exact List.le_trans (l₁ := x) (l₂ := y) (l₃ := z) h1 h2

/-! ## One key -/

/-- Whether value `a` sorts at or before value `b` under an `ORDER BY` key. -/
def OrderKey.le (k : OrderKey) (a b : Val) : Bool :=
  if a = .null then (if b = .null then true else k.nulls.getD (!k.desc))
  else if b = .null then !k.nulls.getD (!k.desc)
  else if k.desc then b.le a
  else a.le b

theorem OrderKey.cmp_def (k : OrderKey) (a b : Val) :
    k.cmp a b
      = if a = .null then
          (if b = .null then .eq else if k.nulls.getD (!k.desc) then .lt else .gt)
        else if b = .null then (if k.nulls.getD (!k.desc) then .gt else .lt)
        else if k.desc then
          (if a.lt b then Ordering.lt else if b.lt a then .gt else .eq).swap
        else (if a.lt b then Ordering.lt else if b.lt a then .gt else .eq) := by
  by_cases ha : a = .null <;> by_cases hb : b = .null <;> simp [OrderKey.cmp, ha, hb]

theorem OrderKey.cmp_eq (k : OrderKey) (a b : Val) :
    k.cmp a b = if !k.le b a then .lt else if !k.le a b then .gt else .eq := by
  have hasym := Val.le_total a b
  simp only [Val.le] at hasym
  rw [OrderKey.cmp_def]
  simp only [OrderKey.le, Val.le]
  by_cases ha : a = .null <;> by_cases hb : b = .null <;> simp only [ha, hb, ↓reduceIte] <;>
    cases hn : k.nulls.getD (!k.desc) <;> cases hd : k.desc <;> cases hab : a.lt b <;>
    cases hba : b.lt a <;> simp_all [Ordering.swap]

theorem OrderKey.le_total (k : OrderKey) (a b : Val) : (k.le a b || k.le b a) = true := by
  have h1 := Val.le_total a b
  have h2 := Val.le_total b a
  simp only [OrderKey.le]
  by_cases ha : a = .null <;> by_cases hb : b = .null <;> simp only [ha, hb, ↓reduceIte] <;>
    cases hn : k.nulls.getD (!k.desc) <;> cases hd : k.desc <;> simp_all

theorem OrderKey.le_trans (k : OrderKey) {a b c : Val} :
    k.le a b = true → k.le b c = true → k.le a c = true := by
  have t1 := @Val.le_trans a b c
  have t2 := @Val.le_trans c b a
  simp only [OrderKey.le]
  by_cases ha : a = .null <;> by_cases hb : b = .null <;> by_cases hc : c = .null <;>
    simp only [ha, hb, hc, ↓reduceIte] <;>
    cases hn : k.nulls.getD (!k.desc) <;> cases hd : k.desc <;> simp_all

/-! ## A list of keys -/

theorem orderLe_cons (k : OrderKey) (ks : List OrderKey) (x y : List Row) :
    orderLe (k :: ks) x y
      = (!k.le ((y.getD k.src []).col k.col) ((x.getD k.src []).col k.col)
          || (k.le ((x.getD k.src []).col k.col) ((y.getD k.src []).col k.col)
              && orderLe ks x y)) := by
  have t := k.le_total ((x.getD k.src []).col k.col) ((y.getD k.src []).col k.col)
  simp only [orderLe, OrderKey.cmp_eq]
  cases h1 : k.le ((x.getD k.src []).col k.col) ((y.getD k.src []).col k.col) <;>
    cases h2 : k.le ((y.getD k.src []).col k.col) ((x.getD k.src []).col k.col) <;>
    simp_all

/-- `ORDER BY` compares any two tuples. -/
theorem orderLe_total : ∀ (ks : List OrderKey) (a b : List Row),
    (orderLe ks a b || orderLe ks b a) = true
  | [], _, _ => rfl
  | k :: ks, a, b => by
    have ih := orderLe_total ks a b
    have t := k.le_total ((a.getD k.src []).col k.col) ((b.getD k.src []).col k.col)
    simp only [orderLe_cons]
    cases h1 : k.le ((a.getD k.src []).col k.col) ((b.getD k.src []).col k.col) <;>
      cases h2 : k.le ((b.getD k.src []).col k.col) ((a.getD k.src []).col k.col) <;>
      simp_all

/-- `ORDER BY` is transitive. -/
theorem orderLe_trans : ∀ (ks : List OrderKey) {a b c : List Row},
    orderLe ks a b = true → orderLe ks b c = true → orderLe ks a c = true
  | [], _, _, _, _, _ => rfl
  | k :: ks, a, b, c, h1, h2 => by
    simp only [orderLe_cons, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
    generalize (a.getD k.src []).col k.col = av at h1 h2 ⊢
    generalize (b.getD k.src []).col k.col = bv at h1 h2 ⊢
    generalize (c.getD k.src []).col k.col = cv at h1 h2 ⊢
    have tab := k.le_total av bv
    simp only [Bool.or_eq_true] at tab
    cases hca : k.le cv av with
    | false => exact Or.inl rfl
    | true =>
      right
      rcases h1 with h1 | ⟨h1, r1⟩
      · have hab : k.le av bv = true := by
          rcases tab with t | t
          · exact t
          · rw [h1] at t
            cases t
        rcases h2 with h2 | ⟨h2, _⟩
        · have := k.le_trans hca hab
          rw [h2] at this
          cases this
        · have := k.le_trans h2 hca
          rw [h1] at this
          cases this
      · rcases h2 with h2 | ⟨h2, r2⟩
        · have := k.le_trans hca h1
          rw [h2] at this
          cases this
        · exact ⟨k.le_trans h1 h2, orderLe_trans ks r1 r2⟩

end Noon
