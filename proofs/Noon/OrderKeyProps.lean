import Noon.OrderKey

/-
Properties of the `OrderKey` model. Order on keys is `String` `<`, which
compares by code point. The headline theorems, all in `Noon.OrderKey`:

- valid results: `first_isKey`, `after_isKey`, `before_isKey`, `between_isKey`,
  with `isKey_iff` (a key is a non-empty string over `0-9A-Za-z`)
- order: `between_inside`, `after_gt`, `before_lt`
- trailing `0`: `D.midOpen_endsNonzero`, `D.midBounded_spec`, `between_frac`,
  `between_last`
- traps: `between_range_iff`, `between_invalid_iff`, `after_ok_iff`,
  `after_invalid_iff`, `after_ne_range`, `before_range_iff`,
  `before_invalid_iff`, `D.between_ne_invalid`
-/
namespace Noon

/- Facts about the lexicographic order on digit lists. -/
namespace OrderKey.D

theorem lt_append_of_ne_nil (l : Digits) {s : Digits} (hs : s ≠ []) : l < l ++ s := by
  induction l with
  | nil =>
    cases s with
    | nil => exact absurd rfl hs
    | cons x s => exact List.nil_lt_cons _ _
  | cons a l ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

theorem lt_of_append_lt {a z J : Digits} (h : a ++ z < J) : a < J := by
  induction a generalizing J with
  | nil =>
    cases J with
    | nil => exact absurd h (List.not_lt_nil _)
    | cons y J' => exact List.nil_lt_cons _ _
  | cons x a ih =>
    cases J with
    | nil => exact absurd h (List.not_lt_nil _)
    | cons y J' =>
      rw [List.cons_append, List.cons_lt_cons_iff] at h
      rw [List.cons_lt_cons_iff]
      rcases h with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, ih h⟩

theorem append_lt_append_left_iff {p s t : Digits} : p ++ s < p ++ t ↔ s < t := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih]

theorem not_append_lt_self (b s : Digits) : ¬ (b ++ s < b) := by
  induction b with
  | nil => simp
  | cons x b ih => simpa using ih

theorem allZeros_eq_replicate {z : Digits} (h : allZeros z = true) :
    z = List.replicate z.length 0 := by
  induction z with
  | nil => rfl
  | cons x z ih =>
    simp only [allZeros, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons, List.replicate_succ, h.1]
    congr 1
    exact ih h.2

theorem allZeros_replicate (n : Nat) : allZeros (List.replicate n 0) = true := by
  simp [allZeros]

theorem allZeros_append {x y : Digits} :
    allZeros (x ++ y) = (allZeros x && allZeros y) := by
  simp [allZeros]

end OrderKey.D

/- Integer-part successor and predecessor move strictly up and down. -/
namespace OrderKey.D

theorem incDigits_lt {ds ds' : Digits} (h : incDigits ds = some ds') (u v : Digits) :
    ds ++ u < ds' ++ v := by
  induction ds generalizing ds' with
  | nil => simp [incDigits] at h
  | cons d ds ih =>
    simp only [incDigits] at h
    split at h
    · rename_i t ht
      cases h
      simpa using ih ht
    · split at h
      · cases h
      · cases h
        exact List.cons_lt_cons_iff.mpr (Or.inl (Nat.lt_succ_self d))

/-- The successor of an integer part is above every key that starts with it. -/
theorem succ_lt {I J : Digits} (h : succ I = some J) (u v : Digits) : I ++ u < J ++ v := by
  cases I with
  | nil => simp [succ] at h
  | cons x t =>
    simp only [succ] at h
    split at h
    · cases h
      split
      · exact List.cons_lt_cons_iff.mpr (Or.inl (Nat.lt_succ_self x))
      · exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
    · split at h
      · rename_i t' ht
        cases h
        simpa using incDigits_lt ht u v
      · split at h
        · split at h
          · cases h
          · cases h
            exact List.cons_lt_cons_iff.mpr (Or.inl (Nat.lt_succ_self x))
        · split at h
          · cases h
            exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
          · cases h
            exact List.cons_lt_cons_iff.mpr (Or.inl (Nat.lt_succ_self x))

theorem decDigits_replicate_zero (k : Nat) : decDigits (List.replicate k 0) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decDigits, ih]

theorem decDigits_lt {ds ds' : Digits} (h : decDigits ds = some ds') :
    ∀ (b : Digits) (k : Nat), ds = b ++ List.replicate k 0 → ds' < b := by
  induction ds generalizing ds' with
  | nil => simp [decDigits] at h
  | cons d ds ih =>
    intro b k hb
    simp only [decDigits] at h
    cases b with
    | nil =>
      rw [List.nil_append] at hb
      cases k with
      | zero => simp at hb
      | succ k =>
        rw [List.replicate_succ, List.cons.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp [decDigits_replicate_zero] at h
    | cons y b =>
      rw [List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      split at h
      · rename_i t ht
        cases h
        simpa using ih ht b k hb
      · split at h
        · cases h
        · cases h
          exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))

/-- The predecessor of an integer part is below every key the part pads. -/
theorem pred_lt {I J : Digits} (h : pred I = some J) (b : Digits) (k : Nat)
    (hb : I = b ++ List.replicate k 0) : J < b := by
  cases I with
  | nil => simp [pred] at h
  | cons x t =>
    simp only [pred] at h
    cases b with
    | nil =>
      rw [List.nil_append] at hb
      cases k with
      | zero => simp at hb
      | succ k =>
        rw [List.replicate_succ, List.cons.injEq] at hb
        obtain ⟨rfl, _⟩ := hb
        simp at h
    | cons y b =>
      rw [List.cons_append, List.cons.injEq] at hb
      obtain ⟨rfl, hb⟩ := hb
      split at h
      · split at h
        · cases h
          exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
        · cases h
      · split at h
        · rename_i t' ht
          cases h
          simpa using decDigits_lt ht b k hb
        · split at h
          · split at h
            · cases h
              exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
            · cases h
              exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
          · split at h
            · cases h
              exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
            · cases h
              exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))

end OrderKey.D

/- Midpoint fractions lie strictly inside their bounds and never end in `0`. -/
namespace OrderKey.D

/-- A non-empty digit string whose last digit is not `0`. -/
def EndsNonzero (m : Digits) : Prop := ∃ p x, m = p ++ [x] ∧ x ≠ 0

theorem EndsNonzero.single {x : Nat} (h : x ≠ 0) : EndsNonzero [x] := ⟨[], x, rfl, h⟩

theorem EndsNonzero.cons (d : Nat) {m : Digits} : EndsNonzero m → EndsNonzero (d :: m)
  | ⟨p, x, hm, hx⟩ => ⟨d :: p, x, by rw [hm]; rfl, hx⟩

theorem EndsNonzero.append (p : Digits) {m : Digits} : EndsNonzero m → EndsNonzero (p ++ m)
  | ⟨q, x, hm, hx⟩ => ⟨p ++ q, x, by rw [hm, List.append_assoc], hx⟩

theorem EndsNonzero.ne_nil {m : Digits} : EndsNonzero m → m ≠ []
  | ⟨p, x, hm, _⟩ => by rw [hm]; simp

theorem EndsNonzero.getLast? {m : Digits} : EndsNonzero m → ∃ x, m.getLast? = some x ∧ x ≠ 0
  | ⟨p, x, hm, hx⟩ => ⟨x, by rw [hm]; simp, hx⟩

theorem midOpen_gt (lo : Digits) : lo < midOpen lo := by
  induction lo with
  | nil => exact List.nil_lt_cons _ _
  | cons d rest ih =>
    simp only [midOpen]
    split
    · exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))
    · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

theorem midOpen_endsNonzero (lo : Digits) : EndsNonzero (midOpen lo) := by
  induction lo with
  | nil => exact .single (by decide)
  | cons d rest ih =>
    simp only [midOpen]
    split
    · exact .single (by omega)
    · exact .cons d ih

theorem midBounded_nil_cons (dh : Nat) (hi : Digits) :
    midBounded [] (dh :: hi) =
      if dh > 0 + 1 then .ok [(0 + dh) / 2]
      else if dh = 0 then
        match midBounded [] hi with
        | .ok m => .ok (0 :: m)
        | .error e => .error e
      else if hi ≠ [] then .ok [dh]
      else .ok (0 :: midOpen []) := rfl

theorem midBounded_cons_cons (dl : Nat) (lo : Digits) (dh : Nat) (hi : Digits) :
    midBounded (dl :: lo) (dh :: hi) =
      if dh > dl + 1 then .ok [(dl + dh) / 2]
      else if dh = dl then
        match midBounded lo hi with
        | .ok m => .ok (dl :: m)
        | .error e => .error e
      else if hi ≠ [] then .ok [dh]
      else .ok (dl :: midOpen lo) := rfl

/-- Between `lo` and `hi`, when `lo < hi` and `hi` is not `lo` followed by
`0`s, `midBounded` does not trap and returns a fraction strictly inside. -/
theorem midBounded_spec {lo hi : Digits} (hlt : lo < hi)
    (hz : ∀ z, hi = lo ++ z → allZeros z = false) :
    ∃ m, midBounded lo hi = .ok m ∧ lo < m ∧ m < hi ∧ EndsNonzero m := by
  induction hi generalizing lo with
  | nil => exact absurd hlt (List.not_lt_nil _)
  | cons dh hi ih =>
    cases lo with
    | nil =>
      rw [midBounded_nil_cons]
      have hnz : allZeros (dh :: hi) = false := hz _ rfl
      by_cases hgt : dh > 0 + 1
      · rw [ite_eq_left hgt]
        exact ⟨_, rfl, List.nil_lt_cons _ _, List.cons_lt_cons_iff.mpr (Or.inl (by omega)),
          .single (by omega)⟩
      · rw [ite_eq_right hgt]
        by_cases h0 : dh = 0
        · rw [ite_eq_left h0]
          subst h0
          have hnz' : allZeros hi = false := by simpa [allZeros] using hnz
          have hne : hi ≠ [] := by
            intro h
            rw [h] at hnz'
            simp [allZeros] at hnz'
          have hlt' : ([] : Digits) < hi := by
            cases hi with
            | nil => exact absurd rfl hne
            | cons y hi => exact List.nil_lt_cons _ _
          obtain ⟨m, hm, _, hmhi, hend⟩ :=
            ih hlt' (fun z hzz => by rw [List.nil_append] at hzz; rw [← hzz]; exact hnz')
          rw [hm]
          exact ⟨_, rfl, List.nil_lt_cons _ _,
            List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, hmhi⟩), .cons 0 hend⟩
        · rw [ite_eq_right h0]
          have h1 : dh = 1 := by omega
          subst h1
          by_cases hne : hi ≠ []
          · rw [ite_eq_left hne]
            refine ⟨_, rfl, List.nil_lt_cons _ _, ?_, .single (by decide)⟩
            simpa using lt_append_of_ne_nil [1] hne
          · rw [ite_eq_right hne]
            have hnil : hi = [] := by simpa using hne
            subst hnil
            exact ⟨_, rfl, List.nil_lt_cons _ _, by decide, .cons 0 (midOpen_endsNonzero [])⟩
    | cons dl lo =>
      rw [midBounded_cons_cons]
      have hlt' := List.cons_lt_cons_iff.mp hlt
      by_cases hgt : dh > dl + 1
      · rw [ite_eq_left hgt]
        exact ⟨_, rfl, List.cons_lt_cons_iff.mpr (Or.inl (by omega)),
          List.cons_lt_cons_iff.mpr (Or.inl (by omega)), .single (by omega)⟩
      · rw [ite_eq_right hgt]
        by_cases heq : dh = dl
        · rw [ite_eq_left heq]
          subst heq
          have hlo : lo < hi := by
            rcases hlt' with h | ⟨_, h⟩
            · exact absurd h (Nat.lt_irrefl _)
            · exact h
          obtain ⟨m, hm, hlom, hmhi, hend⟩ :=
            ih hlo (fun z hzz => hz z (by rw [hzz]; rfl))
          rw [hm]
          exact ⟨_, rfl, List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, hlom⟩),
            List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, hmhi⟩), .cons _ hend⟩
        · rw [ite_eq_right heq]
          have hd : dl < dh := by
            rcases hlt' with h | ⟨h, _⟩
            · exact h
            · omega
          by_cases hne : hi ≠ []
          · rw [ite_eq_left hne]
            refine ⟨_, rfl, List.cons_lt_cons_iff.mpr (Or.inl hd), ?_, .single (by omega)⟩
            simpa using lt_append_of_ne_nil [dh] hne
          · rw [ite_eq_right hne]
            exact ⟨_, rfl, List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, midOpen_gt lo⟩),
              List.cons_lt_cons_iff.mpr (Or.inl hd), .cons _ (midOpen_endsNonzero lo)⟩

end OrderKey.D

/- The shape of `split`: a short key pads into its integer part, and any other
key is its integer part followed by its fraction. -/
namespace OrderKey.D

/-- The first `n` digits of `k`, right-padded with `0`. -/
def padTake : Nat → Digits → Digits
  | 0, _ => []
  | n + 1, [] => 0 :: padTake n []
  | n + 1, x :: k => x :: padTake n k

theorem padTake_nil (n : Nat) : padTake n [] = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padTake, List.replicate_succ, ih]

theorem padTake_of_short {k : Digits} {n : Nat} (h : k.length ≤ n) :
    padTake n k = k ++ List.replicate (n - k.length) 0 := by
  induction k generalizing n with
  | nil => simp [padTake_nil]
  | cons x k ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [padTake, List.length_cons, List.cons_append, Nat.add_sub_add_right]
      rw [ih (by simpa using h)]

theorem padTake_of_long {k : Digits} {n : Nat} (h : n ≤ k.length) : padTake n k = k.take n := by
  induction n generalizing k with
  | zero => simp [padTake]
  | succ n ih =>
    cases k with
    | nil => simp at h
    | cons x k => simp only [padTake, List.take_succ_cons]; rw [ih (by simpa using h)]

theorem split_int (k : Digits) : (split k).int = padTake (1 + headDigits (k.headD 0)) k := by
  simp only [split]
  split
  · rename_i h
    exact (padTake_of_short (Nat.le_of_lt h)).symm
  · rename_i h
    exact (padTake_of_long (Nat.le_of_not_lt h)).symm

/-- Either the key is short and its integer part is the key followed by one
or more `0`, or the key is its integer part followed by its fraction. -/
theorem split_cases (k : Digits) :
    (∃ n, 0 < n ∧ (split k).int = k ++ List.replicate n 0 ∧ (split k).frac = [] ∧
      (split k).padded = true) ∨
    ((split k).int ++ (split k).frac = k ∧ (split k).padded = false) := by
  simp only [split]
  split
  · rename_i h
    exact Or.inl ⟨_, Nat.sub_pos_of_lt h, rfl, rfl, rfl⟩
  · exact Or.inr ⟨List.take_append_drop _ _, rfl⟩

/-- Padding and truncating keeps the order, so a key below `b` whose padded
prefix differs from `b`'s stays below `b` whatever follows the prefix. -/
theorem padTake_append_lt {n : Nat} {a b : Digits} (hlt : a < b)
    (hne : padTake n a ≠ padTake n b) (f : Digits) : padTake n a ++ f < b := by
  induction n generalizing a b with
  | zero => exact absurd rfl hne
  | succ n ih =>
    cases b with
    | nil => exact absurd hlt (List.not_lt_nil _)
    | cons y b =>
      cases a with
      | nil =>
        simp only [padTake, List.cons_append]
        rw [List.cons_lt_cons_iff]
        cases y with
        | zero =>
          refine Or.inr ⟨rfl, ?_⟩
          have hne' : padTake n [] ≠ padTake n b := by
            intro h
            exact hne (by simp [padTake, h])
          cases b with
          | nil => exact absurd rfl hne'
          | cons z b => exact ih (List.nil_lt_cons _ _) hne' 
        | succ y => exact Or.inl (Nat.succ_pos y)
      | cons x a =>
        simp only [padTake, List.cons_append]
        rw [List.cons_lt_cons_iff] at hlt ⊢
        rcases hlt with h | ⟨rfl, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨rfl, ih h ?_⟩
          intro h'
          exact hne (by simp [padTake, h'])

/-- When the integer parts of `a < b` differ, `a`'s integer part followed by
any fraction is still below `b`. -/
theorem int_append_lt {a b : Digits} (ha : a ≠ []) (hlt : a < b)
    (hne : (split a).int ≠ (split b).int) (f : Digits) : (split a).int ++ f < b := by
  rw [split_int, split_int] at hne
  rw [split_int]
  cases a with
  | nil => exact absurd rfl ha
  | cons x a =>
    cases b with
    | nil => exact absurd hlt (List.not_lt_nil _)
    | cons y b =>
      simp only [List.headD_cons, Nat.add_comm 1, padTake, List.cons_append] at hne ⊢
      rw [List.cons_lt_cons_iff] at hlt ⊢
      rcases hlt with h | ⟨rfl, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨rfl, padTake_append_lt h ?_ f⟩
        intro h'
        exact hne (by rw [h'])

end OrderKey.D

/- The digit-level guarantees of `after`, `before`, and `between`. -/
namespace OrderKey.D

theorem lt_succ_int {a J : Digits} (h : succ (split a).int = some J) : a < J := by
  rcases split_cases a with ⟨n, _, hint, _, _⟩ | ⟨hk, _⟩
  · rw [hint] at h
    have h' := succ_lt h [] []
    simp only [List.append_nil] at h'
    exact lt_of_append_lt h'
  · have h' := succ_lt h (split a).frac []
    rwa [hk, List.append_nil] at h'

theorem lt_int_midOpen (a : Digits) : a < (split a).int ++ midOpen (split a).frac := by
  rcases split_cases a with ⟨n, _, hint, hfrac, _⟩ | ⟨hk, _⟩
  · rw [hint, hfrac, List.append_assoc]
    exact lt_append_of_ne_nil a (by simp [midOpen])
  · have h := List.append_left_lt (l₁ := (split a).int) (midOpen_gt (split a).frac)
    rwa [hk] at h

/-- `after a` is above `a`. -/
theorem after_gt (a : Digits) : a < after a := by
  simp only [after]
  split
  · rename_i next h
    exact lt_succ_int h
  · exact lt_append_of_ne_nil a (by simp)

/-- `before b` is below `b` whenever it does not trap. -/
theorem before_lt {b m : Digits} (h : before b = .ok m) : m < b := by
  simp only [before] at h
  split at h
  · rename_i hc
    cases h
    rcases split_cases b with ⟨n, _, _, _, hp⟩ | ⟨hk, _⟩
    · rw [hc.2] at hp
      cases hp
    · have h := lt_append_of_ne_nil (split b).int hc.1
      rwa [hk] at h
  · rename_i hc
    split at h
    · rename_i prev hp
      cases h
      rcases split_cases b with ⟨n, _, hint, _, _⟩ | ⟨hk, hpad⟩
      · exact pred_lt hp b n hint
      · have hfrac : (split b).frac = [] := Classical.byContradiction fun hf => hc ⟨hf, hpad⟩
        rw [hfrac, List.append_nil] at hk
        exact pred_lt hp b 0 (by simp [hk])
    · cases h

/-- With equal integer parts, `a < b`, and `b` not `a` followed by `0`s, the
bounded midpoint does not trap and the result lies strictly inside. -/
theorem eq_int_mid {a b : Digits} (hlt : a < b) (hz : ∀ z, b = a ++ z → allZeros z = false)
    (hint : (split a).int = (split b).int) :
    ∃ m, midBounded (split a).frac (split b).frac = .ok m ∧
      a < (split a).int ++ m ∧ (split a).int ++ m < b ∧ EndsNonzero m := by
  have hca := split_cases a
  have hcb := split_cases b
  generalize split a = sa at *
  generalize split b = sb at *
  rcases hca with ⟨i, hi, hia, hfa, _⟩ | ⟨hka, _⟩
  · rcases hcb with ⟨j, hj, hib, hfb, _⟩ | ⟨hkb, _⟩
    · exfalso
      rw [hia, hib] at hint
      rcases List.append_eq_append_iff.mp hint with ⟨c, hbc, hc⟩ | ⟨c, hac, hc⟩
      · have h := allZeros_replicate i
        rw [hc, allZeros_append] at h
        have hc0 : allZeros c = true := by
          cases hcz : allZeros c
          · rw [hcz] at h; cases h
          · rfl
        rw [hz c hbc] at hc0
        cases hc0
      · rw [hac] at hlt
        exact not_append_lt_self _ _ hlt
    · have hb : b = a ++ (List.replicate i 0 ++ sb.frac) := by
        rw [← List.append_assoc, ← hia, hint, hkb]
      have hnz := hz _ hb
      rw [allZeros_append, allZeros_replicate, Bool.true_and] at hnz
      have hlt' : ([] : Digits) < sb.frac := by
        cases hf : sb.frac with
        | nil => rw [hf] at hnz; cases hnz
        | cons y t => exact List.nil_lt_cons _ _
      obtain ⟨m, hm, _, hmhi, hend⟩ :=
        midBounded_spec hlt' (fun z hzz => by rw [List.nil_append] at hzz; rw [← hzz]; exact hnz)
      rw [hfa]
      refine ⟨m, hm, ?_, ?_, hend⟩
      · rw [hia, List.append_assoc]
        exact lt_append_of_ne_nil a (by simp [hend.ne_nil])
      · have h := List.append_left_lt (l₁ := sb.int) hmhi
        rwa [hkb, ← hint] at h
  · rcases hcb with ⟨j, hj, hib, hfb, _⟩ | ⟨hkb, _⟩
    · exfalso
      have ha : a = b ++ (List.replicate j 0 ++ sa.frac) := by
        rw [← List.append_assoc, ← hib, ← hint, hka]
      rw [ha] at hlt
      exact not_append_lt_self _ _ hlt
    · have hf : sa.frac < sb.frac := by
        rw [← hka, ← hkb, hint] at hlt
        exact append_lt_append_left_iff.mp hlt
      obtain ⟨m, hm, hlom, hmhi, hend⟩ := midBounded_spec hf (fun z hzz => hz z (by
        rw [← hka, ← hkb, hzz, hint, List.append_assoc]))
      refine ⟨m, hm, ?_, ?_, hend⟩
      · have h := List.append_left_lt (l₁ := sa.int) hlom
        rwa [hka] at h
      · have h := List.append_left_lt (l₁ := sb.int) hmhi
        rwa [hkb, ← hint] at h

/-- The trap condition of `between`, as a proposition. -/
def NoRoom (a b : Digits) : Prop := ¬ a < b ∨ ∃ n, b = a ++ List.replicate n 0

/-- `between a b` traps `InvalidOrderKeyRange` exactly when `a >= b` or `b` is
`a` followed by `0`s; otherwise it returns a key strictly between `a` and `b`
that is either the bare successor of `a`'s integer part or `a`'s integer part
followed by a fraction that ends in a non-zero digit. No other trap is
reachable. -/
theorem between_spec {a b : Digits} (ha : a ≠ []) :
    (¬ NoRoom a b ∧ ∃ m, between a b = .ok m ∧ a < m ∧ m < b ∧
      (succ (split a).int = some m ∨ ∃ f, m = (split a).int ++ f ∧ EndsNonzero f)) ∨
    (NoRoom a b ∧ between a b = .error .invalidOrderKeyRange) := by
  by_cases hlt : a < b
  · by_cases hp : a.isPrefixOf b = true ∧ allZeros (b.drop a.length) = true
    · right
      refine ⟨Or.inr ⟨(b.drop a.length).length, ?_⟩, by simp [between, hlt, hp]⟩
      have hpre := List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp hp.1)
      rw [← allZeros_eq_replicate hp.2]
      exact hpre.symm
    · have hz : ∀ z, b = a ++ z → allZeros z = false := by
        intro z hb
        cases hzz : allZeros z
        · rfl
        · exfalso
          apply hp
          subst hb
          exact ⟨List.isPrefixOf_iff_prefix.mpr (List.prefix_append a z), by simpa using hzz⟩
      left
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨n, hn⟩)
        · exact h hlt
        · have := hz _ hn
          rw [allZeros_replicate] at this
          cases this
      · simp only [between, hlt, not_true_eq_false, ite_false, hp]
        by_cases hint : (split a).int = (split b).int
        · obtain ⟨m, hm, ham, hmb, hend⟩ := eq_int_mid hlt hz hint
          simp only [hint, ne_eq, not_true_eq_false, ite_false]
          rw [hint] at ham hmb
          rw [hm]
          exact ⟨_, rfl, ham, hmb, Or.inr ⟨_, rfl, hend⟩⟩
        · simp only [ne_eq, hint, not_false_eq_true, ite_true]
          have hopen : a < (split a).int ++ midOpen (split a).frac ∧
              (split a).int ++ midOpen (split a).frac < b ∧
              ∃ f, (split a).int ++ midOpen (split a).frac = (split a).int ++ f ∧
                EndsNonzero f :=
            ⟨lt_int_midOpen a, int_append_lt ha hlt hint _, _, rfl, midOpen_endsNonzero _⟩
          split
          · rename_i next hs
            split
            · rename_i hnb
              exact ⟨_, rfl, lt_succ_int hs, hnb, Or.inl hs⟩
            · exact ⟨_, rfl, hopen.1, hopen.2.1, Or.inr hopen.2.2⟩
          · exact ⟨_, rfl, hopen.1, hopen.2.1, Or.inr hopen.2.2⟩
  · right
    exact ⟨Or.inl hlt, by simp [between, hlt]⟩

/-- `between a b` lies strictly between `a` and `b` whenever it does not trap. -/
theorem between_inside {a b m : Digits} (ha : a ≠ []) (h : between a b = .ok m) :
    a < m ∧ m < b := by
  rcases between_spec (b := b) ha with ⟨_, m', hm', h1, h2, _⟩ | ⟨_, herr⟩
  · rw [hm'] at h
    cases h
    exact ⟨h1, h2⟩
  · rw [herr] at h
    cases h

/-- `between a b` traps exactly when `a >= b` or `b` is `a` followed by `0`s. -/
theorem between_trap_iff {a b : Digits} (ha : a ≠ []) :
    (∃ e, between a b = .error e) ↔ NoRoom a b := by
  rcases between_spec (b := b) ha with ⟨hroom, m, hm, _⟩ | ⟨hno, herr⟩
  · rw [hm]
    exact ⟨fun h => (by obtain ⟨e, he⟩ := h; cases he), fun h => absurd h hroom⟩
  · exact ⟨fun _ => hno, fun _ => ⟨_, herr⟩⟩

/-- The only trap `between` raises on non-empty digit strings is the range trap. -/
theorem between_trap_range {a b : Digits} {e : Trap} (ha : a ≠ [])
    (h : between a b = .error e) : e = .invalidOrderKeyRange := by
  rcases between_spec (b := b) ha with ⟨_, m, hm, _⟩ | ⟨_, herr⟩
  · rw [hm] at h
    cases h
  · rw [herr] at h
    cases h
    rfl

/-- The `InvalidOrderKey` trap of the bounded midpoint is unreachable from
`between`. -/
theorem between_ne_invalid {a b : Digits} (ha : a ≠ []) :
    between a b ≠ .error .invalidOrderKey := by
  intro h
  cases between_trap_range ha h

/-- When `between a b` returns a key other than the bare successor of `a`'s
integer part, the key is `a`'s integer part followed by a non-empty fraction
whose last digit is not `0`. -/
theorem between_frac {a b m : Digits} (ha : a ≠ []) (h : between a b = .ok m) :
    succ (split a).int = some m ∨ ∃ f, m = (split a).int ++ f ∧ EndsNonzero f := by
  rcases between_spec (b := b) ha with ⟨_, m', hm', _, _, hlast⟩ | ⟨_, herr⟩
  · rw [hm'] at h
    cases h
    exact hlast
  · rw [herr] at h
    cases h

end OrderKey.D

/- Every function returns base-62 digits when given base-62 digits. -/
namespace OrderKey.D

/-- Every digit is below 62. -/
def ValidD (ds : Digits) : Prop := ∀ d ∈ ds, d < 62

@[simp] theorem validD_nil : ValidD [] := by simp [ValidD]

@[simp] theorem validD_cons {d : Nat} {ds : Digits} : ValidD (d :: ds) ↔ d < 62 ∧ ValidD ds := by
  simp [ValidD]

@[simp] theorem validD_append {x y : Digits} : ValidD (x ++ y) ↔ ValidD x ∧ ValidD y := by
  simp only [ValidD, List.mem_append]
  exact ⟨fun h => ⟨fun d hd => h d (Or.inl hd), fun d hd => h d (Or.inr hd)⟩,
    fun h d hd => hd.elim (h.1 d) (h.2 d)⟩

theorem validD_replicate {x : Nat} (n : Nat) (hx : x < 62) : ValidD (List.replicate n x) := by
  intro d hd
  rw [(List.mem_replicate.mp hd).2]
  exact hx

theorem ValidD.take {k : Digits} (h : ValidD k) (n : Nat) : ValidD (k.take n) :=
  fun d hd => h d (List.mem_of_mem_take hd)

theorem ValidD.drop {k : Digits} (h : ValidD k) (n : Nat) : ValidD (k.drop n) :=
  fun d hd => h d (List.mem_of_mem_drop hd)

theorem incDigits_valid {ds ds' : Digits} (hv : ValidD ds) (h : incDigits ds = some ds') :
    ValidD ds' := by
  induction ds generalizing ds' with
  | nil => simp [incDigits] at h
  | cons d ds ih =>
    simp only [incDigits] at h
    rw [validD_cons] at hv
    split at h
    · rename_i t ht
      cases h
      exact validD_cons.mpr ⟨hv.1, ih hv.2 ht⟩
    · split at h
      · cases h
      · cases h
        exact validD_cons.mpr ⟨by omega, validD_replicate _ (by decide)⟩

theorem decDigits_valid {ds ds' : Digits} (hv : ValidD ds) (h : decDigits ds = some ds') :
    ValidD ds' := by
  induction ds generalizing ds' with
  | nil => simp [decDigits] at h
  | cons d ds ih =>
    simp only [decDigits] at h
    rw [validD_cons] at hv
    split at h
    · rename_i t ht
      cases h
      exact validD_cons.mpr ⟨hv.1, ih hv.2 ht⟩
    · split at h
      · cases h
      · cases h
        exact validD_cons.mpr ⟨by omega, validD_replicate _ (by decide)⟩

theorem succ_valid {I J : Digits} (hv : ValidD I) (h : succ I = some J) : ValidD J := by
  cases I with
  | nil => simp [succ] at h
  | cons x t =>
    simp only [succ] at h
    rw [validD_cons] at hv
    split at h
    · cases h
      split
      · simp; omega
      · exact validD_cons.mpr ⟨by decide, validD_replicate _ (by decide)⟩
    · split at h
      · rename_i t' ht
        cases h
        exact validD_cons.mpr ⟨hv.1, incDigits_valid hv.2 ht⟩
      · split at h
        · split at h
          · cases h
          · cases h
            exact validD_cons.mpr ⟨by omega, validD_replicate _ (by decide)⟩
        · split at h
          · cases h
            simp
          · cases h
            exact validD_cons.mpr ⟨by omega, validD_replicate _ (by decide)⟩

theorem pred_valid {I J : Digits} (hv : ValidD I) (h : pred I = some J) : ValidD J := by
  cases I with
  | nil => simp [pred] at h
  | cons x t =>
    simp only [pred] at h
    rw [validD_cons] at hv
    split at h
    · split at h
      · cases h
        simp; omega
      · cases h
    · split at h
      · rename_i t' ht
        cases h
        exact validD_cons.mpr ⟨hv.1, decDigits_valid hv.2 ht⟩
      · split at h
        · split at h
          · cases h
            simp
          · cases h
            exact validD_cons.mpr ⟨by omega, validD_replicate _ (by decide)⟩
        · split at h
          · cases h
            simp
          · cases h
            exact validD_cons.mpr ⟨by omega, validD_replicate _ (by decide)⟩

theorem midOpen_valid {lo : Digits} (hv : ValidD lo) : ValidD (midOpen lo) := by
  induction lo with
  | nil => simp [midOpen]
  | cons d rest ih =>
    rw [validD_cons] at hv
    simp only [midOpen]
    split
    · simp; omega
    · exact validD_cons.mpr ⟨hv.1, ih hv.2⟩

theorem midBounded_valid {lo hi m : Digits} (hlo : ValidD lo) (hhi : ValidD hi)
    (h : midBounded lo hi = .ok m) : ValidD m := by
  induction hi generalizing lo m with
  | nil => simp [midBounded] at h
  | cons dh hi ih =>
    rw [validD_cons] at hhi
    have hdl : lo.headD 0 < 62 := by
      cases lo with
      | nil => simp
      | cons x lo => exact (validD_cons.mp hlo).1
    have htl : ValidD lo.tail := by
      cases lo with
      | nil => simp
      | cons x lo => exact (validD_cons.mp hlo).2
    simp only [midBounded] at h
    split at h
    · cases h
      exact validD_cons.mpr ⟨by omega, validD_nil⟩
    · split at h
      · split at h
        · rename_i m' hm'
          cases h
          exact validD_cons.mpr ⟨hdl, ih htl hhi.2 hm'⟩
        · cases h
      · split at h
        · cases h
          simp [hhi.1]
        · cases h
          exact validD_cons.mpr ⟨hdl, midOpen_valid htl⟩

theorem split_valid {k : Digits} (hv : ValidD k) :
    ValidD (split k).int ∧ ValidD (split k).frac := by
  simp only [split]
  split
  · exact ⟨validD_append.mpr ⟨hv, validD_replicate _ (by decide)⟩, validD_nil⟩
  · exact ⟨hv.take _, hv.drop _⟩

theorem after_valid {a : Digits} (hv : ValidD a) : ValidD (after a) := by
  simp only [after]
  split
  · rename_i next h
    exact succ_valid (split_valid hv).1 h
  · exact validD_append.mpr ⟨hv, by simp⟩

theorem before_valid {b m : Digits} (hv : ValidD b) (h : before b = .ok m) : ValidD m := by
  simp only [before] at h
  split at h
  · cases h
    exact (split_valid hv).1
  · split at h
    · rename_i prev hp
      cases h
      exact pred_valid (split_valid hv).1 hp
    · cases h

theorem between_valid {a b m : Digits} (ha : ValidD a) (hb : ValidD b)
    (h : between a b = .ok m) : ValidD m := by
  have hsa := split_valid ha
  have hsb := split_valid hb
  have hopen : ValidD ((split a).int ++ midOpen (split a).frac) :=
    validD_append.mpr ⟨hsa.1, midOpen_valid hsa.2⟩
  simp only [between] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · rename_i next hs
          split at h
          · cases h
            exact succ_valid hsa.1 hs
          · cases h
            exact hopen
        · cases h
          exact hopen
      · split at h
        · rename_i m' hm'
          cases h
          exact validD_append.mpr ⟨hsa.1, midBounded_valid hsa.2 hsb.2 hm'⟩
        · cases h

theorem after_ne_nil (a : Digits) : after a ≠ [] := by
  intro h
  have := after_gt a
  rw [h] at this
  exact List.not_lt_nil _ this

end OrderKey.D

/- The guarantees of `OrderKey` on strings compared by code point. -/
namespace OrderKey
open D

theorem b62Char_toNat : ∀ i, i < 62 →
    (b62Char i).toNat = if i ≤ 9 then i + 48 else if i ≤ 35 then i + 55 else i + 61 := by
  decide

theorem b62Char_lt {i j : Nat} (hi : i < 62) (hj : j < 62) : b62Char i < b62Char j ↔ i < j := by
  have h1 := b62Char_toNat i hi
  have h2 := b62Char_toNat j hj
  change (b62Char i).toNat < (b62Char j).toNat ↔ i < j
  rw [h1, h2]
  by_cases a1 : i ≤ 9 <;> by_cases a2 : i ≤ 35 <;> by_cases a3 : j ≤ 9 <;>
    by_cases a4 : j ≤ 35 <;> simp only [a1, a2, a3, a4, ite_true, ite_false] <;> omega

theorem b62Char_inj {i j : Nat} (hi : i < 62) (hj : j < 62) (h : b62Char i = b62Char j) :
    i = j := by
  have h1 := b62Char_toNat i hi
  have h2 := b62Char_toNat j hj
  rw [h, h2] at h1
  by_cases a1 : i ≤ 9 <;> by_cases a2 : i ≤ 35 <;> by_cases a3 : j ≤ 9 <;>
    by_cases a4 : j ≤ 35 <;> simp only [a1, a2, a3, a4, ite_true, ite_false] at h1 <;> omega

theorem b62Index_some {c : Char} {i : Nat} (h : b62Index c = some i) :
    i < 62 ∧ b62Char i = c := by
  simp only [b62Index] at h
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [b62Char]
    rw [ite_eq_left (by omega), show c.toNat - 48 + 48 = c.toNat by omega, Char.ofNat_toNat]
  · split at h
    · cases h
      refine ⟨by omega, ?_⟩
      simp only [b62Char]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show c.toNat - 55 + 55 = c.toNat by omega,
        Char.ofNat_toNat]
    · split at h
      · cases h
        refine ⟨by omega, ?_⟩
        simp only [b62Char]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show c.toNat - 61 + 61 = c.toNat by omega,
          Char.ofNat_toNat]
      · cases h

theorem b62Index_b62Char : ∀ i, i < 62 → b62Index (b62Char i) = some i := by
  decide

theorem digitsOf_some {cs : List Char} {ds : Digits} (h : digitsOf cs = some ds) :
    ValidD ds ∧ ds.map b62Char = cs := by
  induction cs generalizing ds with
  | nil =>
    simp only [digitsOf, Option.some.injEq] at h
    subst h
    simp
  | cons c cs ih =>
    simp only [digitsOf] at h
    split at h
    · rename_i d ds' hd hds
      cases h
      obtain ⟨hlt, hc⟩ := b62Index_some hd
      obtain ⟨hv, hm⟩ := ih hds
      exact ⟨validD_cons.mpr ⟨hlt, hv⟩, by simp [hc, hm]⟩
    · cases h

theorem digitsOf_map {ds : Digits} (hv : ValidD ds) : digitsOf (ds.map b62Char) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [validD_cons] at hv
    simp [digitsOf, b62Index_b62Char d hv.1, ih hv.2]

theorem map_b62Char_lt {l1 l2 : Digits} (h1 : ValidD l1) (h2 : ValidD l2) :
    l1.map b62Char < l2.map b62Char ↔ l1 < l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp
  | cons x l1 ih =>
    cases l2 with
    | nil => simp
    | cons y l2 =>
      rw [validD_cons] at h1 h2
      simp only [List.map_cons, List.cons_lt_cons_iff, b62Char_lt h1.1 h2.1, ih h1.2 h2.2]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b62Char_inj h1.1 h2.1 h, h'⟩
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by rw [h], h'⟩

theorem map_b62Char_inj {l1 l2 : Digits} (h1 : ValidD l1) (h2 : ValidD l2)
    (h : l1.map b62Char = l2.map b62Char) : l1 = l2 := by
  have e1 := digitsOf_map h1
  rw [h, digitsOf_map h2] at e1
  exact (Option.some.inj e1).symm

theorem decode_ok {k : String} {ds : Digits} (h : decode k = .ok ds) :
    ds ≠ [] ∧ ValidD ds ∧ k.toList = ds.map b62Char := by
  simp only [decode] at h
  split at h
  · rename_i d ds' hd
    cases h
    obtain ⟨hv, hm⟩ := digitsOf_some hd
    exact ⟨by simp, hv, hm.symm⟩
  · cases h

theorem decode_error {k : String} {e : Trap} (h : decode k = .error e) :
    e = .invalidOrderKey := by
  simp only [decode] at h
  split at h
  · cases h
  · cases h
    rfl

theorem toList_encode (ds : Digits) : (encode ds).toList = ds.map b62Char :=
  String.toList_ofList

theorem lt_encode {a : String} {da m : Digits} (ha : decode a = .ok da) (hm : ValidD m) :
    a < encode m ↔ da < m := by
  obtain ⟨_, hv, hl⟩ := decode_ok ha
  rw [String.lt_iff, hl, toList_encode, map_b62Char_lt hv hm]

theorem encode_lt {b : String} {db m : Digits} (hb : decode b = .ok db) (hm : ValidD m) :
    encode m < b ↔ m < db := by
  obtain ⟨_, hv, hl⟩ := decode_ok hb
  rw [String.lt_iff, hl, toList_encode, map_b62Char_lt hm hv]

theorem lt_iff_digits {a b : String} {da db : Digits} (ha : decode a = .ok da)
    (hb : decode b = .ok db) : a < b ↔ da < db := by
  obtain ⟨_, hva, hla⟩ := decode_ok ha
  obtain ⟨_, hvb, hlb⟩ := decode_ok hb
  rw [String.lt_iff, hla, hlb, map_b62Char_lt hva hvb]

/-- A non-empty string of `0-9A-Za-z`. -/
def IsKey (k : String) : Prop := ∃ ds, decode k = .ok ds

/-- `after a` is above `a`. -/
theorem after_gt {a m : String} (h : after a = .ok m) : a < m := by
  simp only [after] at h
  split at h
  · rename_i da hda
    cases h
    exact (lt_encode hda (after_valid (decode_ok hda).2.1)).mpr (D.after_gt da)
  · cases h

/-- `after` traps only on an invalid key. -/
theorem after_ok_iff {a : String} : (∃ m, after a = .ok m) ↔ IsKey a := by
  unfold IsKey
  cases hda : decode a with
  | error e => simp [after, hda]
  | ok da => simp [after, hda]

/-- `before b` is below `b` whenever it does not trap. -/
theorem before_lt {b m : String} (h : before b = .ok m) : m < b := by
  simp only [before] at h
  split at h
  · rename_i db hdb
    split at h
    · rename_i dm hdm
      cases h
      exact (encode_lt hdb (before_valid (decode_ok hdb).2.1 hdm)).mpr (D.before_lt hdm)
    · cases h
  · cases h

/-- `between a b` lies strictly between `a` and `b` whenever it does not trap. -/
theorem between_inside {a b m : String} (h : between a b = .ok m) : a < m ∧ m < b := by
  simp only [between] at h
  split at h
  · cases h
  · rename_i da hda
    split at h
    · cases h
    · rename_i db hdb
      split at h
      · rename_i dm hdm
        cases h
        have hv := between_valid (decode_ok hda).2.1 (decode_ok hdb).2.1 hdm
        have hin := D.between_inside (decode_ok hda).1 hdm
        exact ⟨(lt_encode hda hv).mpr hin.1, (encode_lt hdb hv).mpr hin.2⟩
      · cases h

/-- `b` is `a` followed by `n` characters `0`. -/
def PadZeros (a b : String) (n : Nat) : Prop := b = a ++ String.ofList (List.replicate n '0')

theorem padZeros_iff {a b : String} {da db : Digits} (ha : decode a = .ok da)
    (hb : decode b = .ok db) (n : Nat) : PadZeros a b n ↔ db = da ++ List.replicate n 0 := by
  obtain ⟨_, hva, hla⟩ := decode_ok ha
  obtain ⟨_, hvb, hlb⟩ := decode_ok hb
  have hz : (List.replicate n 0).map b62Char = List.replicate n '0' := by
    rw [List.map_replicate]
    rfl
  have hv : ValidD (da ++ List.replicate n 0) :=
    validD_append.mpr ⟨hva, validD_replicate n (by decide)⟩
  constructor
  · intro h
    apply map_b62Char_inj hvb hv
    rw [List.map_append, hz, ← hla, ← hlb, h, String.toList_append, String.toList_ofList]
  · intro h
    apply String.ext
    rw [String.toList_append, String.toList_ofList, hla, hlb, h, List.map_append, hz]

/-- `between a b` traps `InvalidOrderKeyRange` exactly when both keys are
valid and `a >= b` or `b` is `a` followed by `0`s. -/
theorem between_range_iff {a b : String} :
    between a b = .error .invalidOrderKeyRange ↔
      IsKey a ∧ IsKey b ∧ (¬ a < b ∨ ∃ n, PadZeros a b n) := by
  unfold IsKey
  cases hda : decode a with
  | error e =>
    have := decode_error hda
    subst this
    simp [between, hda]
  | ok da =>
    cases hdb : decode b with
    | error e =>
      have := decode_error hdb
      subst this
      simp [between, hda, hdb]
    | ok db =>
      have hroom : D.NoRoom da db ↔ (¬ a < b ∨ ∃ n, PadZeros a b n) := by
        simp only [D.NoRoom, lt_iff_digits hda hdb, padZeros_iff hda hdb]
      rcases D.between_spec (b := db) (decode_ok hda).1 with ⟨hno, m, hm, _⟩ | ⟨hno, herr⟩
      · simp only [between, hda, hdb, hm]
        exact ⟨fun h => (by cases h), fun h => absurd (hroom.mpr h.2.2) hno⟩
      · simp only [between, hda, hdb, herr]
        exact ⟨fun _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, hroom.mp hno⟩, fun _ => trivial⟩

/-- `between a b` traps `InvalidOrderKey` exactly when a key is invalid. -/
theorem between_invalid_iff {a b : String} :
    between a b = .error .invalidOrderKey ↔ ¬ (IsKey a ∧ IsKey b) := by
  unfold IsKey
  cases hda : decode a with
  | error e =>
    have := decode_error hda
    subst this
    simp [between, hda]
  | ok da =>
    cases hdb : decode b with
    | error e =>
      have := decode_error hdb
      subst this
      simp [between, hda, hdb]
    | ok db =>
      rcases D.between_spec (b := db) (decode_ok hda).1 with ⟨_, m, hm, _⟩ | ⟨_, herr⟩
      · simp [between, hda, hdb, hm]
      · simp [between, hda, hdb, herr]

end OrderKey

/- Further facts: results are keys, which results end in `0`, when `before`
traps, and what lies between `a` and `a` followed by `0`s. -/
namespace OrderKey
open D

namespace D

theorem pred_none {x : Nat} {t : Digits} (h : pred (x :: t) = none) : x = 0 := by
  simp only [pred] at h
  split at h
  · split at h
    · cases h
    · omega
  · split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · split at h <;> cases h

theorem pred_ne_nil {I J : Digits} (h : pred I = some J) : J ≠ [] := by
  cases I with
  | nil => simp [pred] at h
  | cons x t =>
    simp only [pred] at h
    split at h
    · split at h
      · cases h; simp
      · cases h
    · split at h
      · cases h; simp
      · split at h
        · split at h <;> (cases h; simp)
        · split at h <;> (cases h; simp)

theorem split_int_ne_nil (k : Digits) : (split k).int ≠ [] := by
  rw [split_int, Nat.add_comm]
  cases k <;> simp [padTake]

theorem before_ne_nil {b m : Digits} (h : before b = .ok m) : m ≠ [] := by
  simp only [before] at h
  split at h
  · cases h
    exact split_int_ne_nil b
  · split at h
    · rename_i prev hp
      cases h
      exact pred_ne_nil hp
    · cases h

/-- `before b` traps exactly when `b` is the single digit `0`. -/
theorem before_trap_iff {b : Digits} (hb : b ≠ []) : (∃ e, before b = .error e) ↔ b = [0] := by
  constructor
  · rintro ⟨e, h⟩
    cases b with
    | nil => exact absurd rfl hb
    | cons x t =>
      simp only [before] at h
      split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · rename_i hp
          rw [split_int] at hp
          simp only [List.headD_cons, Nat.add_comm 1, padTake] at hp
          have hx := pred_none hp
          subst hx
          have hs : (split (0 :: t)).frac = t ∧ (split (0 :: t)).padded = false := by
            simp [split, headDigits]
          rw [hs.1, hs.2] at hc
          simp only [ne_eq, and_true, Decidable.not_not] at hc
          rw [hc]
  · rintro rfl
    exact ⟨_, rfl⟩

theorem lt_replicate_zero {m : Digits} {n : Nat} (h : m < List.replicate n 0) :
    ∃ j, j < n ∧ m = List.replicate j 0 := by
  induction n generalizing m with
  | zero => exact absurd h (List.not_lt_nil _)
  | succ n ih =>
    cases m with
    | nil => exact ⟨0, Nat.succ_pos n, rfl⟩
    | cons x m =>
      rw [List.replicate_succ, List.cons_lt_cons_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · omega
      · obtain ⟨j, hj, rfl⟩ := ih h
        exact ⟨j + 1, by omega, rfl⟩

/-- Every digit string strictly between `a` and `a` followed by `n` zeros is
`a` followed by fewer zeros, so it ends in `0`. -/
theorem between_pad_zeros {a m : Digits} {n : Nat} (h1 : a < m)
    (h2 : m < a ++ List.replicate n 0) : ∃ j, 0 < j ∧ j < n ∧ m = a ++ List.replicate j 0 := by
  induction a generalizing m with
  | nil =>
    obtain ⟨j, hj, rfl⟩ := lt_replicate_zero h2
    cases j with
    | zero => exact absurd h1 (List.not_lt_nil _)
    | succ j => exact ⟨j + 1, Nat.succ_pos j, hj, rfl⟩
  | cons x a ih =>
    cases m with
    | nil => exact absurd h1 (List.not_lt_nil _)
    | cons y m =>
      rw [List.cons_lt_cons_iff] at h1
      rw [List.cons_append, List.cons_lt_cons_iff] at h2
      rcases h1 with h1 | ⟨rfl, h1⟩
      · rcases h2 with h2 | ⟨rfl, _⟩
        · omega
        · omega
      · rcases h2 with h2 | ⟨_, h2⟩
        · omega
        · obtain ⟨j, hj0, hjn, rfl⟩ := ih h1 h2
          exact ⟨j, hj0, hjn, rfl⟩

/- Results that end in `0`: an integer part can. -/
example : after [36, 61] = [37, 0, 0] := rfl
example : before [37, 0, 1] = .ok [37, 0, 0] := rfl
example : between [36, 61] [37, 0, 1] = .ok [37, 0, 0] := rfl

/- `a0` lies strictly between `a` and `a00`, and `between` still traps. -/
example : ([36] : Digits) < [36, 0] ∧ ([36, 0] : Digits) < [36, 0, 0] := by decide
example : between [36] [36, 0, 0] = .error .invalidOrderKeyRange := rfl

end D

/-- A base-62 character, by code point. -/
def IsB62 (c : Char) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)

theorem b62Index_isSome_iff (c : Char) : (∃ i, b62Index c = some i) ↔ IsB62 c := by
  simp only [b62Index, IsB62]
  split
  · rename_i h
    exact ⟨fun _ => Or.inl h, fun _ => ⟨_, rfl⟩⟩
  · rename_i h1
    split
    · rename_i h
      exact ⟨fun _ => Or.inr (Or.inl h), fun _ => ⟨_, rfl⟩⟩
    · rename_i h2
      split
      · rename_i h
        exact ⟨fun _ => Or.inr (Or.inr h), fun _ => ⟨_, rfl⟩⟩
      · rename_i h3
        exact ⟨fun h => (by obtain ⟨i, hi⟩ := h; cases hi),
          fun h => (by rcases h with h | h | h <;> contradiction)⟩

theorem digitsOf_isSome_iff (cs : List Char) :
    (∃ ds, digitsOf cs = some ds) ↔ ∀ c ∈ cs, IsB62 c := by
  induction cs with
  | nil => simp [digitsOf]
  | cons c cs ih =>
    rw [List.forall_mem_cons, ← ih, ← b62Index_isSome_iff]
    constructor
    · rintro ⟨ds, h⟩
      simp only [digitsOf] at h
      split at h
      · rename_i d ds' hd hds
        exact ⟨⟨d, hd⟩, ⟨ds', hds⟩⟩
      · cases h
    · rintro ⟨⟨d, hd⟩, ⟨ds, hds⟩⟩
      exact ⟨d :: ds, by simp [digitsOf, hd, hds]⟩

/-- A key is a non-empty string of `0-9A-Za-z`. -/
theorem isKey_iff (k : String) : IsKey k ↔ k.toList ≠ [] ∧ ∀ c ∈ k.toList, IsB62 c := by
  rw [← digitsOf_isSome_iff]
  unfold IsKey decode
  constructor
  · rintro ⟨ds, h⟩
    split at h
    · rename_i d ds' hd
      refine ⟨?_, _, hd⟩
      intro hnil
      rw [hnil] at hd
      simp [digitsOf] at hd
    · cases h
  · rintro ⟨hne, ds, hds⟩
    cases ds with
    | nil =>
      have := (digitsOf_some hds).2
      exact absurd this.symm hne
    | cons d ds =>
      rw [hds]
      exact ⟨_, rfl⟩

theorem isKey_encode {m : Digits} (hne : m ≠ []) (hv : ValidD m) : IsKey (encode m) := by
  unfold IsKey decode
  rw [toList_encode, digitsOf_map hv]
  cases m with
  | nil => exact absurd rfl hne
  | cons d ds => exact ⟨_, rfl⟩

/-- `after` returns a key. -/
theorem after_isKey {a m : String} (h : after a = .ok m) : IsKey m := by
  simp only [after] at h
  split at h
  · rename_i da hda
    cases h
    exact isKey_encode (after_ne_nil da) (after_valid (decode_ok hda).2.1)
  · cases h

/-- `before` returns a key. -/
theorem before_isKey {b m : String} (h : before b = .ok m) : IsKey m := by
  simp only [before] at h
  split at h
  · rename_i db hdb
    split at h
    · rename_i dm hdm
      cases h
      exact isKey_encode (before_ne_nil hdm) (before_valid (decode_ok hdb).2.1 hdm)
    · cases h
  · cases h

/-- `between` returns a key. -/
theorem between_isKey {a b m : String} (h : between a b = .ok m) : IsKey m := by
  simp only [between] at h
  split at h
  · cases h
  · rename_i da hda
    split at h
    · cases h
    · rename_i db hdb
      split at h
      · rename_i dm hdm
        cases h
        have hin := D.between_inside (decode_ok hda).1 hdm
        refine isKey_encode ?_ (between_valid (decode_ok hda).2.1 (decode_ok hdb).2.1 hdm)
        intro hnil
        rw [hnil] at hin
        exact List.not_lt_nil _ hin.1
      · cases h

/-- `between` returns the bare successor of `a`'s integer part or a key that
does not end in `0`. -/
theorem between_last {a b m : String} (h : between a b = .ok m) :
    (∃ da I, decode a = .ok da ∧ succ (split da).int = some I ∧ m = encode I) ∨
      m.toList.getLast? ≠ some '0' := by
  simp only [between] at h
  split at h
  · cases h
  · rename_i da hda
    split at h
    · cases h
    · rename_i db hdb
      split at h
      · rename_i dm hdm
        cases h
        have hv := between_valid (decode_ok hda).2.1 (decode_ok hdb).2.1 hdm
        rcases D.between_spec (b := db) (decode_ok hda).1 with ⟨_, m', hm', _, _, hlast⟩ | ⟨_, herr⟩
        · rw [hm'] at hdm
          cases hdm
          rcases hlast with hs | ⟨f, rfl, hend⟩
          · exact Or.inl ⟨da, _, hda, hs, rfl⟩
          · obtain ⟨p, x, hpx, hx⟩ := hend.append (split da).int
            rw [hpx] at hv ⊢
            right
            rw [toList_encode, List.map_append, List.map_singleton, List.getLast?_append]
            simp only [List.getLast?_singleton, Option.some_or, ne_eq, Option.some.injEq]
            intro h0
            have hx62 : x < 62 := (validD_append.mp hv).2 x (by simp)
            exact hx (b62Char_inj hx62 (by decide) h0)
        · rw [herr] at hdm
          cases hdm
      · cases h

/-- `before b` traps `InvalidOrderKeyRange` exactly when `b` is `0`. -/
theorem before_range_iff {b : String} :
    before b = .error .invalidOrderKeyRange ↔ b.toList = ['0'] := by
  cases hdb : decode b with
  | error e =>
    have := decode_error hdb
    subst this
    simp only [before, hdb]
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    simp [decode, h, digitsOf, b62Index] at hdb
  | ok db =>
    obtain ⟨hne, hv, hl⟩ := decode_ok hdb
    have key := D.before_trap_iff hne
    have hz : db = [0] ↔ b.toList = ['0'] := by
      rw [hl]
      constructor
      · rintro rfl
        rfl
      · intro h
        exact map_b62Char_inj hv (by simp) h
    rw [← hz, ← key]
    simp only [before, hdb]
    cases hb : D.before db with
    | ok m => exact ⟨fun h => (by cases h), fun h => (by obtain ⟨e, he⟩ := h; cases he)⟩
    | error e =>
      refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
      simp only [D.before] at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · cases hb
          rfl

/-- `before b` traps `InvalidOrderKey` exactly when `b` is not a valid key. -/
theorem before_invalid_iff {b : String} :
    before b = .error .invalidOrderKey ↔ ¬ IsKey b := by
  unfold IsKey
  cases hdb : decode b with
  | error e =>
    have := decode_error hdb
    subst this
    simp [before, hdb]
  | ok db =>
    simp only [before, hdb]
    cases hb : D.before db with
    | ok m => simp
    | error e =>
      simp only [D.before] at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · cases hb
          simp

/-- `after a` traps `InvalidOrderKey` exactly when `a` is not a valid key. -/
theorem after_invalid_iff {a : String} :
    after a = .error .invalidOrderKey ↔ ¬ IsKey a := by
  unfold IsKey
  cases hda : decode a with
  | error e =>
    have := decode_error hda
    subst this
    simp [after, hda]
  | ok da => simp [after, hda]

/-- `after` never traps `InvalidOrderKeyRange`. -/
theorem after_ne_range {a : String} : after a ≠ .error .invalidOrderKeyRange := by
  cases hda : decode a with
  | error e =>
    have := decode_error hda
    subst this
    simp [after, hda]
  | ok da => simp [after, hda]

/-- `first` is a valid key. -/
theorem first_isKey : IsKey first := ⟨[36, 0], rfl⟩

/-- When `between a b` returns a key other than the bare successor of `a`'s
integer part, the key is `a`'s integer part followed by a non-empty fraction
whose last digit is not `0`. -/
theorem between_frac {a b m : String} (h : between a b = .ok m) :
    ∃ da, decode a = .ok da ∧
      ((∃ I, succ (split da).int = some I ∧ m = encode I) ∨
        ∃ f, m = encode ((split da).int ++ f) ∧ EndsNonzero f) := by
  simp only [between] at h
  split at h
  · cases h
  · rename_i da hda
    split at h
    · cases h
    · rename_i db hdb
      split at h
      · rename_i dm hdm
        cases h
        refine ⟨da, hda, ?_⟩
        rcases D.between_frac (decode_ok hda).1 hdm with hs | ⟨f, rfl, hend⟩
        · exact Or.inl ⟨_, hs, rfl⟩
        · exact Or.inr ⟨f, rfl, hend⟩
      · cases h

/- The values `src/order_key.rs` asserts in `exact_values`. -/
example : first = "a0" := rfl
example : render (after "a0") = "a1" := by decide +kernel
example : render (after "az") = "b00" := by decide +kernel
example : render (after "Zz") = "a0" := by decide +kernel
example : render (after "Yzz") = "Z0" := by decide +kernel
example : render (after "9") = "A00000000000000000000000000" := by decide +kernel
example : render (before "a0") = "Zz" := by decide +kernel
example : render (before "Z0") = "Yzz" := by decide +kernel
example : render (before "A00000000000000000000000000") = "9" := by decide +kernel
example : render (before "b00") = "az" := by decide +kernel
example : render (before "a0V") = "a0" := by decide +kernel
example : render (before "0") = "!InvalidOrderKeyRange" := by decide +kernel
example : render (after "zzzzzzzzzzzzzzzzzzzzzzzzzzz") = "zzzzzzzzzzzzzzzzzzzzzzzzzzzV" := by
  decide +kernel
example : render (between "a0" "a1") = "a0V" := by decide +kernel
example : render (between "a0" "a2") = "a1" := by decide +kernel
example : render (between "a0V" "a1") = "a0k" := by decide +kernel
example : render (between "a1" "a0") = "!InvalidOrderKeyRange" := by decide +kernel
example : render (between "a0" "a0") = "!InvalidOrderKeyRange" := by decide +kernel
example : render (between "a0" "a000") = "!InvalidOrderKeyRange" := by decide +kernel
example : render (after "") = "!InvalidOrderKey" := by decide +kernel
example : render (after "a-") = "!InvalidOrderKey" := by decide +kernel

/- A whole key can end in `0`, and `a0` lies strictly between `a` and `a00`
while `between` traps. -/
example : render (between "az" "b01") = "b00" := by decide +kernel
example : render (between "a" "a00") = "!InvalidOrderKeyRange" := by decide +kernel
example : "a" < "a0" ∧ "a0" < "a00" := by decide +kernel

end OrderKey

end Noon
