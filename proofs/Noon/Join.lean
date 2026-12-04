import Noon.LowerSound
import Noon.Order

/-
The join form of a slice read filter. A filter that is one `EXISTS` on a
policy table, correlated with the slice row by one column and comparing
another with the viewer id, may be emitted as a join driven from the policy
table. The join returns the same rows as the filter when the policy table
has a unique index whose columns are all among those two columns.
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

/-- A nested-loop join that keeps the inner row equals a filter by `any` (as
bags) when each inner row matches at most one outer row. -/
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

/-- A conjunction with a conjunct `p.vc = viewer` on the first local row. -/
def SqlB.pins (vc : Col) : SqlB → Bool
  | .cmp a op b =>
    decide (op = .eq)
      && ((decide (a = .loc 0 vc) && decide (b = .viewer))
          || (decide (a = .viewer) && decide (b = .loc 0 vc)))
  | .and a b => a.pins vc || b.pins vc
  | _ => false

theorem isTrue_eq3_comm (a b : Val) : (Val.eq3 a b).isTrue = (Val.eq3 b a).isTrue := by
  simp only [Val.isTrue_eq3]
  by_cases ha : a = .null
  · subst ha
    by_cases hb : b = .null <;> simp [hb]
  · by_cases hb : b = .null
    · subst hb
      simp [ha]
    · simp [ha, hb, Val.same_symm a b]

/-- A true conjunction that pins `vc` has a non-`NULL` `vc` the same as the
viewer id. -/
theorem SqlB.pins_sound {db : DB} {vc : Col} {c : SqlB} {ρ : BEnv} (h : c.pins vc = true)
    (ht : (c.eval db ρ).isTrue = true) :
    ((ρ.locals.getD 0 []).col vc) ≠ .null
      ∧ ((ρ.locals.getD 0 []).col vc).same ρ.viewerId = true := by
  induction c with
  | cmp a op b =>
    have key : ∀ x y : Val, (Val.eq3 x y).isTrue = true → x ≠ .null ∧ x.same y = true := by
      intro x y hxy
      simpa using hxy
    simp only [SqlB.pins, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key _ _ ht
    · have ht' : (Val.eq3 ((ρ.locals.getD 0 []).col vc) ρ.viewerId).isTrue = true := by
        rw [isTrue_eq3_comm]
        exact ht
      exact key _ _ ht'
  | and a b iha ihb =>
    simp only [SqlB.eval_and, TV.isTrue_and, Bool.and_eq_true] at ht
    simp only [SqlB.pins, Bool.or_eq_true] at h
    rcases h with h | h
    · exact iha h ht.1
    · exact ihb h ht.2
  | _ => simp [SqlB.pins] at h

/-- The rows of the join form `SELECT t.* FROM P AS p1 JOIN T AS t ON t.sc =
p1.jc WHERE rest`, in nested-loop order: `rest` reads the slice row as the
subject and the policy row as its first local row. -/
def joinSelect (db : DB) (env : QEnv) (P T : Table) (jc sc : Col) (rest : SqlB) : List Row :=
  (db P).flatMap fun p =>
    (db T).filter fun t =>
      (Val.eq3 (t.col sc) (p.col jc)).isTrue && (rest.eval db (env.benv t [p])).isTrue

/-- The rows of the filter form `SELECT t.* FROM T AS t WHERE EXISTS (SELECT 1
FROM P AS p1 WHERE p1.jc = t.sc AND rest LIMIT 1)`. -/
def existsSelect (db : DB) (env : QEnv) (P T : Table) (jc sc : Col) (rest : SqlB) : List Row :=
  (db T).filter fun t =>
    ((SqlB.exist P (.and (.cmp (.loc 0 jc) .eq (.subj sc)) rest)).eval db (env.benv t [])).isTrue

/-- **Join slice.** The join form returns the same bag of rows as the filter
form when the policy table has a unique index whose columns are all among the
join column and the column compared with the viewer id. -/
theorem join_slice {S : Schema} {db : DB} (hwf : S.WF db) {env : QEnv} {P T : Table}
    {jc sc vc : Col} {rest : SqlB} {td : TableDef} (htd : S.table? P = some td) {idx : Index}
    (hidx : idx ∈ td.indexes) (huniq : idx.unique = true)
    (hcols : ∀ c ∈ idx.cols, c = jc ∨ c = vc) (hpin : rest.pins vc = true) :
    (joinSelect db env P T jc sc rest).Perm (existsSelect db env P T jc sc rest) := by
  have hmem : td ∈ S.tables := List.mem_of_find?_eq_some htd
  have hname : td.name = P := by
    have := List.find?_some htd
    simpa using this
  have hu := hwf.unique td hmem idx hidx huniq
  rw [hname] at hu
  have hform : existsSelect db env P T jc sc rest = (db T).filter fun t =>
      (db P).any fun p =>
        (Val.eq3 (t.col sc) (p.col jc)).isTrue && (rest.eval db (env.benv t [p])).isTrue := by
    simp only [existsSelect, SqlB.eval_exist, TV.isTrue_ofBool]
    apply List.filter_congr
    intro t _
    apply any_congr_mem
    intro p _
    have hpush : (env.benv t []).push p = env.benv t [p] := rfl
    rw [hpush, SqlB.eval_and, TV.isTrue_and, SqlB.eval_cmp]
    show ((Val.eq3 (((env.benv t [p]).locals.getD 0 []).col jc) (t.col sc)).isTrue && _) = _
    rw [isTrue_eq3_comm]
    rfl
  rw [hform]
  unfold joinSelect
  apply flatMap_filter_perm
  intro t _
  apply length_filter_le_one
  refine List.Pairwise.imp ?_ hu
  intro p q hpq ⟨hp, hq⟩
  apply hpq
  simp only [Bool.and_eq_true] at hp hq
  have hpj : (Val.eq3 (p.col jc) (t.col sc)).isTrue = true := by rw [isTrue_eq3_comm]; exact hp.1
  have hqj : (Val.eq3 (q.col jc) (t.col sc)).isTrue = true := by rw [isTrue_eq3_comm]; exact hq.1
  simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at hpj hqj
  have hpv := SqlB.pins_sound (db := db) (ρ := env.benv t [p]) hpin hp.2
  have hqv := SqlB.pins_sound (db := db) (ρ := env.benv t [q]) hpin hq.2
  intro c hc
  rcases hcols c hc with rfl | rfl
  · exact ⟨hpj.1, Val.same_trans hpj.2 (by rw [Val.same_symm]; exact hqj.2)⟩
  · exact ⟨hpv.1, Val.same_trans hpv.2 (by rw [Val.same_symm]; exact hqv.2)⟩

/-- The slice rows a join-form `SELECT` keeps are `joinSelect`: the policy
table is source 0 and a local row, the slice table is joined as source 1 and
is the subject, and the `WHERE` is the rest of the policy. -/
theorem kept_join_form {db : DB} {env : QEnv} {sel : Select} {P T : Table} {jc sc : Col}
    {rest : SqlB} {a : Option Alias} {b : Alias} (hsrc : sel.source = some ⟨P, a⟩)
    (hj : sel.joins = [⟨false, T, b, sc, 0, jc⟩]) (hsubj : sel.subj = 1)
    (hloc : sel.locals = [0]) (hw : sel.wheres = [.policy rest]) :
    (sel.kept db env).map (fun tup => tup.getD 1 []) = joinSelect db env P T jc sc rest := by
  simp only [Select.kept, Select.tuples, hsrc, hj, hw, List.foldl_cons, List.foldl_nil, joinStep,
    Bool.false_and, Bool.false_eq_true, ite_false, List.all_cons, List.all_nil, Bool.and_true,
    WherePart.holds, Select.benv, hsubj, hloc, joinSelect, List.flatMap_map, List.filter_flatMap,
    List.map_flatMap, List.filter_map, List.map_map, List.map_cons, List.map_nil]
  congr 1
  funext p
  induction db T with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.filter_cons] at ih ⊢
    by_cases h1 : (Val.eq3 (t.col sc) (p.col jc)).isTrue = true
    · by_cases h2 : (rest.eval db (env.benv t [p])).isTrue = true
      · simpa [h1, h2] using ih
      · simpa [h1, h2] using ih
    · simpa [h1] using ih

/-- Two lists with the same elements sort to the same list under an order
that tells their elements apart. -/
theorem mergeSort_eq_of_perm {α} {le : α → α → Bool}
    (trans : ∀ a b c : α, le a b → le b c → le a c) (total : ∀ a b : α, le a b || le b a)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂)
    (anti : ∀ a b, a ∈ l₁ → b ∈ l₁ → le a b → le b a → a = b) :
    l₁.mergeSort le = l₂.mergeSort le := by
  apply List.Perm.eq_of_pairwise (le := fun a b => le a b = true)
  · intro a b ha hb hab hba
    have ha' : a ∈ l₁ := (List.mergeSort_perm l₁ le).mem_iff.mp ha
    have hb' : b ∈ l₁ := hp.mem_iff.mpr ((List.mergeSort_perm l₂ le).mem_iff.mp hb)
    exact anti a b ha' hb' hab hba
  · exact List.pairwise_mergeSort trans total l₁
  · exact List.pairwise_mergeSort trans total l₂
  · exact (List.mergeSort_perm l₁ le).trans (hp.trans (List.mergeSort_perm l₂ le).symm)

/-- **Join slice, ordered.** Under an `ORDER BY` that tells the slice rows
apart (its last key is the primary key), the join form and the filter form
return the same rows in the same order, so `LIMIT` and `OFFSET` return the
same rows too. The slice row is source 1 of the keys, as in the join form. -/
theorem join_slice_ordered {S : Schema} {db : DB} (hwf : S.WF db) {env : QEnv} {P T : Table}
    {jc sc vc : Col} {rest : SqlB} {td : TableDef} (htd : S.table? P = some td) {idx : Index}
    (hidx : idx ∈ td.indexes) (huniq : idx.unique = true)
    (hcols : ∀ c ∈ idx.cols, c = jc ∨ c = vc) (hpin : rest.pins vc = true)
    (ks : List OrderKey)
    (anti : ∀ a b, a ∈ db T → b ∈ db T → orderLe ks [[], a] [[], b] = true →
      orderLe ks [[], b] [[], a] = true → a = b) :
    (joinSelect db env P T jc sc rest).mergeSort (fun a b => orderLe ks [[], a] [[], b])
      = (existsSelect db env P T jc sc rest).mergeSort
          (fun a b => orderLe ks [[], a] [[], b]) := by
  have hp := join_slice hwf (env := env) (T := T) (sc := sc) htd hidx huniq hcols hpin
  apply mergeSort_eq_of_perm (le := fun a b => orderLe ks [[], a] [[], b])
    (fun _ _ _ => orderLe_trans ks) (fun a b => orderLe_total ks [[], a] [[], b]) hp
  intro a b ha hb
  have hsub : ∀ x, x ∈ joinSelect db env P T jc sc rest → x ∈ db T := by
    intro x hx
    simp only [joinSelect, List.mem_flatMap, List.mem_filter] at hx
    obtain ⟨_, _, hx, _⟩ := hx
    exact hx
  exact anti a b (hsub a ha) (hsub b hb)

/-- The `EXISTS` of the filter form on a slice row: whether some policy row
joins the row and passes the rest of the policy. -/
theorem exists_join_eval (db : DB) (env : QEnv) (P : Table) (jc sc : Col) (rest : SqlB)
    (t : Row) :
    ((SqlB.exist P (.and (.cmp (.loc 0 jc) .eq (.subj sc)) rest)).eval db (env.benv t [])).isTrue
      = (db P).any fun p =>
          (Val.eq3 (t.col sc) (p.col jc)).isTrue && (rest.eval db (env.benv t [p])).isTrue := by
  simp only [SqlB.eval_exist, TV.isTrue_ofBool]
  apply any_congr_mem
  intro p _
  have hpush : (env.benv t []).push p = env.benv t [p] := rfl
  rw [hpush, SqlB.eval_and, TV.isTrue_and, SqlB.eval_cmp]
  show ((Val.eq3 (((env.benv t [p]).locals.getD 0 []).col jc) (t.col sc)).isTrue && _) = _
  rw [isTrue_eq3_comm]
  rfl

/-- No two policy rows both join a slice row and pass the rest of the
policy, when the policy table has a unique index over the join column and
the column compared with the viewer id. -/
theorem policy_row_pairwise {S : Schema} {db : DB} (hwf : S.WF db) (env : QEnv) {P : Table}
    {jc sc vc : Col} {rest : SqlB} {td : TableDef} (htd : S.table? P = some td) {idx : Index}
    (hidx : idx ∈ td.indexes) (huniq : idx.unique = true)
    (hcols : ∀ c ∈ idx.cols, c = jc ∨ c = vc) (hpin : rest.pins vc = true) (t : Row) :
    (db P).Pairwise fun p q =>
      ¬ (((Val.eq3 (t.col sc) (p.col jc)).isTrue && (rest.eval db (env.benv t [p])).isTrue) = true
        ∧ ((Val.eq3 (t.col sc) (q.col jc)).isTrue && (rest.eval db (env.benv t [q])).isTrue)
            = true) := by
  have hmem : td ∈ S.tables := List.mem_of_find?_eq_some htd
  have hname : td.name = P := by
    have := List.find?_some htd
    simpa using this
  have hu := hwf.unique td hmem idx hidx huniq
  rw [hname] at hu
  refine List.Pairwise.imp ?_ hu
  intro p q hpq ⟨hp, hq⟩
  apply hpq
  simp only [Bool.and_eq_true] at hp hq
  have hpj : (Val.eq3 (p.col jc) (t.col sc)).isTrue = true := by rw [isTrue_eq3_comm]; exact hp.1
  have hqj : (Val.eq3 (q.col jc) (t.col sc)).isTrue = true := by rw [isTrue_eq3_comm]; exact hq.1
  simp only [Val.isTrue_eq3, Bool.and_eq_true, decide_eq_true_eq] at hpj hqj
  have hpv := SqlB.pins_sound (db := db) (ρ := env.benv t [p]) hpin hp.2
  have hqv := SqlB.pins_sound (db := db) (ρ := env.benv t [q]) hpin hq.2
  intro c hc
  rcases hcols c hc with rfl | rfl
  · exact ⟨hpj.1, Val.same_trans hpj.2 (by rw [Val.same_symm]; exact hqj.2)⟩
  · exact ⟨hpv.1, Val.same_trans hpv.2 (by rw [Val.same_symm]; exact hqv.2)⟩

end Noon

