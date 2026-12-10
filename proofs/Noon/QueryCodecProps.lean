import Noon.QueryCodec

/-
Properties of the `QueryCodec` model. The six exported theorems in
`Noon.QueryCodec`:

- `percent_decode_encode_roundtrip`
- `percent_encode_safe_bytes`
- `parse_format_roundtrip`
- `format_parse_canonical`
- `parse_default_on_missing_or_invalid`
- `format_query_no_injection`
-/
namespace Noon
namespace QueryCodec

/-! ### Percent-encoding -/

private theorem hexVal_hexDigit : ∀ n, n < 16 → hexVal (hexDigit n) = some n := by
  decide

private theorem hexDigit_unreserved : ∀ n, n < 16 → isUnreserved (hexDigit n) = true := by
  decide

private theorem unreserved_ne_pct (b : UInt8) (h : isUnreserved b = true) : b ≠ 37 := by
  intro hb
  subst hb
  simp [isUnreserved] at h

private theorem unreserved_ne_plus (b : UInt8) (h : isUnreserved b = true) : b ≠ 43 := by
  intro hb
  subst hb
  simp [isUnreserved] at h

private theorem byte_of_hex (b : UInt8) : ((b.toNat / 16) * 16 + b.toNat % 16).toUInt8 = b := by
  have h : (b.toNat / 16) * 16 + b.toNat % 16 = b.toNat := by omega
  rw [h]
  exact UInt8.ofNat_toNat

theorem rawDecode_percentEncode (plus : Bool) :
    ∀ bs : Bytes, rawDecode plus (percentEncode bs) = some bs
  | [] => rfl
  | b :: bs => by
    have ih := rawDecode_percentEncode plus bs
    by_cases hu : isUnreserved b = true
    · have h37 := unreserved_ne_pct b hu
      have h43 := unreserved_ne_plus b hu
      have he : percentEncode (b :: bs) = b :: percentEncode bs := by
        simp [percentEncode, encByte, hu]
      rw [he, rawDecode.eq_def]
      simp [h37, h43, ih]
    · have hb := b.toNat_lt
      have hlt1 : b.toNat / 16 < 16 := by omega
      have hlt2 : b.toNat % 16 < 16 := by omega
      have he : percentEncode (b :: bs) =
          37 :: hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: percentEncode bs := by
        simp [percentEncode, encByte, hu]
      rw [he, rawDecode.eq_def]
      simp only [↓reduceIte, hexVal_hexDigit _ hlt1, hexVal_hexDigit _ hlt2, ih, Option.map_some,
        byte_of_hex]

/-- Percent-decoding undoes percent-encoding on strict UTF-8 with no NUL, for
query values (`+` is a space) and path segments alike. -/
theorem percent_decode_encode_roundtrip (plus : Bool) (bs : Bytes)
    (h : textOk bs = true) : percentDecode plus (percentEncode bs) = some bs := by
  simp [percentDecode, rawDecode_percentEncode, h]

/-- A byte a query string may carry outside its delimiters: unreserved or the
`%` of an escape. -/
def safeByte (b : UInt8) : Bool := isUnreserved b || b == 37

theorem safeByte_not_delim (b : UInt8) (h : safeByte b = true) :
    b ≠ 35 ∧ b ≠ 63 ∧ b ≠ 38 ∧ b ≠ 61 ∧ b ≠ 43 ∧ b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 32 ∧
      b.toNat ≥ 0x20 ∧ b.toNat ≠ 0x7f := by
  simp only [safeByte, isUnreserved, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hb : b.toNat < 256 := b.toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro he; subst he; simp at h)
    | omega
    | (rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
        first | omega | (subst h; decide))

theorem mem_percentEncode {bs : Bytes} {x : UInt8} (hx : x ∈ percentEncode bs) :
    safeByte x = true := by
  induction bs with
  | nil => simp [percentEncode] at hx
  | cons b bs ih =>
    simp only [percentEncode, List.mem_append] at hx
    rcases hx with hx | hx
    · unfold encByte at hx
      split at hx
      · rename_i hu
        simp at hx
        subst hx
        simp [safeByte, hu]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        have hb := b.toNat_lt
        have hlt1 : b.toNat / 16 < 16 := by omega
        have hlt2 : b.toNat % 16 < 16 := by omega
        rcases hx with hx | hx | hx
        · subst hx; rfl
        · subst hx; simp [safeByte, hexDigit_unreserved _ hlt1]
        · subst hx; simp [safeByte, hexDigit_unreserved _ hlt2]
    · exact ih hx

/-- Every byte of `percentEncode bs` is unreserved or the `%` of an uppercase
`%XX` escape, so it is never `#`, `?`, `&`, `=`, `+`, `/`, `\`, space, or a
C0 or DEL control byte. -/
theorem percent_encode_safe_bytes (bs : Bytes) :
    (∀ x ∈ percentEncode bs, isUnreserved x = true ∨ x = 37) ∧
    (∀ x ∈ percentEncode bs,
      x ≠ 35 ∧ x ≠ 63 ∧ x ≠ 38 ∧ x ≠ 61 ∧ x ≠ 43 ∧ x ≠ 47 ∧ x ≠ 92 ∧ x ≠ 32 ∧
        x.toNat ≥ 0x20 ∧ x.toNat ≠ 0x7f) := by
  constructor
  · intro x hx
    have := mem_percentEncode hx
    simpa [safeByte] using this
  · intro x hx
    exact safeByte_not_delim x (mem_percentEncode hx)

/-! ### Scalars -/

/-- A value of a scalar type. -/
def Scalar.typed : Scalar → QVal → Bool
  | .str, .str b => textOk b
  | .id, .str b => !b.isEmpty && textOk b
  | .int, .int i => decide (i.natAbs ≤ intMax)
  | .bool, .bool _ => true
  | .enum ws, .enum i => decide (i < ws.length)
  | _, _ => false

/-- A value of a parameter: `none` for an `Option`, or a value of its scalar
type. -/
def QParam.typed (p : QParam) (v : QVal) : Bool :=
  (p.opt && v == .none) || p.scalar.typed v

/-- A `snake_case` parameter name: `[a-z][a-z0-9_]*`. -/
def nameOk : Bytes → Bool
  | [] => false
  | c :: cs => inRange c 97 122 && cs.all fun b => inRange b 97 122 || inRange b 48 57 || b == 95

/-- Distinct wire names of strict UTF-8 text with no NUL. -/
def Scalar.WF : Scalar → Prop
  | .enum ws => ws.Nodup ∧ ∀ w ∈ ws, textOk w = true
  | _ => True

/-- A well-formed parameter: a `snake_case` name, distinct wire names, an
`Option` defaulting to `none`, and a default of its type. -/
structure QParam.WF (p : QParam) : Prop where
  name : nameOk p.name = true
  scalar : p.scalar.WF
  optNone : p.opt = true → p.dflt = .none
  dflt : p.typed p.dflt = true

/-- A well-formed schema: well-formed parameters with distinct names. -/
def QuerySchema.WF (s : QuerySchema) : Prop :=
  (s.map (·.name)).Nodup ∧ ∀ p ∈ s, p.WF

/-- A value assignment of a schema: one value of each parameter's type, in
declared order. -/
inductive Typed : QuerySchema → List QVal → Prop where
  | nil : Typed [] []
  | cons {p : QParam} {v : QVal} {s : QuerySchema} {vs : List QVal} :
      p.typed v = true → Typed s vs → Typed (p :: s) (v :: vs)

private theorem utf8Ok_ascii : ∀ bs : Bytes, (∀ b ∈ bs, b.toNat < 0x80) → utf8Ok bs = true
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    have ih := utf8Ok_ascii bs fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [utf8Ok.eq_def]
    dsimp only
    simp only [hb, ↓reduceIte]
    exact ih

private theorem textOk_ascii (bs : Bytes)
    (h : ∀ b ∈ bs, 0 < b.toNat ∧ b.toNat < 0x80) : textOk bs = true := by
  simp only [textOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨utf8Ok_ascii bs fun b hb => (h b hb).2, fun b hb => ?_⟩
  have := (h b hb).1
  simp only [bne_iff_ne, ne_eq]
  intro he
  subst he
  simp at this

private theorem digit_facts : ∀ k, k < 10 →
    digitVal (48 + k).toUInt8 = k ∧ isDigit (48 + k).toUInt8 = true ∧
      (0 < k → (48 + k).toUInt8 ≠ 48) := by
  decide

private theorem digitsNat_snoc (xs : Bytes) (d : UInt8) :
    digitsNat (xs ++ [d]) = digitsNat xs * 10 + digitVal d := by
  simp [digitsNat, List.foldl_append]

private theorem natDigits_spec (n : Nat) :
    digitsNat (natDigits n) = n ∧ (natDigits n).all isDigit = true ∧
      ∃ d rest, natDigits n = d :: rest ∧ (d = 48 → n = 0 ∧ rest = []) := by
  rw [natDigits]
  split
  · rename_i h
    have := digit_facts n h
    refine ⟨?_, ?_, _, [], rfl, ?_⟩
    · simp only [digitsNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      exact this.1
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact this.2.1
    · intro hd
      by_cases hn : n = 0
      · exact ⟨hn, rfl⟩
      · exact absurd hd (this.2.2 (Nat.pos_of_ne_zero hn))
  · rename_i h
    have hm := digit_facts (n % 10) (Nat.mod_lt _ (by omega))
    obtain ⟨ih1, ih2, d, rest, hd, hz⟩ := natDigits_spec (n / 10)
    refine ⟨?_, ?_, d, rest ++ [(48 + n % 10).toUInt8], ?_, ?_⟩
    · rw [digitsNat_snoc, ih1, hm.1]
      omega
    · simp only [List.all_append, ih2, List.all_cons, List.all_nil, Bool.and_true,
        Bool.true_and]
      exact hm.2.1
    · rw [hd]; rfl
    · intro h48
      have := (hz h48).1
      omega
termination_by n
decreasing_by omega

private theorem natDigits_ascii (n : Nat) : ∀ b ∈ natDigits n, 0 < b.toNat ∧ b.toNat < 0x80 := by
  intro b hb
  have hall := (natDigits_spec n).2.1
  have hd : isDigit b = true := List.all_eq_true.mp hall b hb
  simp [isDigit, inRange] at hd
  omega

private theorem parseNatStrict_natDigits (n : Nat) : parseNatStrict (natDigits n) = some n := by
  obtain ⟨h1, h2, d, rest, hd, hz⟩ := natDigits_spec n
  rw [hd] at h1 h2 ⊢
  simp only [parseNatStrict, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1]
  have hc : ¬(d = 48 ∧ rest ≠ []) := fun ⟨h48, hne⟩ => hne (hz h48).2
  simp only [hc, ↓reduceIte]

private theorem natDigits_head_ne_minus (n : Nat) :
    ∃ d rest, natDigits n = d :: rest ∧ d ≠ 45 := by
  obtain ⟨_, h2, d, rest, hd, _⟩ := natDigits_spec n
  refine ⟨d, rest, hd, ?_⟩
  rw [hd] at h2
  have : isDigit d = true := by simp at h2; exact h2.1
  intro he
  subst he
  simp [isDigit, inRange] at this

theorem parseInt_intDec (i : Int) (h : i.natAbs ≤ intMax) : parseInt (intDec i) = some i := by
  unfold intDec
  split
  · rename_i hneg
    have hpos : 0 < i.natAbs := by omega
    simp only [parseInt, ↓reduceIte, parseNatStrict_natDigits, hpos, h, and_self]
    congr 1
    omega
  · rename_i hnn
    obtain ⟨d, rest, hd, hne⟩ := natDigits_head_ne_minus i.natAbs
    have hp := parseNatStrict_natDigits i.natAbs
    rw [hd] at hp ⊢
    simp only [parseInt, hne, ↓reduceIte, hp, h]
    congr 1
    omega

theorem textOk_intDec (i : Int) : textOk (intDec i) = true := by
  apply textOk_ascii
  intro b hb
  unfold intDec at hb
  split at hb
  · simp only [List.mem_cons] at hb
    rcases hb with hb | hb
    · subst hb; decide
    · exact natDigits_ascii _ b hb
  · exact natDigits_ascii _ b hb

theorem indexOf?_getElem : ∀ (ws : List Bytes) (i : Nat) (hi : i < ws.length),
    ws.Nodup → indexOf? ws[i] ws = some i
  | [], _, hi, _ => absurd hi (by simp)
  | w :: ws, 0, _, _ => by simp [indexOf?]
  | w :: ws, j + 1, hi, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have hj : j < ws.length := by simp at hi; omega
    have hne : w ≠ ws[j] := by
      intro he
      exact hnd'.1 (he ▸ List.getElem_mem hj)
    simp only [List.getElem_cons_succ, indexOf?, hne, ↓reduceIte,
      indexOf?_getElem ws j hj hnd'.2, Option.map_some]

/-- Parsing the wire text of a value of a scalar type gives the value back, and
the wire text is strict UTF-8 with no NUL. -/
theorem parseScalar_formatScalar (sc : Scalar) (v : QVal) (hwf : sc.WF)
    (ht : sc.typed v = true) :
    parseScalar sc (formatScalar sc v) = some v ∧ textOk (formatScalar sc v) = true := by
  cases sc <;> cases v <;> simp [Scalar.typed] at ht
  case str.str b => exact ⟨rfl, ht⟩
  case id.str b =>
    refine ⟨?_, ht.2⟩
    have : b ≠ [] := by intro h; simp [h] at ht
    simp [parseScalar, formatScalar, this]
  case int.int i =>
    exact ⟨by simp [parseScalar, formatScalar, parseInt_intDec i ht], textOk_intDec i⟩
  case bool.bool b =>
    cases b <;> exact ⟨by decide, by decide⟩
  case enum.enum ws i =>
    have hget : ws.getD i [] = ws[i] := by simp [List.getD, ht]
    refine ⟨?_, ?_⟩
    · simp only [parseScalar, formatScalar, hget, indexOf?_getElem ws i ht hwf.1, Option.map_some]
    · simp only [formatScalar, hget]
      exact hwf.2 _ (List.getElem_mem ht)

/-! ### Splitting a formatted query -/

private theorem splitBy_noSep (x : Bytes) (h : 38 ∉ x) : splitBy 38 x = [x] := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ 38 := fun he => h (he ▸ List.mem_cons_self ..)
    have ih' := ih fun hm => h (List.mem_cons_of_mem _ hm)
    simp [splitBy, hb, ih']

private theorem splitBy_append (x r : Bytes) (h : 38 ∉ x) :
    splitBy 38 (x ++ 38 :: r) = x :: splitBy 38 r := by
  induction x with
  | nil => simp [splitBy]
  | cons b bs ih =>
    have hb : b ≠ 38 := fun he => h (he ▸ List.mem_cons_self ..)
    have ih' := ih fun hm => h (List.mem_cons_of_mem _ hm)
    simp [splitBy, hb, ih']

private theorem splitBy_joinAmp : ∀ xs : List Bytes, xs ≠ [] → (∀ x ∈ xs, 38 ∉ x) →
    splitBy 38 (joinAmp xs) = xs
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by simp [joinAmp, splitBy_noSep x (h x (List.mem_singleton_self x))]
  | x :: y :: ys, _, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := splitBy_joinAmp (y :: ys) (by simp) fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [joinAmp]
    rw [splitBy_append _ _ hx, ih]

private theorem splitEq_append (k r : Bytes) (h : 61 ∉ k) : splitEq (k ++ 61 :: r) = (k, r) := by
  induction k with
  | nil => simp [splitEq]
  | cons b bs ih =>
    have hb : b ≠ 61 := fun he => h (he ▸ List.mem_cons_self ..)
    have ih' := ih fun hm => h (List.mem_cons_of_mem _ hm)
    simp [splitEq, hb, ih']

private theorem nameOk_unreserved (n : Bytes) (h : nameOk n = true) :
    ∀ b ∈ n, isUnreserved b = true ∧ 0 < b.toNat ∧ b.toNat < 0x80 := by
  cases n with
  | nil => simp [nameOk] at h
  | cons c cs =>
    simp only [nameOk, Bool.and_eq_true, List.all_eq_true] at h
    intro b hb
    have hlt := b.toNat_lt
    simp only [List.mem_cons] at hb
    rcases hb with hb | hb
    · have hc := h.1
      rw [← hb] at hc
      simp only [inRange, decide_eq_true_eq] at hc
      simp only [isUnreserved, Bool.or_eq_true, decide_eq_true_eq]
      omega
    · have := h.2 b hb
      simp only [inRange, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      simp only [isUnreserved, Bool.or_eq_true, decide_eq_true_eq]
      rcases this with (h1 | h1) | h1
      · omega
      · omega
      · subst h1; decide

private theorem percentEncode_unreserved : ∀ n : Bytes, (∀ b ∈ n, isUnreserved b = true) →
    percentEncode n = n
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    simp [percentEncode, encByte, hb,
      percentEncode_unreserved bs fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The `(key, raw value)` pairs a formatted query carries. -/
def kvs : QuerySchema → List QVal → List (Bytes × Bytes)
  | p :: s, v :: vs =>
    if v = p.dflt then kvs s vs else (p.name, percentEncode (formatScalar p.scalar v)) :: kvs s vs
  | _, _ => []

private theorem segs_kvs (s : QuerySchema) (vals : List QVal)
    (hn : ∀ p ∈ s, nameOk p.name = true) :
    (segs s vals).filterMap pairOf = kvs s vals ∧
      (∀ x ∈ segs s vals, x ≠ [] ∧ 38 ∉ x) ∧ (segs s vals = [] ↔ kvs s vals = []) := by
  induction s generalizing vals with
  | nil => cases vals <;> simp [segs, kvs]
  | cons p s ih =>
    cases vals with
    | nil => simp [segs, kvs]
    | cons v vs =>
      have hp := hn p (List.mem_cons_self ..)
      obtain ⟨ih1, ih2, ih3⟩ := ih vs fun q hq => hn q (List.mem_cons_of_mem _ hq)
      have hu := nameOk_unreserved p.name hp
      have henc : percentEncode p.name = p.name :=
        percentEncode_unreserved _ fun b hb => (hu b hb).1
      by_cases hv : v = p.dflt
      · have hs : segs (p :: s) (v :: vs) = segs s vs := by simp [segs, segOf, hv]
        have hk : kvs (p :: s) (v :: vs) = kvs s vs := by simp [kvs, hv]
        rw [hs, hk]
        exact ⟨ih1, ih2, ih3⟩
      · have h61 : (61 : UInt8) ∉ p.name := by
          intro hm
          have := (hu 61 hm).1
          simp [isUnreserved] at this
        have hdec : percentDecode true p.name = some p.name := by
          have := percent_decode_encode_roundtrip true p.name
            (textOk_ascii _ fun b hb => (hu b hb).2)
          rwa [henc] at this
        have hpair : pairOf (p.name ++ 61 :: percentEncode (formatScalar p.scalar v)) =
            some (p.name, percentEncode (formatScalar p.scalar v)) := by
          simp [pairOf, splitEq_append _ _ h61, hdec]
        refine ⟨?_, ?_, ?_⟩
        · simp [segs, segOf, kvs, hv, henc, hpair, ih1]
        · simp only [segs, segOf, hv, ↓reduceIte, henc, List.mem_cons]
          rintro x (rfl | hx)
          · refine ⟨by simp, ?_⟩
            simp only [List.mem_append, List.mem_cons, not_or]
            refine ⟨fun hm => ?_, by decide, fun hm => ?_⟩
            · have := (hu 38 hm).1
              simp [isUnreserved] at this
            · exact (safeByte_not_delim 38 (mem_percentEncode hm)).2.2.1 rfl
          · exact ih2 x hx
        · simp [segs, segOf, kvs, hv]

theorem splitQueryPairs_formatQuery (s : QuerySchema) (vals : List QVal)
    (hn : ∀ p ∈ s, nameOk p.name = true) :
    splitQueryPairs (formatQuery s vals) = kvs s vals := by
  obtain ⟨h1, h2, h3⟩ := segs_kvs s vals hn
  unfold formatQuery
  cases hseg : segs s vals with
  | nil =>
    rw [h3.mp hseg]
    rfl
  | cons x xs =>
    rw [hseg] at h1 h2
    rw [← h1]
    simp only [splitQueryPairs, stripQ, ↓reduceIte]
    rw [splitBy_joinAmp _ (by simp) fun y hy => (h2 y hy).2]
    congr 1
    apply List.filter_eq_self.mpr
    intro y hy
    simpa using (h2 y hy).1

/-! ### Parsing a formatted query -/

private theorem find_kvs_none (s : QuerySchema) (vals : List QVal) (n : Bytes)
    (h : n ∉ s.map (·.name)) : (kvs s vals).find? (fun kv => kv.1 == n) = none := by
  induction s generalizing vals with
  | nil => cases vals <;> simp [kvs]
  | cons p s ih =>
    cases vals with
    | nil => simp [kvs]
    | cons v vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have ih' := ih vs h.2
      unfold kvs
      split
      · exact ih'
      · have hne : (p.name == n) = false := by simp; exact fun he => h.1 he.symm
        simp [hne, ih']

private theorem parseOne_cons_other (q p : QParam) (kv : Bytes × Bytes)
    (rest : List (Bytes × Bytes)) (hkv : kv.1 = p.name) (hne : p.name ≠ q.name) :
    parseOne q (kv :: rest) = parseOne q rest := by
  have : (kv.1 == q.name) = false := by simp [hkv, hne]
  simp [parseOne, this]

theorem parse_kvs (s : QuerySchema) (vals : List QVal) (hwf : s.WF) (ht : Typed s vals) :
    s.map (fun q => parseOne q (kvs s vals)) = vals := by
  induction ht with
  | nil => rfl
  | @cons p v s vs hpv _ ih =>
    obtain ⟨hnd, hps⟩ := hwf
    have hnd' : p.name ∉ s.map (·.name) ∧ (s.map (·.name)).Nodup := List.nodup_cons.mp hnd
    have ih' := ih ⟨hnd'.2, fun q hq => hps q (List.mem_cons_of_mem _ hq)⟩
    have hpw := hps p (List.mem_cons_self ..)
    have hk : ∀ q ∈ s, parseOne q (kvs (p :: s) (v :: vs)) = parseOne q (kvs s vs) := by
      intro q hq
      have hqn : p.name ≠ q.name := by
        intro he
        exact hnd'.1 (he ▸ List.mem_map_of_mem hq)
      by_cases hv : v = p.dflt
      · simp only [kvs, hv, ↓reduceIte]
      · simp only [kvs, hv, ↓reduceIte]
        exact parseOne_cons_other q p _ _ rfl hqn
    have htail := (List.map_congr_left hk).trans ih'
    simp only [List.map_cons, htail, List.cons.injEq, and_true]
    by_cases hv : v = p.dflt
    · simp only [kvs, hv, ↓reduceIte, parseOne, find_kvs_none s vs p.name hnd'.1]
    · have hsc : p.scalar.typed v = true := by
        unfold QParam.typed at hpv
        cases ho : p.opt
        · simpa [ho] using hpv
        · have := hpw.optNone ho
          cases v <;> simp_all
      obtain ⟨hparse, htext⟩ := parseScalar_formatScalar p.scalar v hpw.scalar hsc
      simp [kvs, hv, parseOne, percent_decode_encode_roundtrip true _ htext,
        hparse]

/-- Parsing a formatted query gives back every typed value assignment of a
well-formed schema. -/
theorem parse_format_roundtrip (s : QuerySchema) (vals : List QVal) (hwf : s.WF)
    (ht : Typed s vals) : parseQuery s (formatQuery s vals) = vals := by
  unfold parseQuery
  rw [splitQueryPairs_formatQuery s vals fun p hp => (hwf.2 p hp).name]
  exact parse_kvs s vals hwf ht

/-! ### Defaults and canonical forms -/

private theorem parseInt_bound (t : Bytes) (i : Int) (h : parseInt t = some i) :
    i.natAbs ≤ intMax := by
  unfold parseInt at h
  split at h
  · simp at h
  · split at h
    · split at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq] at h
          subst h
          simp only [Int.natAbs_neg]
          have := hc.2
          omega
        · simp at h
      · simp at h
    · split at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq] at h
          subst h
          simpa using hc
        · simp at h
      · simp at h

private theorem indexOf?_lt (t : Bytes) : ∀ (ws : List Bytes) (i : Nat),
    indexOf? t ws = some i → i < ws.length
  | [], _, h => by simp [indexOf?] at h
  | w :: ws, i, h => by
    simp only [indexOf?] at h
    split at h
    · simp at h; subst h; simp
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := indexOf?_lt t ws j hj
      simp; omega

private theorem parseScalar_typed (sc : Scalar) (t : Bytes) (v : QVal)
    (ht : textOk t = true) (h : parseScalar sc t = some v) : sc.typed v = true := by
  cases sc with
  | str => simp [parseScalar] at h; subst h; simpa [Scalar.typed] using ht
  | id =>
    simp only [parseScalar] at h
    split at h
    · simp at h
    · rename_i hne
      simp at h; subst h
      simp [Scalar.typed, ht, hne]
  | int =>
    simp only [parseScalar, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    simpa [Scalar.typed] using parseInt_bound t i hi
  | bool =>
    simp only [parseScalar] at h
    split at h
    · simp at h; subst h; rfl
    · split at h
      · simp at h; subst h; rfl
      · simp at h
  | enum ws =>
    simp only [parseScalar, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    simpa [Scalar.typed] using indexOf?_lt t ws i hi

theorem parseOne_typed (p : QParam) (pairs : List (Bytes × Bytes)) (hwf : p.WF) :
    p.typed (parseOne p pairs) = true := by
  unfold parseOne
  split
  · exact hwf.dflt
  · split
    · exact hwf.dflt
    · rename_i t hdec
      cases hps : parseScalar p.scalar t with
      | none => simpa using hwf.dflt
      | some v =>
        have ht : textOk t = true := by
          unfold percentDecode at hdec
          split at hdec
          · split at hdec
            · simp at hdec; subst hdec; assumption
            · simp at hdec
          · simp at hdec
        simp only [Option.getD_some]
        simp [QParam.typed, parseScalar_typed p.scalar t v ht hps]

theorem parseQuery_typed (s : QuerySchema) (raw : Bytes) (hwf : s.WF) :
    Typed s (parseQuery s raw) := by
  unfold parseQuery
  induction s with
  | nil => exact Typed.nil
  | cons p s ih =>
    simp only [List.map_cons]
    refine Typed.cons (parseOne_typed p _ (hwf.2 p (List.mem_cons_self ..))) ?_
    have hnd : p.name ∉ s.map (·.name) ∧ (s.map (·.name)).Nodup := List.nodup_cons.mp hwf.1
    exact ih ⟨hnd.2, fun q hq => hwf.2 q (List.mem_cons_of_mem _ hq)⟩

/-- Parsing and formatting reach canonical fixed points: a parsed query
formats to a query that parses to the same values, and a formatted query
reparses and reformats to itself. -/
theorem format_parse_canonical (s : QuerySchema) (hwf : s.WF) :
    (∀ q : Bytes, parseQuery s (formatQuery s (parseQuery s q)) = parseQuery s q) ∧
    (∀ v : List QVal, Typed s v →
      formatQuery s (parseQuery s (formatQuery s v)) = formatQuery s v) := by
  refine ⟨fun q => ?_, fun v hv => ?_⟩
  · exact parse_format_roundtrip s _ hwf (parseQuery_typed s q hwf)
  · rw [parse_format_roundtrip s v hwf hv]

theorem parseQuery_eq_map (s : QuerySchema) (raw : Bytes) :
    parseQuery s raw = s.map fun p => parseOne p (splitQueryPairs raw) := rfl

/-- A parameter whose key is absent, or whose first value does not decode or
parse, takes its declared default. -/
theorem parse_default_on_missing_or_invalid (p : QParam) (pairs : List (Bytes × Bytes)) :
    (pairs.find? (fun kv => kv.1 == p.name) = none → parseOne p pairs = p.dflt) ∧
    (∀ kv, pairs.find? (fun kv => kv.1 == p.name) = some kv →
      (percentDecode true kv.2 = none ∨
        ∃ t, percentDecode true kv.2 = some t ∧ parseScalar p.scalar t = none) →
      parseOne p pairs = p.dflt) := by
  refine ⟨fun h => by simp [parseOne, h], fun kv hkv hbad => ?_⟩
  rcases hbad with hbad | ⟨t, ht, hps⟩
  · simp [parseOne, hkv, hbad]
  · simp [parseOne, hkv, ht, hps]

/-! ### Formatted queries carry no delimiters -/

/-- A byte of a formatted query after its `?`: safe, `&`, or `=`. -/
def queryByte (b : UInt8) : Bool := safeByte b || b == 38 || b == 61

private theorem mem_segs (s : QuerySchema) (vals : List QVal) :
    ∀ x ∈ segs s vals, ∀ b ∈ x, queryByte b = true := by
  induction s generalizing vals with
  | nil => cases vals <;> simp [segs]
  | cons p s ih =>
    cases vals with
    | nil => simp [segs]
    | cons v vs =>
      intro x hx b hb
      unfold segs at hx
      split at hx
      · rename_i y hy
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · unfold segOf at hy
          split at hy
          · simp at hy
          · simp only [Option.some.injEq] at hy
            subst hy
            simp only [List.mem_append, List.mem_cons] at hb
            rcases hb with hb | hb | hb
            · simp [queryByte, mem_percentEncode hb]
            · subst hb; rfl
            · simp [queryByte, mem_percentEncode hb]
        · exact ih vs x hx b hb
      · exact ih vs x hx b hb

private theorem mem_joinAmp (xs : List Bytes) (b : UInt8) (hb : b ∈ joinAmp xs) :
    b = 38 ∨ ∃ x ∈ xs, b ∈ x := by
  induction xs with
  | nil => simp [joinAmp] at hb
  | cons x xs ih =>
    cases xs with
    | nil => exact Or.inr ⟨x, by simp, by simpa [joinAmp] using hb⟩
    | cons y ys =>
      simp only [joinAmp, List.mem_append, List.mem_cons] at hb
      rcases hb with hb | hb | hb
      · exact Or.inr ⟨x, by simp, hb⟩
      · exact Or.inl hb
      · rcases ih (by simpa [joinAmp] using hb) with h | ⟨z, hz, hbz⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hbz⟩

/-- A formatted query is empty, or `?` followed by `&`-joined `key=value`
segments of unreserved bytes and `%XX` escapes: it never carries `#`, a
second `?`, `/`, `\`, a space, or a C0 or DEL control byte. -/
theorem format_query_no_injection (s : QuerySchema) (vals : List QVal) :
    formatQuery s vals = [] ∨
    ∃ rest, formatQuery s vals = 63 :: rest ∧
      ∀ b ∈ rest, queryByte b = true ∧ b ≠ 35 ∧ b ≠ 63 ∧ b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 32 ∧
        b.toNat ≥ 0x20 ∧ b.toNat ≠ 0x7f := by
  unfold formatQuery
  cases hseg : segs s vals with
  | nil => exact Or.inl rfl
  | cons y ys =>
    refine Or.inr ⟨joinAmp (y :: ys), rfl, fun b hb => ?_⟩
    have hq : queryByte b = true := by
      rcases mem_joinAmp _ b hb with h | ⟨x, hx, hbx⟩
      · subst h; rfl
      · rw [← hseg] at hx
        exact mem_segs s vals x hx b hbx
    refine ⟨hq, ?_⟩
    simp only [queryByte, Bool.or_eq_true, beq_iff_eq] at hq
    rcases hq with (hq | hq) | hq
    · have := safeByte_not_delim b hq
      exact ⟨this.1, this.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1,
        this.2.2.2.2.2.2.2.2⟩
    · subst hq; decide
    · subst hq; decide

end QueryCodec
end Noon
