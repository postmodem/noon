import Noon.SafeUrl

/-
Properties of the `SafeUrl` model over all strings. The six exported theorems
in `Noon.SafeUrl`:

- `safeUrl_nonempty`
- `safeUrl_no_ctrl_or_space`
- `safeUrl_sound`
- `safeUrl_rejects_dangerous_schemes`
- `safeUrl_rejects_userinfo`
- `safeUrl_kind_separation`
-/
namespace Noon
namespace SafeUrl

/-- Every character in `cs` satisfies `c.toNat > 0x20 ∧ c.toNat ≠ 0x7f`. -/
def AllAllowed (cs : List Char) : Prop :=
  ∀ c ∈ cs, c.toNat > 0x20 ∧ c.toNat ≠ 0x7f

/-- A valid HTTP(S) authority (at least one character, none of `/`, `\`, `?`,
`#`, `@`) followed by the empty list or a tail starting with `/`, `?`, or `#`. -/
def ValidHttpRest (rest : List Char) : Prop :=
  ∃ auth tail,
    rest = auth ++ tail ∧
    auth ≠ [] ∧
    (∀ c ∈ auth, c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@') ∧
    (tail = [] ∨ ∃ d tail', tail = d :: tail' ∧ (d = '/' ∨ d = '?' ∨ d = '#'))

/-- Inductive grammatical specification of safe URLs matching Spec 0009 §1. -/
inductive SafeUrlSpec : List Char → UrlKind → Prop where
  | https {cs pre rest : List Char} {k : UrlKind} :
      cs = pre ++ rest →
      AllAllowed cs →
      pre.map asciiLower = "https://".toList →
      ValidHttpRest rest →
      SafeUrlSpec cs k
  | http {cs pre rest : List Char} {k : UrlKind} :
      cs = pre ++ rest →
      AllAllowed cs →
      pre.map asciiLower = "http://".toList →
      ValidHttpRest rest →
      SafeUrlSpec cs k
  | mailto {cs pre rest : List Char} :
      cs = pre ++ rest →
      AllAllowed cs →
      pre.map asciiLower = "mailto:".toList →
      rest ≠ [] →
      SafeUrlSpec cs .link
  | rootOnly {cs : List Char} :
      cs = ['/'] →
      SafeUrlSpec cs .image
  | rootPath {cs : List Char} {c : Char} {rest : List Char} :
      cs = '/' :: c :: rest →
      AllAllowed cs →
      c ≠ '/' →
      c ≠ '\\' →
      SafeUrlSpec cs .image

/-- ASCII-lowercased prefix relation: `s` begins with `pfx` up to ASCII case. -/
def hasPrefixCI (pfx : String) (s : String) : Prop :=
  ∃ rest, s.toList.map asciiLower = pfx.toList.map asciiLower ++ rest

/-- Dangerous schemes and protocol-relative prefixes rejected for all kinds. -/
def dangerousPrefixes : List String :=
  ["javascript:", "data:", "vbscript:", "file:", "blob:", "about:", "//", "/\\"]

private theorem asciiLower_toNat (c : Char) :
    (asciiLower c).toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  dsimp only [asciiLower]
  split
  · rename_i h
    have hv : (c.toNat + 32).isValidChar := by
      left
      omega
    simp only [Char.ofNat, hv, ↓reduceDIte]
    rfl
  · rfl

private theorem char_eq_of_toNat_eq {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  exact Char.ext (UInt32.toNat_inj.mp h)

private theorem asciiLower_eq_slash (c : Char) : asciiLower c = '/' ↔ c = '/' := by
  constructor
  · intro h
    have hnat := congrArg Char.toNat h
    rw [asciiLower_toNat] at hnat
    split at hnat
    · have : ('/').toNat = 47 := rfl
      omega
    · exact char_eq_of_toNat_eq hnat
  · intro h
    subst h
    rfl

private theorem asciiLower_eq_backslash (c : Char) : asciiLower c = '\\' ↔ c = '\\' := by
  constructor
  · intro h
    have hnat := congrArg Char.toNat h
    rw [asciiLower_toNat] at hnat
    split at hnat
    · have : ('\\').toNat = 92 := rfl
      omega
    · exact char_eq_of_toNat_eq hnat
  · intro h
    subst h
    rfl

private theorem stripPrefixLower_iff {ps cs rest : List Char} :
    stripPrefixLower ps cs = some rest ↔ ∃ pre, cs = pre ++ rest ∧ pre.map asciiLower = ps := by
  induction ps generalizing cs with
  | nil =>
    constructor
    · intro h
      simp [stripPrefixLower] at h
      exact ⟨[], by simp [h], rfl⟩
    · rintro ⟨pre, hcs, hmap⟩
      cases pre with
      | nil => simp [stripPrefixLower, hcs]
      | cons _ _ => simp at hmap
  | cons p ps ih =>
    constructor
    · intro h
      cases cs with
      | nil => simp [stripPrefixLower] at h
      | cons c cs' =>
        simp only [stripPrefixLower] at h
        split at h
        · rename_i heq
          have ⟨pre', hcs', hmap'⟩ := ih.mp h
          refine ⟨c :: pre', by simp [hcs'], ?_⟩
          simp [beq_iff_eq.mp heq, hmap']
        · cases h
    · rintro ⟨pre, hcs, hmap⟩
      cases pre with
      | nil => simp at hmap
      | cons c pre' =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        obtain ⟨hc, hmap'⟩ := hmap
        subst hcs
        simp only [List.cons_append, stripPrefixLower, hc, beq_self_eq_true, ite_true]
        exact ih.mpr ⟨pre', rfl, hmap'⟩

private theorem stripPrefixLower_none_of_map_ne {ps cs : List Char}
    (h : ∀ rest, cs.map asciiLower ≠ ps ++ rest) :
    stripPrefixLower ps cs = none := by
  cases hres : stripPrefixLower ps cs with
  | none => rfl
  | some rest =>
    exfalso
    obtain ⟨pre, hcs, hmap⟩ := stripPrefixLower_iff.mp hres
    have := h (rest.map asciiLower)
    rw [hcs, List.map_append, hmap] at this
    exact this rfl

private theorem checkAuthority_true_iff (rest : List Char) :
    checkAuthority rest true = true ↔
      ∃ auth tail,
        rest = auth ++ tail ∧
        (∀ c ∈ auth, c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@') ∧
        (tail = [] ∨ ∃ d tail', tail = d :: tail' ∧ (d = '/' ∨ d = '?' ∨ d = '#')) := by
  induction rest with
  | nil =>
    constructor
    · intro _
      exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
    · intro _
      rfl
  | cons c cs ih =>
    constructor
    · intro h
      simp only [checkAuthority] at h
      split at h
      · rename_i hend
        simp only [isAuthEnd, Bool.or_eq_true, beq_iff_eq] at hend
        refine ⟨[], c :: cs, rfl, by simp, Or.inr ⟨c, cs, rfl, ?_⟩⟩
        rcases hend with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · split at h
        · cases h
        · rename_i hnotend hnotforb
          obtain ⟨auth, tail, hcs, hauth, htail⟩ := ih.mp h
          have hc : c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' := by
            simp only [isAuthForbidden, Bool.or_eq_true, beq_iff_eq, not_or] at hnotforb
            exact ⟨hnotforb.1.1.1.1, hnotforb.1.1.1.2, hnotforb.1.1.2, hnotforb.1.2, hnotforb.2⟩
          refine ⟨c :: auth, tail, by simp [hcs], ?_, htail⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc
          · exact hauth x hx'
    · rintro ⟨auth, tail, heq, hauth, htail⟩
      cases auth with
      | nil =>
        simp only [List.nil_append] at heq
        rcases htail with rfl | ⟨d, tail', rfl, hd⟩
        · cases heq
        · simp only [List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hend : isAuthEnd c = true := by
            rcases hd with rfl | rfl | rfl <;> rfl
          simp [checkAuthority, hend]
      | cons a auth' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have ha := hauth c (List.mem_cons_self ..)
        have hnotend : isAuthEnd c = false := by
          simp only [isAuthEnd, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨ha.1, ha.2.2.1⟩, ha.2.2.2.1⟩
        have hnotforb : isAuthForbidden c = false := by
          simp only [isAuthForbidden, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨⟨⟨ha.1, ha.2.1⟩, ha.2.2.1⟩, ha.2.2.2.1⟩, ha.2.2.2.2⟩
        simp only [checkAuthority, hnotend, hnotforb, Bool.false_eq_true, ↓reduceIte]
        exact ih.mpr ⟨auth', tail, rfl, fun x hx => hauth x (List.mem_cons_of_mem c hx), htail⟩

private theorem checkAuthority_false_iff (rest : List Char) :
    checkAuthority rest false = true ↔ ValidHttpRest rest := by
  cases rest with
  | nil =>
    constructor
    · intro h; simp [checkAuthority] at h
    · rintro ⟨auth, tail, heq, hne, _, _⟩
      cases auth with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at heq
  | cons c cs =>
    constructor
    · intro h
      simp only [checkAuthority] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hnotend hnotforb
          obtain ⟨auth, tail, hcs, hauth, htail⟩ := (checkAuthority_true_iff cs).mp h
          have hc : c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' := by
            simp only [isAuthForbidden, Bool.or_eq_true, beq_iff_eq, not_or] at hnotforb
            exact ⟨hnotforb.1.1.1.1, hnotforb.1.1.1.2, hnotforb.1.1.2, hnotforb.1.2, hnotforb.2⟩
          refine ⟨c :: auth, tail, by simp [hcs], List.cons_ne_nil _ _, ?_, htail⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc
          · exact hauth x hx'
    · rintro ⟨auth, tail, heq, hne, hauth, htail⟩
      cases auth with
      | nil => exact absurd rfl hne
      | cons a auth' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have ha := hauth c (List.mem_cons_self ..)
        have hnotend : isAuthEnd c = false := by
          simp only [isAuthEnd, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨ha.1, ha.2.2.1⟩, ha.2.2.2.1⟩
        have hnotforb : isAuthForbidden c = false := by
          simp only [isAuthForbidden, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨⟨⟨ha.1, ha.2.1⟩, ha.2.2.1⟩, ha.2.2.2.1⟩, ha.2.2.2.2⟩
        simp only [checkAuthority, hnotend, hnotforb, Bool.false_eq_true, ↓reduceIte]
        exact (checkAuthority_true_iff (auth' ++ tail)).mpr
          ⟨auth', tail, rfl, fun x hx => hauth x (List.mem_cons_of_mem c hx), htail⟩

private theorem allAllowed_iff_all (cs : List Char) :
    cs.all allowedChar = true ↔ AllAllowed cs := by
  simp [AllAllowed, allowedChar]

/-- Accepted URLs are non-empty. -/
theorem safeUrl_nonempty (s : String) (k : UrlKind) (h : safeUrl s k = true) :
    s ≠ "" := by
  intro hs
  subst hs
  simp [safeUrl, safeUrlChars] at h

/-- Every character in an accepted URL satisfies `c.toNat > 0x20 ∧ c.toNat ≠ 0x7f`. -/
theorem safeUrl_no_ctrl_or_space (s : String) (k : UrlKind) (h : safeUrl s k = true) :
    ∀ c ∈ s.toList, c.toNat > 0x20 ∧ c.toNat ≠ 0x7f := by
  unfold safeUrl safeUrlChars at h
  split at h
  · simp at h
  · rename_i hcond
    have hall : s.toList.all allowedChar = true := by
      cases hc : s.toList.all allowedChar <;> simp_all
    exact (allAllowed_iff_all s.toList).mp hall

/-- Exact equivalence between `safeUrl s k = true` and the inductive
grammatical specification `SafeUrlSpec s.toList k`. -/
theorem safeUrl_sound (s : String) (k : UrlKind) :
    safeUrl s k = true ↔ SafeUrlSpec s.toList k := by
  unfold safeUrl
  generalize s.toList = cs
  constructor
  · intro h
    unfold safeUrlChars at h
    split at h
    · simp at h
    · rename_i hcond
      have hall : AllAllowed cs := by
        apply (allAllowed_iff_all cs).mp
        cases hc : cs.all allowedChar <;> simp_all
      cases h1 : stripPrefixLower "https://".toList cs with
      | some rest =>
        rw [h1] at h
        obtain ⟨pre, hcs, hpre⟩ := stripPrefixLower_iff.mp h1
        exact SafeUrlSpec.https hcs hall hpre ((checkAuthority_false_iff rest).mp h)
      | none =>
        rw [h1] at h
        cases h2 : stripPrefixLower "http://".toList cs with
        | some rest =>
          rw [h2] at h
          obtain ⟨pre, hcs, hpre⟩ := stripPrefixLower_iff.mp h2
          exact SafeUrlSpec.http hcs hall hpre ((checkAuthority_false_iff rest).mp h)
        | none =>
          rw [h2] at h
          cases k with
          | link =>
            dsimp only at h
            cases h3 : stripPrefixLower "mailto:".toList cs with
            | none =>
              rw [h3] at h
              cases h
            | some rest =>
              rw [h3] at h
              cases rest with
              | nil => cases h
              | cons c rs =>
                obtain ⟨pre, hcs, hpre⟩ := stripPrefixLower_iff.mp h3
                exact SafeUrlSpec.mailto hcs hall hpre (List.cons_ne_nil c rs)
          | image =>
            cases cs with
            | nil => cases h
            | cons c1 tail1 =>
              by_cases hc1 : c1 = '/'
              · subst hc1
                cases tail1 with
                | nil => exact SafeUrlSpec.rootOnly rfl
                | cons c2 tail2 =>
                  simp only [Bool.and_eq_true, bne_iff_ne] at h
                  exact SafeUrlSpec.rootPath rfl hall h.1 h.2
              · simp [hc1] at h
  · intro hspec
    cases hspec with
    | https hcs hall hpre hrest =>
      rename_i pre rest
      subst hcs
      have hne : (pre ++ rest).isEmpty = false := by
        cases pre with
        | nil => simp at hpre
        | cons _ _ => rfl
      have hallb : (pre ++ rest).all allowedChar = true := (allAllowed_iff_all _).mpr hall
      have hstrip : stripPrefixLower "https://".toList (pre ++ rest) = some rest :=
        stripPrefixLower_iff.mpr ⟨pre, rfl, hpre⟩
      unfold safeUrlChars
      rw [hne, hallb, hstrip]
      exact (checkAuthority_false_iff rest).mpr hrest
    | http hcs hall hpre hrest =>
      rename_i pre rest
      subst hcs
      have hne : (pre ++ rest).isEmpty = false := by
        cases pre with
        | nil => simp at hpre
        | cons _ _ => rfl
      have hallb : (pre ++ rest).all allowedChar = true := (allAllowed_iff_all _).mpr hall
      have hnohttps : stripPrefixLower "https://".toList (pre ++ rest) = none := by
        apply stripPrefixLower_none_of_map_ne
        intro r hr
        rw [List.map_append, hpre] at hr
        simp at hr
      have hstrip : stripPrefixLower "http://".toList (pre ++ rest) = some rest :=
        stripPrefixLower_iff.mpr ⟨pre, rfl, hpre⟩
      unfold safeUrlChars
      rw [hne, hallb, hnohttps, hstrip]
      exact (checkAuthority_false_iff rest).mpr hrest
    | mailto hcs hall hpre hrest =>
      rename_i pre rest
      subst hcs
      have hne : (pre ++ rest).isEmpty = false := by
        cases pre with
        | nil => simp at hpre
        | cons _ _ => rfl
      have hallb : (pre ++ rest).all allowedChar = true := (allAllowed_iff_all _).mpr hall
      have hnohttps : stripPrefixLower "https://".toList (pre ++ rest) = none := by
        apply stripPrefixLower_none_of_map_ne
        intro r hr
        rw [List.map_append, hpre] at hr
        simp at hr
      have hnohttp : stripPrefixLower "http://".toList (pre ++ rest) = none := by
        apply stripPrefixLower_none_of_map_ne
        intro r hr
        rw [List.map_append, hpre] at hr
        simp at hr
      have hstrip : stripPrefixLower "mailto:".toList (pre ++ rest) = some rest :=
        stripPrefixLower_iff.mpr ⟨pre, rfl, hpre⟩
      cases rest with
      | nil => exact absurd rfl hrest
      | cons c rs =>
        unfold safeUrlChars
        rw [hne, hallb, hnohttps, hnohttp, hstrip]
        rfl
    | rootOnly hcs =>
      subst hcs
      decide
    | rootPath hcs hall hns hnb =>
      rename_i c rest
      subst hcs
      have hallb : ('/' :: c :: rest).all allowedChar = true := (allAllowed_iff_all _).mpr hall
      have hnohttps : stripPrefixLower "https://".toList ('/' :: c :: rest) = none := by
        simp [stripPrefixLower, asciiLower]
      have hnohttp : stripPrefixLower "http://".toList ('/' :: c :: rest) = none := by
        simp [stripPrefixLower, asciiLower]
      unfold safeUrlChars
      rw [hallb, hnohttps, hnohttp]
      simp [hns, hnb]

/-- Any string whose ASCII-lowercased prefix is `"javascript:"`, `"data:"`,
`"vbscript:"`, `"file:"`, `"blob:"`, `"about:"`, `"//"`, or `"/\\"` returns
`false` for all URL kinds. -/
theorem safeUrl_rejects_dangerous_schemes (s : String) (k : UrlKind) (pfx : String)
    (hp : pfx ∈ dangerousPrefixes)
    (hpre : hasPrefixCI pfx s) :
    safeUrl s k = false := by
  cases h : safeUrl s k with
  | false => rfl
  | true =>
    exfalso
    have hspec := (safeUrl_sound s k).mp h
    obtain ⟨tail, hmap⟩ := hpre
    simp only [dangerousPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hspec with
    | https hcs _ hscheme _ =>
      rw [hcs, List.map_append, hscheme] at hmap
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [asciiLower] at hmap
    | http hcs _ hscheme _ =>
      rw [hcs, List.map_append, hscheme] at hmap
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [asciiLower] at hmap
    | mailto hcs _ hscheme _ =>
      rw [hcs, List.map_append, hscheme] at hmap
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [asciiLower] at hmap
    | rootOnly hcs =>
      rw [hcs] at hmap
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [asciiLower] at hmap
    | rootPath hcs _ hns hnb =>
      rename_i c _ _
      rw [hcs] at hmap
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [asciiLower] at hmap
      · simp [asciiLower] at hmap
      · simp [asciiLower] at hmap
      · simp [asciiLower] at hmap
      · simp [asciiLower] at hmap
      · simp [asciiLower] at hmap
      · simp [asciiLower] at hmap
        exact hns ((asciiLower_eq_slash c).mp hmap.1)
      · simp [asciiLower] at hmap
        exact hnb ((asciiLower_eq_backslash c).mp hmap.1)

private theorem mem_prefix_of_no_end {auth tail auth' tail' : List Char}
    (heq : auth ++ tail = auth' ++ tail')
    (hnoend : ∀ c ∈ auth, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#')
    (htail' : tail' = [] ∨ ∃ d t', tail' = d :: t' ∧ (d = '/' ∨ d = '?' ∨ d = '#')) :
    ∀ c ∈ auth, c ∈ auth' := by
  induction auth generalizing auth' with
  | nil => intro c hc; cases hc
  | cons a as ih =>
    cases auth' with
    | nil =>
      simp only [List.nil_append] at heq
      rcases htail' with rfl | ⟨d, t', rfl, hd⟩
      · cases heq
      · simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, _⟩ := heq
        have ha := hnoend a (List.mem_cons_self ..)
        rcases hd with rfl | rfl | rfl
        · exact absurd rfl ha.1
        · exact absurd rfl ha.2.1
        · exact absurd rfl ha.2.2
    | cons a' as' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hrest⟩ := heq
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a
          (ih hrest (fun x hx => hnoend x (List.mem_cons_of_mem a hx)) c hc')

/-- Any `http://` or `https://` URL whose authority contains `@` returns
`false`. -/
theorem safeUrl_rejects_userinfo (s : String) (k : UrlKind) (pre auth tail : List Char)
    (hs : s.toList = pre ++ auth ++ tail)
    (hscheme : pre.map asciiLower = "http://".toList ∨ pre.map asciiLower = "https://".toList)
    (hnoend : ∀ c ∈ auth, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#')
    (hat : '@' ∈ auth) :
    safeUrl s k = false := by
  cases h : safeUrl s k with
  | false => rfl
  | true =>
    exfalso
    have hspec := (safeUrl_sound s k).mp h
    rw [hs, List.append_assoc] at hspec
    cases hspec with
    | https hcs _ hpre' hrest' =>
      rename_i pre' rest' _
      have hmap := congrArg (List.map asciiLower) hcs
      rw [List.map_append, List.map_append, List.map_append, hpre'] at hmap
      rcases hscheme with hhttp | hhttps
      · rw [hhttp] at hmap
        simp at hmap
      · rw [hhttps] at hmap
        have hlen : pre.length = pre'.length := by
          have h1 := congrArg List.length hpre'
          have h2 := congrArg List.length hhttps
          simp at h1 h2
          omega
        have hrest_eq : auth ++ tail = rest' := (List.append_inj hcs hlen).2
        obtain ⟨auth', tail', hsplit, _, hauth', htail'⟩ := hrest'
        rw [← hrest_eq] at hsplit
        have hat' : '@' ∈ auth' := mem_prefix_of_no_end hsplit hnoend htail' '@' hat
        exact (hauth' '@' hat').2.2.2.2 rfl
    | http hcs _ hpre' hrest' =>
      rename_i pre' rest' _
      have hmap := congrArg (List.map asciiLower) hcs
      rw [List.map_append, List.map_append, List.map_append, hpre'] at hmap
      rcases hscheme with hhttp | hhttps
      · rw [hhttp] at hmap
        have hlen : pre.length = pre'.length := by
          have h1 := congrArg List.length hpre'
          have h2 := congrArg List.length hhttp
          simp at h1 h2
          omega
        have hrest_eq : auth ++ tail = rest' := (List.append_inj hcs hlen).2
        obtain ⟨auth', tail', hsplit, _, hauth', htail'⟩ := hrest'
        rw [← hrest_eq] at hsplit
        have hat' : '@' ∈ auth' := mem_prefix_of_no_end hsplit hnoend htail' '@' hat
        exact (hauth' '@' hat').2.2.2.2 rfl
      · rw [hhttps] at hmap
        simp at hmap
    | mailto hcs _ hpre' _ =>
      have hmap := congrArg (List.map asciiLower) hcs
      rw [List.map_append, List.map_append, List.map_append, hpre'] at hmap
      rcases hscheme with hhttp | hhttps
      · rw [hhttp] at hmap; simp at hmap
      · rw [hhttps] at hmap; simp at hmap
    | rootOnly hcs =>
      have hmap := congrArg (List.map asciiLower) hcs
      rw [List.map_append] at hmap
      rcases hscheme with hhttp | hhttps
      · rw [hhttp] at hmap; simp [asciiLower] at hmap
      · rw [hhttps] at hmap; simp [asciiLower] at hmap
    | rootPath hcs _ _ _ =>
      have hmap := congrArg (List.map asciiLower) hcs
      rw [List.map_append] at hmap
      rcases hscheme with hhttp | hhttps
      · rw [hhttp] at hmap; simp [asciiLower] at hmap
      · rw [hhttps] at hmap; simp [asciiLower] at hmap

/-- `safeUrl s .image = true` never accepts an ASCII-lowercased `"mailto:"`
prefix, and `safeUrl s .link = true` never accepts a `"/"` prefix. -/
theorem safeUrl_kind_separation (s : String) :
    (hasPrefixCI "mailto:" s → safeUrl s .image = false) ∧
    (hasPrefixCI "/" s → safeUrl s .link = false) := by
  constructor
  · intro ⟨tail, hmap⟩
    cases h : safeUrl s .image with
    | false => rfl
    | true =>
      exfalso
      have hspec := (safeUrl_sound s .image).mp h
      cases hspec with
      | https hcs _ hpre _ =>
        rw [hcs, List.map_append, hpre] at hmap
        simp [asciiLower] at hmap
      | http hcs _ hpre _ =>
        rw [hcs, List.map_append, hpre] at hmap
        simp [asciiLower] at hmap
      | rootOnly hcs =>
        rw [hcs] at hmap
        simp [asciiLower] at hmap
      | rootPath hcs _ _ _ =>
        rw [hcs] at hmap
        simp [asciiLower] at hmap
  · intro ⟨tail, hmap⟩
    cases h : safeUrl s .link with
    | false => rfl
    | true =>
      exfalso
      have hspec := (safeUrl_sound s .link).mp h
      cases hspec with
      | https hcs _ hpre _ =>
        rw [hcs, List.map_append, hpre] at hmap
        simp [asciiLower] at hmap
      | http hcs _ hpre _ =>
        rw [hcs, List.map_append, hpre] at hmap
        simp [asciiLower] at hmap
      | mailto hcs _ hpre _ =>
        rw [hcs, List.map_append, hpre] at hmap
        simp [asciiLower] at hmap

end SafeUrl
end Noon
