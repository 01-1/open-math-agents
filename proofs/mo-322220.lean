import OMAStatements.S_mo_322220

open OMA.S_mo_322220

private lemma alpha_append (θ : ℝ) (L K : List (Fin 2)) :
    alpha θ (L ++ K) = alpha θ L + alpha θ K := by
  simp [alpha, List.map_append, List.sum_append]

private lemma alpha_mono_prefix {θ : ℝ} (hθ0 : 0 ≤ θ) {L₁ L₂ : List (Fin 2)} (h : L₁ <+: L₂) :
    alpha θ L₁ ≤ alpha θ L₂ := by
  obtain ⟨K, rfl⟩ := h
  rw [alpha_append]
  have hK : 0 ≤ alpha θ K := by
    refine List.sum_nonneg ?_
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    split_ifs <;> linarith
  linarith

private lemma alpha_ge_len_mul {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (L : List (Fin 2)) :
    (L.length : ℝ) * θ ≤ alpha θ L := by
  induction L with
  | nil => simp [alpha]
  | cons a t ih =>
    simp only [alpha, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : θ ≤ if a = 0 then θ else 1 := by split_ifs <;> linarith
    have ih' : (t.length : ℝ) * θ ≤ alpha θ t := ih
    simp only [alpha] at ih'
    linarith

private lemma prob_append (p₀ : ℝ) (L K : List (Fin 2)) :
    prob p₀ (L ++ K) = prob p₀ L * prob p₀ K := by
  simp [prob, List.map_append, List.prod_append]

private lemma prob_nonneg {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (L : List (Fin 2)) :
    0 ≤ prob p₀ L := by
  refine List.prod_nonneg ?_
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  split_ifs <;> linarith

private noncomputable def words : ℕ → Finset (List (Fin 2))
  | 0 => {[]}
  | n + 1 =>
    ((words n).image (· ++ [0])).disjUnion ((words n).image (· ++ [1])) (by
      rw [Finset.disjoint_left]
      intro L h0 h1
      rw [Finset.mem_image] at h0 h1
      obtain ⟨L₀, _, rfl⟩ := h0
      obtain ⟨L₁, _, hL⟩ := h1
      have hlast := congrArg List.getLast? hL
      simp at hlast)

private lemma mem_words_iff (n : ℕ) (L : List (Fin 2)) : L ∈ words n ↔ L.length = n := by
  induction n generalizing L with
  | zero => simp [words]
  | succ n ih =>
    rw [words, Finset.mem_disjUnion, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨L', hL', rfl⟩ | ⟨L', hL', rfl⟩) <;> simp [(ih L').mp hL']
    · intro hlen
      have hne : L ≠ [] := by intro h; simp [h] at hlen
      have hdrop : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hdlen : L.dropLast.length = n := by simp [List.length_dropLast, hlen]
      have h01 : L.getLast hne = 0 ∨ L.getLast hne = 1 := by omega
      rcases h01 with hlast | hlast
      · left
        refine ⟨L.dropLast, (ih _).mpr hdlen, ?_⟩
        rw [← hlast]; exact hdrop.symm
      · right
        refine ⟨L.dropLast, (ih _).mpr hdlen, ?_⟩
        rw [← hlast]; exact hdrop.symm

private lemma sum_words_prob (p₀ : ℝ) (n : ℕ) : ∑ L ∈ words n, prob p₀ L = 1 := by
  induction n with
  | zero => simp [words, prob]
  | succ n ih =>
    rw [words, Finset.sum_disjUnion]
    have inj0 : Function.Injective (fun L : List (Fin 2) => L ++ [0]) :=
      fun _ _ h => List.append_cancel_right h
    have inj1 : Function.Injective (fun L : List (Fin 2) => L ++ [1]) :=
      fun _ _ h => List.append_cancel_right h
    rw [Finset.sum_image (fun _ _ _ _ h => inj0 h), Finset.sum_image (fun _ _ _ _ h => inj1 h)]
    have hp0' : prob p₀ [0] = p₀ := by simp [prob]
    have hp1' : prob p₀ [1] = 1 - p₀ := by
      have hne0 : (1 : Fin 2) ≠ 0 := by decide
      simp [prob, hne0]
    have h0 : ∑ L ∈ words n, prob p₀ (L ++ [0]) = p₀ * ∑ L ∈ words n, prob p₀ L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [prob_append, hp0', mul_comm]
    have h1 : ∑ L ∈ words n, prob p₀ (L ++ [1]) = (1 - p₀) * ∑ L ∈ words n, prob p₀ L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [prob_append, hp1', mul_comm]
    rw [h0, h1, ih]
    ring

private lemma prefix_filter_sum {p₀ : ℝ} (L : List (Fin 2)) (N : ℕ) (hLN : L.length ≤ N) :
    ∑ W ∈ (words N).filter (fun W => L <+: W), prob p₀ W = prob p₀ L := by
  have heq : (words N).filter (fun W => L <+: W) = (words (N - L.length)).image (L ++ ·) := by
    ext W
    simp only [Finset.mem_filter, mem_words_iff, Finset.mem_image]
    constructor
    · rintro ⟨hW, K, rfl⟩
      refine ⟨K, ?_, rfl⟩
      simp only [List.length_append] at hW
      omega
    · rintro ⟨K, hK, rfl⟩
      refine ⟨?_, K, rfl⟩
      simp only [List.length_append, hK]
      omega
  rw [heq, Finset.sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
  have hmul : ∑ K ∈ words (N - L.length), prob p₀ (L ++ K) =
      prob p₀ L * ∑ K ∈ words (N - L.length), prob p₀ K := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ => prob_append p₀ L K
  rw [hmul, sum_words_prob, mul_one]

private lemma sum_prefix_free_le_one {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (A : Finset (List (Fin 2))) (hpf : ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ <+: L₂ → L₁ = L₂) :
    ∑ L ∈ A, prob p₀ L ≤ 1 := by
  let N := A.sup List.length
  have hlen : ∀ L ∈ A, L.length ≤ N := fun L hL => Finset.le_sup (f := List.length) hL
  have hrewrite : ∑ L ∈ A, prob p₀ L =
      ∑ L ∈ A, ∑ W ∈ (words N).filter (fun W => L <+: W), prob p₀ W :=
    Finset.sum_congr rfl fun L hL => (prefix_filter_sum L N (hlen L hL)).symm
  rw [hrewrite, ← Finset.sum_biUnion]
  · calc ∑ W ∈ A.biUnion (fun L => (words N).filter (fun W => L <+: W)), prob p₀ W
        ≤ ∑ W ∈ words N, prob p₀ W := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun W _ _ => prob_nonneg hp0 hp1 W)
          intro W hW
          rw [Finset.mem_biUnion] at hW
          obtain ⟨L, _, hWL⟩ := hW
          exact (Finset.mem_filter.mp hWL).1
      _ = 1 := sum_words_prob p₀ N
  · intro L₁ h₁ L₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro W hW₁ hW₂
    have hp₁ : L₁ <+: W := (Finset.mem_filter.mp hW₁).2
    have hp₂ : L₂ <+: W := (Finset.mem_filter.mp hW₂).2
    obtain ⟨K₁, rfl⟩ := hp₁
    obtain ⟨K₂, hK⟩ := hp₂
    rcases List.append_eq_append_iff.mp hK with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
    · exact hne (hpf L₂ h₂ L₁ h₁ ⟨c, hc.symm⟩).symm
    · exact hne (hpf L₁ h₁ L₂ h₂ ⟨c, hc.symm⟩)

private lemma T_prefix_free {θ R : ℝ} (hθ0 : 0 ≤ θ)
    {L₁ L₂ : List (Fin 2)} (h₁ : L₁ ∈ T θ R) (h₂ : L₂ ∈ T θ R) (hp : L₁ <+: L₂) :
    L₁ = L₂ := by
  obtain ⟨K, rfl⟩ := hp
  by_contra hne
  have hK : K ≠ [] := fun h => hne (by simp [h])
  have hdrop : L₁ <+: (L₁ ++ K).dropLast := by
    rw [List.dropLast_append_of_ne_nil hK]
    exact List.prefix_append _ _
  have hle : R ≤ alpha θ (L₁ ++ K).dropLast :=
    le_trans h₁.2.1 (alpha_mono_prefix hθ0 hdrop)
  linarith [h₂.2.2]

private lemma exists_prefix_in_T {θ R : ℝ} (hR : 0 < R) (_hθ0 : 0 ≤ θ)
    (W : List (Fin 2)) (hW : R ≤ alpha θ W) :
    ∃ L ∈ T θ R, L <+: W := by
  induction W using List.reverseRecOn with
  | nil =>
    simp [alpha] at hW
    linarith
  | append_singleton W a ih =>
    by_cases hW' : R ≤ alpha θ W
    · obtain ⟨L, hLT, hLW⟩ := ih hW'
      exact ⟨L, hLT, hLW.trans (List.prefix_append W [a])⟩
    · push Not at hW'
      refine ⟨W ++ [a], ?_, List.prefix_refl _⟩
      refine ⟨by simp, hW, ?_⟩
      simpa using hW'

private lemma T_finite_and_sum {θ p₀ R : ℝ} (hR : 1 ≤ R)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (_hp0 : 0 ≤ p₀) (_hp1 : p₀ ≤ 1) :
    ∃ F : Finset (List (Fin 2)),
      (∀ L, L ∈ F ↔ L ∈ T θ R) ∧ ∑ L ∈ F, prob p₀ L = 1 := by
  classical
  let N := Nat.ceil (R / θ) + 2
  let F := (Finset.range N).biUnion (fun m => (words m).filter (fun L => L ∈ T θ R))
  have hmem : ∀ L, L ∈ F ↔ L ∈ T θ R := fun L => by
    simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_words_iff]
    constructor
    · rintro ⟨m, _, _, hT⟩
      exact hT
    · intro hT
      refine ⟨L.length, ?_, rfl, hT⟩
      have hlen : ((L.length - 1 : ℕ) : ℝ) * θ ≤ alpha θ L.dropLast := by
        simpa [List.length_dropLast] using alpha_ge_len_mul hθ0.le hθ1 L.dropLast
      have hlt : ((L.length - 1 : ℕ) : ℝ) * θ < R := lt_of_le_of_lt hlen hT.2.2
      have hdiv : ((L.length - 1 : ℕ) : ℝ) < R / θ := (lt_div_iff₀ hθ0).mpr hlt
      have hceil : L.length - 1 < Nat.ceil (R / θ) + 1 := by
        have := Nat.lt_ceil.mpr hdiv
        omega
      omega
  have hN_ge : R ≤ (N : ℝ) * θ := by
    have hceil : R / θ ≤ (Nat.ceil (R / θ) : ℝ) := Nat.le_ceil _
    have hmul : R ≤ (Nat.ceil (R / θ) : ℝ) * θ := (div_le_iff₀ hθ0).mp hceil
    have hN' : (Nat.ceil (R / θ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (R / θ) ≤ N)
    exact le_trans hmul (mul_le_mul_of_nonneg_right hN' hθ0.le)
  have hF_len : ∀ L ∈ F, L.length ≤ N := fun L hL => by
    have h := (Finset.mem_biUnion.mp hL)
    obtain ⟨m, hm, hmL⟩ := h
    have hm' : m < N := Finset.mem_range.mp hm
    have hLm : L.length = m := (mem_words_iff m L).mp (Finset.mem_filter.mp hmL).1
    omega
  have hbiU : F.biUnion (fun L => (words N).filter (fun W => L <+: W)) = words N := by
    ext W
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_words_iff]
    constructor
    · rintro ⟨L, _, hW, _⟩
      exact hW
    · intro hW
      have hαW : R ≤ alpha θ W := le_trans hN_ge (by
        simpa [hW] using alpha_ge_len_mul hθ0.le hθ1 W)
      obtain ⟨L, hLT, hLW⟩ := exists_prefix_in_T (by linarith) hθ0.le W hαW
      exact ⟨L, (hmem L).mpr hLT, hW, hLW⟩
  have hsum : ∑ L ∈ F, prob p₀ L = 1 := by
    have hrewrite : ∑ L ∈ F, prob p₀ L =
        ∑ L ∈ F, ∑ W ∈ (words N).filter (fun W => L <+: W), prob p₀ W :=
      Finset.sum_congr rfl fun L hL => (prefix_filter_sum L N (hF_len L hL)).symm
    rw [hrewrite, ← Finset.sum_biUnion]
    · rw [hbiU, sum_words_prob]
    · intro L₁ h₁ L₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro W hW₁ hW₂
      have hp₁ : L₁ <+: W := (Finset.mem_filter.mp hW₁).2
      have hp₂ : L₂ <+: W := (Finset.mem_filter.mp hW₂).2
      obtain ⟨K₁, rfl⟩ := hp₁
      obtain ⟨K₂, hK⟩ := hp₂
      rcases List.append_eq_append_iff.mp hK with ⟨c, hc, _⟩ | ⟨c, hc, _⟩
      · exact hne (T_prefix_free hθ0.le ((hmem L₂).mp h₂) ((hmem L₁).mp h₁) ⟨c, hc.symm⟩).symm
      · exact hne (T_prefix_free hθ0.le ((hmem L₁).mp h₁) ((hmem L₂).mp h₂) ⟨c, hc.symm⟩)
  exact ⟨F, hmem, hsum⟩

private noncomputable def firstExceed (θ R : ℝ) : List (Fin 2) → ℕ
  | [] => 0
  | a :: t => if R - 1 ≤ 0 then 0 else
      1 + firstExceed θ (R - (if a = 0 then θ else 1)) t

private lemma firstExceed_prefix {θ : ℝ} (hθ0 : 0 < θ) (R : ℝ) (L : List (Fin 2))
    (hL : R - 1 ≤ alpha θ L) :
    firstExceed θ R L ≤ L.length ∧
      R - 1 ≤ alpha θ (L.take (firstExceed θ R L)) ∧
      ∀ m < firstExceed θ R L, alpha θ (L.take m) < R - 1 := by
  induction L generalizing R with
  | nil =>
    simp only [alpha, List.map_nil, List.sum_nil] at hL
    have hR : R - 1 ≤ 0 := hL
    simp [firstExceed, hR, alpha]
  | cons a t ih =>
    by_cases h0 : R - 1 ≤ 0
    · simp [firstExceed, h0, alpha]
    · push Not at h0
      let w : ℝ := if a = 0 then θ else 1
      have hα : alpha θ (a :: t) = w + alpha θ t := by simp [alpha, w]
      have ht : (R - w) - 1 ≤ alpha θ t := by linarith
      obtain ⟨h1, h2, h3⟩ := ih (R - w) ht
      have hf : firstExceed θ R (a :: t) = 1 + firstExceed θ (R - w) t := by
        rw [firstExceed, if_neg (not_le.mpr h0)]
      rw [hf]
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [Nat.add_comm 1, List.take_succ_cons]
        have hα2 : alpha θ (a :: t.take (firstExceed θ (R - w) t)) =
            w + alpha θ (t.take (firstExceed θ (R - w) t)) := by simp [alpha, w]
        rw [hα2]
        linarith
      · intro m hm
        cases m with
        | zero =>
          simp only [List.take_zero, alpha, List.map_nil, List.sum_nil]
          exact h0
        | succ m =>
          rw [List.take_succ_cons]
          have hα2 : alpha θ (a :: t.take m) = w + alpha θ (t.take m) := by simp [alpha, w]
          rw [hα2]
          have := h3 m (by omega)
          linarith

private lemma firstExceed_eq_of_prefix {θ : ℝ} (hθ0 : 0 < θ) (R : ℝ)
    {L₁ L₂ : List (Fin 2)} (hL₁ : R - 1 ≤ alpha θ L₁) (hp : L₁ <+: L₂) :
    firstExceed θ R L₁ = firstExceed θ R L₂ := by
  have hL₂ : R - 1 ≤ alpha θ L₂ := le_trans hL₁ (alpha_mono_prefix hθ0.le hp)
  obtain ⟨h1₁, h2₁, h3₁⟩ := firstExceed_prefix hθ0 R L₁ hL₁
  obtain ⟨h1₂, h2₂, h3₂⟩ := firstExceed_prefix hθ0 R L₂ hL₂
  obtain ⟨K, rfl⟩ := hp
  have htake : ∀ m ≤ L₁.length, (L₁ ++ K).take m = L₁.take m := fun m hm =>
    List.take_append_of_le_length hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := h3₂ (firstExceed θ R L₁) hlt
    rw [htake _ h1₁] at hlt'
    linarith
  · have htake2 : (L₁ ++ K).take (firstExceed θ R (L₁ ++ K)) =
        L₁.take (firstExceed θ R (L₁ ++ K)) := htake _ (by omega)
    rw [htake2] at h2₂
    have := h3₁ (firstExceed θ R (L₁ ++ K)) hgt
    linarith

private lemma sum_T1_bound {θ p₀ R : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (h100 : 1 < 100 * θ) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (F : Finset (List (Fin 2))) (hF : ∀ L, L ∈ F ↔ L ∈ T θ R) :
    ∑ L ∈ F.filter (fun L => L.getLast? = some 1), prob p₀ L ≤ 100 * (1 - p₀) := by
  let F1 := F.filter (fun L => L.getLast? = some 1)
  let Jset := F1.image List.dropLast
  have hmap_eq : ∑ L ∈ F1, prob p₀ L = (1 - p₀) * ∑ J ∈ Jset, prob p₀ J := by
    have hinj : ∀ L₁ ∈ F1, ∀ L₂ ∈ F1, L₁.dropLast = L₂.dropLast → L₁ = L₂ := by
      intro L₁ h₁ L₂ h₂ heq
      have hne₁ : L₁ ≠ [] := ((hF L₁).mp (Finset.mem_filter.mp h₁).1).1
      have hne₂ : L₂ ≠ [] := ((hF L₂).mp (Finset.mem_filter.mp h₂).1).1
      have hl₁ := (Finset.mem_filter.mp h₁).2
      have hl₂ := (Finset.mem_filter.mp h₂).2
      rw [List.getLast?_eq_some_getLast hne₁] at hl₁
      rw [List.getLast?_eq_some_getLast hne₂] at hl₂
      have hg₁ : L₁.getLast hne₁ = 1 := Option.some.inj hl₁
      have hg₂ : L₂.getLast hne₂ = 1 := Option.some.inj hl₂
      rw [← List.dropLast_append_getLast hne₁, ← List.dropLast_append_getLast hne₂,
        heq, hg₁, hg₂]
    rw [Finset.mul_sum]
    change ∑ L ∈ F1, prob p₀ L = ∑ J ∈ F1.image List.dropLast, (1 - p₀) * prob p₀ J
    rw [Finset.sum_image (fun L₁ h₁ L₂ h₂ h => hinj L₁ h₁ L₂ h₂ h)]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hne : L ≠ [] := ((hF L).mp (Finset.mem_filter.mp hL).1).1
    have hl : L.getLast hne = 1 := by
      have := (Finset.mem_filter.mp hL).2
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [prob_append, hl]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp [prob, h1, mul_comm]
  have hJ_prop : ∀ J ∈ Jset, R - 1 ≤ alpha θ J ∧ alpha θ J < R ∧
      J.length - firstExceed θ R J < 100 := by
    intro J hJ
    rw [Finset.mem_image] at hJ
    obtain ⟨L, hL, rfl⟩ := hJ
    have hLT : L ∈ T θ R := (hF L).mp (Finset.mem_filter.mp hL).1
    have hne : L ≠ [] := hLT.1
    have hl : L.getLast hne = 1 := by
      have := (Finset.mem_filter.mp hL).2
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    have hαL : alpha θ L = alpha θ L.dropLast + 1 := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      have h1 : alpha θ [1] = 1 := by
        have hne0 : (1 : Fin 2) ≠ 0 := by decide
        simp [alpha, hne0]
      rw [alpha_append, hl, h1]
    have hge : R - 1 ≤ alpha θ L.dropLast := by linarith [hLT.2.1]
    have hlt : alpha θ L.dropLast < R := hLT.2.2
    obtain ⟨h1, h2, _⟩ := firstExceed_prefix hθ0 R L.dropLast hge
    have htail : L.dropLast =
        L.dropLast.take (firstExceed θ R L.dropLast) ++
          L.dropLast.drop (firstExceed θ R L.dropLast) :=
      (List.take_append_drop _ _).symm
    have hdrop_len : (L.dropLast.drop (firstExceed θ R L.dropLast)).length =
        L.dropLast.length - firstExceed θ R L.dropLast := List.length_drop
    have hdrop_ge : ((L.dropLast.length - firstExceed θ R L.dropLast : ℕ) : ℝ) * θ ≤
        alpha θ (L.dropLast.drop (firstExceed θ R L.dropLast)) := by
      rw [← hdrop_len]
      exact alpha_ge_len_mul hθ0.le hθ1 _
    have hα_sum : alpha θ L.dropLast =
        alpha θ (L.dropLast.take (firstExceed θ R L.dropLast)) +
          alpha θ (L.dropLast.drop (firstExceed θ R L.dropLast)) := by
      conv_lhs => rw [htail]
      exact alpha_append _ _ _
    have hlt1 : ((L.dropLast.length - firstExceed θ R L.dropLast : ℕ) : ℝ) * θ < 1 := by
      linarith
    have hlt100 : L.dropLast.length - firstExceed θ R L.dropLast < 100 := by
      by_contra hk
      push Not at hk
      have hk' : (100 : ℝ) ≤ (L.dropLast.length - firstExceed θ R L.dropLast : ℕ) := by
        exact_mod_cast hk
      have := mul_le_mul_of_nonneg_right hk' hθ0.le
      linarith
    exact ⟨hge, hlt, hlt100⟩
  let part (k : ℕ) : Finset (List (Fin 2)) :=
    Jset.filter (fun J => J.length - firstExceed θ R J = k)
  have hsum_part : ∑ J ∈ Jset, prob p₀ J = ∑ k ∈ Finset.range 100, ∑ J ∈ part k, prob p₀ J := by
    have hbiU : (Finset.range 100).biUnion part = Jset := by
      ext J
      simp only [Finset.mem_biUnion, Finset.mem_range, part, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hJ, _⟩; exact hJ
      · intro hJ; exact ⟨_, (hJ_prop J hJ).2.2, hJ, rfl⟩
    conv_lhs => rw [← hbiU]
    refine Finset.sum_biUnion fun k₁ _ k₂ _ hne => ?_
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J h₁ h₂
    simp only [part, Finset.mem_filter] at h₁ h₂
    exact hne (by rw [← h₁.2, ← h₂.2])
  have hpart_le : ∀ k ∈ Finset.range 100, ∑ J ∈ part k, prob p₀ J ≤ 1 := by
    intro k _
    refine sum_prefix_free_le_one hp0 hp1 (part k) fun J₁ h₁ J₂ h₂ hp => ?_
    simp only [part, Finset.mem_filter] at h₁ h₂
    have hfe := firstExceed_eq_of_prefix hθ0 R (hJ_prop J₁ h₁.1).1 hp
    have hfe1 := (firstExceed_prefix hθ0 R J₁ (hJ_prop J₁ h₁.1).1).1
    have hfe2 := (firstExceed_prefix hθ0 R J₂ (hJ_prop J₂ h₂.1).1).1
    have hlen_eq : J₁.length = J₂.length := by omega
    obtain ⟨K, rfl⟩ := hp
    simp only [List.length_append] at hlen_eq
    have hK : K = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hK]
  rw [hmap_eq, hsum_part]
  have hle100 : ∑ k ∈ Finset.range 100, ∑ J ∈ part k, prob p₀ J ≤ 100 := by
    calc ∑ k ∈ Finset.range 100, ∑ J ∈ part k, prob p₀ J
        ≤ ∑ _k ∈ Finset.range 100, (1 : ℝ) := Finset.sum_le_sum hpart_le
      _ = 100 := by simp
  rw [mul_comm 100 (1 - p₀)]
  exact mul_le_mul_of_nonneg_left hle100 (sub_nonneg.mpr hp1)

theorem OMA.solution : type_of% @OMA.S_mo_322220.main := by
  intro hall
  let θ : ℝ := Real.sqrt 2 / 100
  let p₀ : ℝ := 999 / 1000
  have hsqrt_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < (1.5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by simp only [θ]; linarith
  have hθ_small : θ < 1 / 60 := by simp only [θ]; linarith
  have h100 : 1 < 100 * θ := by simp only [θ]; linarith
  have hirr : Irrational θ := by
    intro ⟨q, hq⟩
    apply irrational_sqrt_two
    refine ⟨q * 100, ?_⟩
    push_cast
    change (q : ℝ) = θ at hq
    simp only [θ] at hq
    linarith
  have htend := hall θ p₀ ⟨hθ0.le, hθ1⟩ hirr (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨R₀, hR₀⟩ := htend (7 / 20) (by norm_num)
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_lt : ‖H θ p₀ R‖ < 7 / 20 := by
    simpa [dist_zero_right] using hR₀ R (le_max_left _ _)
  obtain ⟨F, hF, hsumF⟩ := T_finite_and_sum (p₀ := p₀) hR1 hθ0 hθ1 (by norm_num) (by norm_num)
  have hH_eq : H θ p₀ R = ∑ L ∈ F, ((prob p₀ L : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((alpha θ L : ℝ) : ℂ)) := by
    let g : List (Fin 2) → ℂ := fun L => ((prob p₀ L : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((alpha θ L : ℝ) : ℂ))
    change (∑' I : T θ R, g ↑I) = ∑ L ∈ F, g L
    rw [tsum_subtype (T θ R) g, tsum_eq_sum (s := F)]
    · exact Finset.sum_congr rfl fun L hL => Set.indicator_of_mem ((hF L).mp hL) g
    · intro L hL
      simp [(hF L).not.mp hL]
  let w : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (R : ℂ)))
  have hw_norm : ‖w‖ = 1 := by
    simp only [w]
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * (R : ℂ)) =
        ((-(2 * Real.pi * R) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ge : (w * H θ p₀ R).re ≤ ‖H θ p₀ R‖ := by
    calc (w * H θ p₀ R).re ≤ ‖w * H θ p₀ R‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖H θ p₀ R‖ := norm_mul _ _
      _ = ‖H θ p₀ R‖ := by rw [hw_norm, one_mul]
  have hre_eq : (w * H θ p₀ R).re =
      ∑ L ∈ F, prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R)) := by
    rw [hH_eq, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hexp : w * (((prob p₀ L : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((alpha θ L : ℝ) : ℂ))) =
        ((prob p₀ L : ℝ) : ℂ) *
          Complex.exp ((((2 * Real.pi * (alpha θ L - R) : ℝ) : ℂ) * Complex.I)) := by
      simp only [w]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  let F0 := F.filter (fun L => L.getLast? = some 0)
  let F1 := F.filter (fun L => L.getLast? = some 1)
  have hF1_eq : F.filter (fun L => ¬ L.getLast? = some 0) = F1 := by
    ext L
    simp only [Finset.mem_filter, F1]
    constructor
    · rintro ⟨hLF, hne0⟩
      refine ⟨hLF, ?_⟩
      have hne : L ≠ [] := ((hF L).mp hLF).1
      rw [List.getLast?_eq_some_getLast hne] at hne0 ⊢
      have h01 : L.getLast hne = 0 ∨ L.getLast hne = 1 := by omega
      rcases h01 with h0 | h1
      · exact absurd (congrArg some h0) hne0
      · rw [h1]
    · rintro ⟨hLF, h1⟩
      exact ⟨hLF, fun h0 => by simp [h1] at h0⟩
  have hsplit_F : ∑ L ∈ F, prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R)) =
      (∑ L ∈ F0, prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R))) +
      (∑ L ∈ F1, prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R))) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun L => L.getLast? = some 0), hF1_eq]
  have hF0_cos : ∀ L ∈ F0, (1 / 2 : ℝ) * prob p₀ L ≤
      prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R)) := by
    intro L hL
    have hLT : L ∈ T θ R := (hF L).mp (Finset.mem_filter.mp hL).1
    have hne : L ≠ [] := hLT.1
    have hl : L.getLast hne = 0 := by
      have := (Finset.mem_filter.mp hL).2
      rw [List.getLast?_eq_some_getLast hne] at this
      exact Option.some.inj this
    have hαL : alpha θ L = alpha θ L.dropLast + θ := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      have h0 : alpha θ [0] = θ := by simp [alpha]
      rw [alpha_append, hl, h0]
    have hdiff_ge : 0 ≤ 2 * Real.pi * (alpha θ L - R) := by
      have : 0 ≤ alpha θ L - R := sub_nonneg.mpr hLT.2.1
      positivity
    have hdiff_le : 2 * Real.pi * (alpha θ L - R) ≤ Real.pi / 3 := by
      have hlt : alpha θ L - R < θ := by linarith [hLT.2.2]
      have hlt' : alpha θ L - R < 1 / 60 := lt_trans hlt hθ_small
      nlinarith [Real.pi_pos]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (alpha θ L - R)) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hdiff_ge (by linarith [Real.pi_pos]) hdiff_le
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hcos (prob_nonneg (by norm_num) (by norm_num) L)
  have hF1_cos : ∀ L ∈ F1, -(prob p₀ L) ≤
      prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R)) := fun L _ => by
    have hneg : -1 ≤ Real.cos (2 * Real.pi * (alpha θ L - R)) := Real.neg_one_le_cos _
    have hp := prob_nonneg (p₀ := p₀) (by norm_num) (by norm_num) L
    nlinarith
  have hsum_split : ∑ L ∈ F0, prob p₀ L + ∑ L ∈ F1, prob p₀ L = 1 := by
    rw [← hsumF, ← Finset.sum_filter_add_sum_filter_not F (fun L => L.getLast? = some 0), hF1_eq]
  have hF1_le : ∑ L ∈ F1, prob p₀ L ≤ 1 / 10 := by
    have h : ∑ L ∈ F1, prob p₀ L ≤ 100 * (1 - p₀) :=
      sum_T1_bound (p₀ := p₀) hθ0 hθ1 h100 (by norm_num) (by norm_num) F hF
    norm_num [p₀] at h
    exact h
  have hlow : (7 / 20 : ℝ) ≤ (w * H θ p₀ R).re := by
    rw [hre_eq, hsplit_F]
    have h0 : (1 / 2 : ℝ) * ∑ L ∈ F0, prob p₀ L ≤
        ∑ L ∈ F0, prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hF0_cos
    have h1 : -(∑ L ∈ F1, prob p₀ L) ≤
        ∑ L ∈ F1, prob p₀ L * Real.cos (2 * Real.pi * (alpha θ L - R)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hF1_cos
    linarith
  linarith
