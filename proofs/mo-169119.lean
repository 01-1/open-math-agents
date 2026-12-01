import OMAStatements.S_mo_169119

namespace OMA.S_mo_169119.Proof

private lemma linearPMap_congr_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T₁ T₂ : H →ₗ.[ℂ] H} (h : T₁ = T₂) {x : H} (h₁ : x ∈ T₁.domain) (h₂ : x ∈ T₂.domain) :
    T₁ ⟨x, h₁⟩ = T₂ ⟨x, h₂⟩ := by
  subst h
  rfl

private lemma norm_add_smul_I_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (μ : ℝ) (x : A.domain) :
    ‖A x + (μ * Complex.I) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + μ ^ 2 * ‖(x : H)‖ ^ 2 := by
  have hAd : Dense (A.domain : Set H) := hA.dense_domain
  have hA_symm : A.IsFormalAdjoint A := by
    have hfa := LinearPMap.adjoint_isFormalAdjoint (T := A) hAd
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hfa
  have hconj : starRingEnd ℂ (inner ℂ (A x) (x : H)) = inner ℂ (A x) (x : H) := by
    rw [inner_conj_symm]
    exact (hA_symm x x).symm
  have him : (inner ℂ (A x) (x : H)).im = 0 := by
    have h1 := congrArg Complex.im hconj
    rw [Complex.conj_im] at h1
    linarith
  have hre : RCLike.re (inner ℂ (A x) ((μ * Complex.I) • (x : H))) = 0 := by
    change (inner ℂ (A x) ((μ * Complex.I) • (x : H))).re = 0
    rw [inner_smul_right]
    simp [him]
  rw [norm_add_sq (𝕜 := ℂ), hre, mul_zero, add_zero, norm_smul, Complex.norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma surjective_add_smul_I {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (μ : ℝ) (hμ : μ ≠ 0) :
    ∀ y : H, ∃ x : A.domain, A x + (μ * Complex.I) • (x : H) = y := by
  have hAd : Dense (A.domain : Set H) := hA.dense_domain
  let f : A.domain →ₗ[ℂ] H := A.toFun + (μ * Complex.I) • A.domain.subtype
  let S : Submodule ℂ H := LinearMap.range f
  have hf_apply : ∀ x : A.domain, f x = A x + (μ * Complex.I) • (x : H) := fun _ => rfl
  have hS_closed : IsClosed (S : Set H) := by
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro w hw
    have hex : ∀ n : ℕ, ∃ u : A.domain, dist w (f u) < (1 : ℝ) / (n + 1) := by
      intro n
      rcases Metric.mem_closure_iff.mp hw (1 / ((n : ℝ) + 1)) (by positivity) with ⟨y, hyS, hdist⟩
      rcases hyS with ⟨u, rfl⟩
      exact ⟨u, hdist⟩
    choose u hu using hex
    have hfu_tendsto : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds w) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_comm]
      calc dist w (f (u n)) < 1 / ((n : ℝ) + 1) := hu n
        _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ < ε := hN
    have hfu_cauchy : CauchySeq (fun n => f (u n)) := hfu_tendsto.cauchySeq
    have hdiff_eq : ∀ n m : ℕ,
        A (u n - u m) + (μ * Complex.I) • ((u n - u m : A.domain) : H) = f (u n) - f (u m) := by
      intro n m
      rw [← hf_apply (u n - u m), map_sub]
    have hu_cauchy : CauchySeq (fun n => (u n : H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hfu_cauchy (|μ| * ε) (mul_pos (abs_pos.mpr hμ) hε)
      refine ⟨N, fun n hn m hm => ?_⟩
      have hsq := norm_add_smul_I_sq A hA μ (u n - u m)
      rw [hdiff_eq n m] at hsq
      have hle : μ ^ 2 * ‖(u n : H) - (u m : H)‖ ^ 2 ≤ ‖f (u n) - f (u m)‖ ^ 2 := by
        have hcoe : ((u n - u m : A.domain) : H) = (u n : H) - (u m : H) := rfl
        rw [hcoe] at hsq
        nlinarith [sq_nonneg ‖A (u n - u m)‖]
      have hle2 : (|μ| * ‖(u n : H) - (u m : H)‖) ^ 2 ≤ ‖f (u n) - f (u m)‖ ^ 2 := by
        calc (|μ| * ‖(u n : H) - (u m : H)‖) ^ 2
            = μ ^ 2 * ‖(u n : H) - (u m : H)‖ ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ ‖f (u n) - f (u m)‖ ^ 2 := hle
      have hlt : |μ| * ‖(u n : H) - (u m : H)‖ < |μ| * ε := by
        calc |μ| * ‖(u n : H) - (u m : H)‖
            ≤ ‖f (u n) - f (u m)‖ := le_of_sq_le_sq hle2 (norm_nonneg _)
          _ = dist (f (u n)) (f (u m)) := (dist_eq_norm _ _).symm
          _ < |μ| * ε := hN n hn m hm
      rw [dist_eq_norm]
      exact lt_of_mul_lt_mul_left hlt (abs_nonneg μ)
    have hAu_cauchy : CauchySeq (fun n => A (u n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hfu_cauchy ε hε
      refine ⟨N, fun n hn m hm => ?_⟩
      have hsq := norm_add_smul_I_sq A hA μ (u n - u m)
      rw [hdiff_eq n m] at hsq
      have hle : ‖A (u n) - A (u m)‖ ^ 2 ≤ ‖f (u n) - f (u m)‖ ^ 2 := by
        rw [← A.map_sub (u n) (u m)]
        nlinarith [sq_nonneg (μ * ‖((u n - u m : A.domain) : H)‖)]
      rw [dist_eq_norm]
      calc ‖A (u n) - A (u m)‖ ≤ ‖f (u n) - f (u m)‖ := le_of_sq_le_sq hle (norm_nonneg _)
        _ = dist (f (u n)) (f (u m)) := (dist_eq_norm _ _).symm
        _ < ε := hN n hn m hm
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hAu_cauchy
    have hA_symm : A.IsFormalAdjoint A := by
      have hfa := LinearPMap.adjoint_isFormalAdjoint (T := A) hAd
      rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hfa
    have hv_eq : ∀ z : A.domain, inner ℂ v (z : H) = inner ℂ x (A z) := by
      intro z
      have h1 : Filter.Tendsto (fun n => inner ℂ (A (u n)) (z : H)) Filter.atTop (nhds (inner ℂ v (z : H))) :=
        hv.inner tendsto_const_nhds
      have h2 : Filter.Tendsto (fun n => inner ℂ (u n : H) (A z)) Filter.atTop (nhds (inner ℂ x (A z))) :=
        hx.inner tendsto_const_nhds
      have heq : (fun n => inner ℂ (A (u n)) (z : H)) = (fun n => inner ℂ (u n : H) (A z)) :=
        funext fun n => hA_symm (u n) z
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hx_dom : x ∈ A.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists x ⟨v, hv_eq⟩
    have hx_domA : x ∈ A.domain := by
      rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hx_dom
    have hAx : A ⟨x, hx_domA⟩ = v := by
      have h1 : A.adjoint ⟨x, hx_dom⟩ = v := LinearPMap.adjoint_apply_eq hAd ⟨x, hx_dom⟩ hv_eq
      have h2 : A.adjoint ⟨x, hx_dom⟩ = A ⟨x, hx_domA⟩ :=
        linearPMap_congr_apply (LinearPMap.isSelfAdjoint_def.mp hA) hx_dom hx_domA
      exact h2.symm.trans h1
    have hfu_tendsto2 : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f ⟨x, hx_domA⟩)) := by
      rw [hf_apply]
      have h1 : Filter.Tendsto (fun n => A (u n) + (μ * Complex.I) • (u n : H)) Filter.atTop
          (nhds (v + (μ * Complex.I) • x)) := hv.add (tendsto_const_nhds.smul hx)
      rwa [← hAx] at h1
    have hw_eq : w = f ⟨x, hx_domA⟩ := tendsto_nhds_unique hfu_tendsto hfu_tendsto2
    exact hw_eq ▸ ⟨⟨x, hx_domA⟩, rfl⟩
  have hS_orth : Sᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    have hz_orth : ∀ u : A.domain, inner ℂ (A u + (μ * Complex.I) • (u : H)) z = 0 :=
      fun u => (Submodule.mem_orthogonal S z).mp hz (f u) ⟨u, rfl⟩
    have h_adj : ∀ u : A.domain, inner ℂ ((μ * Complex.I) • z) (u : H) = inner ℂ z (A u) := by
      intro u
      have hu := hz_orth u
      rw [inner_add_left, add_eq_zero_iff_eq_neg] at hu
      have hconj := congrArg (starRingEnd ℂ) hu
      rw [inner_conj_symm, map_neg, inner_conj_symm] at hconj
      rw [hconj, inner_smul_left, inner_smul_right]
      simp [Complex.conj_I, neg_mul]
    have hz_dom : z ∈ A.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists z ⟨(μ * Complex.I) • z, h_adj⟩
    have hz_domA : z ∈ A.domain := by
      rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hz_dom
    have hAz : A ⟨z, hz_domA⟩ = (μ * Complex.I) • z := by
      have h1 : A.adjoint ⟨z, hz_dom⟩ = (μ * Complex.I) • z :=
        LinearPMap.adjoint_apply_eq hAd ⟨z, hz_dom⟩ h_adj
      have h2 : A.adjoint ⟨z, hz_dom⟩ = A ⟨z, hz_domA⟩ :=
        linearPMap_congr_apply (LinearPMap.isSelfAdjoint_def.mp hA) hz_dom hz_domA
      exact h2.symm.trans h1
    have hsq := norm_add_smul_I_sq A hA (-μ) ⟨z, hz_domA⟩
    have hzero : A ⟨z, hz_domA⟩ + ((-μ : ℝ) * Complex.I) • z = 0 := by
      rw [hAz]
      simp only [Complex.ofReal_neg]
      module
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
    have hnormz : ‖z‖ ^ 2 = 0 := by
      have : μ ^ 2 * ‖z‖ ^ 2 = 0 := by
        have hpos1 : 0 ≤ ‖A ⟨z, hz_domA⟩‖ ^ 2 := sq_nonneg _
        have hpos2 : 0 ≤ (-μ) ^ 2 * ‖z‖ ^ 2 := by positivity
        linarith [show (-μ) ^ 2 = μ ^ 2 from neg_sq μ]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sq_eq_zero_iff.mp h) hμ
      · exact h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormz)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_top : S = ⊤ := by
    rw [← S.orthogonal_orthogonal, hS_orth]
    simp
  intro y
  have hy : y ∈ S := hS_top ▸ Submodule.mem_top
  exact hy

private lemma surjective_add_smul_B_add_smul_I {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A B : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hdom : A.domain ≤ B.domain) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hbound : ∀ x : A.domain, ‖B ⟨x.1, hdom x.2⟩‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖)
    (c : ℂ) (hc : ‖c‖ = 1) (s : ℝ) (hs : (b + 1) / (1 - a) ≤ |s|) :
    ∀ w : H, ∃ x : A.domain, A x + c • B ⟨x.1, hdom x.2⟩ + (s * Complex.I) • (x : H) = w := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hs_pos : 0 < |s| := lt_of_lt_of_le (div_pos (by positivity) h1a) hs
  have hs_ne : s ≠ 0 := abs_pos.mp hs_pos
  let f : A.domain →ₗ[ℂ] H := A.toFun + (s * Complex.I) • A.domain.subtype
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsq := norm_add_smul_I_sq A hA s x
    have hx' : A x + (s * Complex.I) • (x : H) = 0 := hx
    rw [hx', norm_zero, zero_pow two_ne_zero] at hsq
    have hnx : ‖(x : H)‖ ^ 2 = 0 := by
      have : s ^ 2 * ‖(x : H)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖A x‖, sq_nonneg (s * ‖(x : H)‖)]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sq_eq_zero_iff.mp h) hs_ne
      · exact h
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnx))
  have hf_surj : Function.Surjective f := surjective_add_smul_I A hA s hs_ne
  let e : A.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let R : H →ₗ[ℂ] A.domain := e.symm.toLinearMap
  have hR_eq : ∀ y : H, A (R y) + (s * Complex.I) • ((R y : A.domain) : H) = y :=
    fun y => e.apply_symm_apply y
  have hR_norms : ∀ y : H, ‖A (R y)‖ ≤ ‖y‖ ∧ |s| * ‖((R y : A.domain) : H)‖ ≤ ‖y‖ := by
    intro y
    have hsq := norm_add_smul_I_sq A hA s (R y)
    rw [hR_eq y] at hsq
    constructor
    · exact le_of_sq_le_sq (by nlinarith [sq_nonneg (s * ‖((R y : A.domain) : H)‖)]) (norm_nonneg _)
    · have hle : (|s| * ‖((R y : A.domain) : H)‖) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg ‖A (R y)‖]
      exact le_of_sq_le_sq hle (norm_nonneg _)
  let K_lin : H →ₗ[ℂ] H :=
    { toFun := fun y => c • B ⟨(R y).1, hdom (R y).2⟩
      map_add' := fun y₁ y₂ => by
        have hsub : (⟨(R (y₁ + y₂)).1, hdom (R (y₁ + y₂)).2⟩ : B.domain) =
            ⟨(R y₁).1, hdom (R y₁).2⟩ + ⟨(R y₂).1, hdom (R y₂).2⟩ := by
          ext; simp [map_add]
        rw [hsub, B.map_add, smul_add]
      map_smul' := fun k y => by
        have hsub : (⟨(R (k • y)).1, hdom (R (k • y)).2⟩ : B.domain) =
            k • ⟨(R y).1, hdom (R y).2⟩ := by
          ext; simp [map_smul]
        rw [hsub, B.map_smul, RingHom.id_apply, smul_comm] }
  let q : ℝ := a + b / |s|
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have hb_lt : b < (1 - a) * |s| := by
      have h1 : b + 1 ≤ |s| * (1 - a) := (div_le_iff₀ h1a).mp hs
      linarith
    have hbdiv : b / |s| < 1 - a := (div_lt_iff₀ hs_pos).mpr hb_lt
    linarith
  have hK_bound : ∀ y : H, ‖K_lin y‖ ≤ q * ‖y‖ := by
    intro y
    change ‖c • B ⟨(R y).1, hdom (R y).2⟩‖ ≤ (a + b / |s|) * ‖y‖
    rw [norm_smul, hc, one_mul]
    have h1 := hbound (R y)
    obtain ⟨hA_le, hx_le⟩ := hR_norms y
    have hx_le' : ‖((R y : A.domain) : H)‖ ≤ ‖y‖ / |s| := (le_div_iff₀' hs_pos).mpr hx_le
    calc ‖B ⟨(R y).1, hdom (R y).2⟩‖
        ≤ a * ‖A (R y)‖ + b * ‖((R y : A.domain) : H)‖ := h1
      _ ≤ a * ‖y‖ + b * (‖y‖ / |s|) := by gcongr
      _ = (a + b / |s|) * ‖y‖ := by ring
  let K : H →L[ℂ] H := K_lin.mkContinuous q hK_bound
  have hK_norm : ‖K‖ < 1 := lt_of_le_of_lt (LinearMap.mkContinuous_norm_le K_lin hq_nonneg hK_bound) hq_lt
  have hnegK_norm : ‖-K‖ < 1 := by rwa [norm_neg]
  let u : (H →L[ℂ] H)ˣ := Units.oneSub (-K) hnegK_norm
  let uinv : H →L[ℂ] H := ↑u⁻¹
  intro w
  let y : H := uinv w
  refine ⟨R y, ?_⟩
  have hu : (u : H →L[ℂ] H) = 1 + K := by
    change 1 - (-K) = 1 + K
    exact sub_neg_eq_add 1 K
  have hy_eq : y + K y = w := by
    have h1 : (u : H →L[ℂ] H) * uinv = 1 := by
      simp [uinv]
    have h2 : ((u : H →L[ℂ] H) * uinv) w = w := by rw [h1]; rfl
    rw [hu] at h2
    simpa [y] using h2
  have hKy : K y = c • B ⟨(R y).1, hdom (R y).2⟩ := rfl
  rw [← hy_eq, ← hKy]
  calc A (R y) + c • B ⟨(R y).1, hdom (R y).2⟩ + (s * Complex.I) • ((R y : A.domain) : H)
      = (A (R y) + (s * Complex.I) • ((R y : A.domain) : H)) + c • B ⟨(R y).1, hdom (R y).2⟩ := by abel
    _ = y + c • B ⟨(R y).1, hdom (R y).2⟩ := by rw [hR_eq y]

theorem solution_aux : type_of% @OMA.S_mo_169119.main := by
  intro H _ _ _ A B hA hB hrel
  rcases hrel with ⟨hdom, a, b, ha0, ha1, hb0, hbound⟩
  have hAd : Dense (A.domain : Set H) := hA.dense_domain
  have hA_symm : A.IsFormalAdjoint A := by
    have hfa := LinearPMap.adjoint_isFormalAdjoint (T := A) hAd
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hfa
  let T₁ : H →ₗ.[ℂ] H := A + Complex.I • B
  let T₂ : H →ₗ.[ℂ] H := A - Complex.I • B
  have hdom₁ : T₁.domain = A.domain := inf_eq_left.mpr hdom
  have hdom₂ : T₂.domain = A.domain := inf_eq_left.mpr hdom
  have hT₁_dense : Dense (T₁.domain : Set H) := by rwa [hdom₁]
  have hT₁_fa : T₁.IsFormalAdjoint T₂ := by
    intro x y
    have hxA : (x : H) ∈ A.domain := by rw [← hdom₁]; exact x.2
    have hxB : (x : H) ∈ B.domain := hdom hxA
    have hyA : (y : H) ∈ A.domain := by rw [← hdom₂]; exact y.2
    have hyB : (y : H) ∈ B.domain := hdom hyA
    have hT₁x : (T₁ x : H) = A ⟨x.1, hxA⟩ + Complex.I • B ⟨x.1, hxB⟩ := rfl
    have hT₂y : (T₂ y : H) = A ⟨y.1, hyA⟩ - Complex.I • B ⟨y.1, hyB⟩ := rfl
    rw [hT₁x, hT₂y, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right]
    rw [hA_symm ⟨x.1, hxA⟩ ⟨y.1, hyA⟩, hB ⟨x.1, hxB⟩ ⟨y.1, hyB⟩]
    simp [Complex.conj_I, sub_eq_add_neg]
  have hle : T₂ ≤ T₁.adjoint := hT₁_fa.le_adjoint hT₁_dense
  let μ : ℝ := (b + 1) / (1 - a)
  have hμ_ge : (b + 1) / (1 - a) ≤ |μ| := le_abs_self μ
  have hnegμ_ge : (b + 1) / (1 - a) ≤ |-μ| := by rwa [abs_neg]
  have hsurj₁ := surjective_add_smul_B_add_smul_I A B hA hdom a b ha0 ha1 hb0 hbound
    Complex.I Complex.norm_I μ hμ_ge
  have hsurj₂ := surjective_add_smul_B_add_smul_I A B hA hdom a b ha0 ha1 hb0 hbound
    (-Complex.I) (by simp) (-μ) hnegμ_ge
  have hdom_le : T₁.adjoint.domain ≤ T₂.domain := by
    intro y hy
    let z : H := T₁.adjoint ⟨y, hy⟩
    let w : H := z - (μ * Complex.I) • y
    obtain ⟨y₀, hy₀⟩ := hsurj₂ w
    have hy₀_T₂ : (y₀ : H) ∈ T₂.domain := by rw [hdom₂]; exact y₀.2
    have h_inner_y : ∀ x : A.domain,
        inner ℂ (A x + Complex.I • B ⟨x.1, hdom x.2⟩ + (μ * Complex.I) • (x : H)) y =
        inner ℂ (x : H) w := by
      intro x
      have hx_T₁ : (x : H) ∈ T₁.domain := by rw [hdom₁]; exact x.2
      have h1 : inner ℂ (A x + Complex.I • B ⟨x.1, hdom x.2⟩) y = inner ℂ (x : H) z :=
        (LinearPMap.adjoint_isFormalAdjoint hT₁_dense).symm ⟨x.1, hx_T₁⟩ ⟨y, hy⟩
      rw [inner_add_left, h1, inner_smul_left]
      simp only [w, inner_sub_right, inner_smul_right, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have h_inner_y₀ : ∀ x : A.domain,
        inner ℂ (A x + Complex.I • B ⟨x.1, hdom x.2⟩ + (μ * Complex.I) • (x : H)) (y₀ : H) =
        inner ℂ (x : H) w := by
      intro x
      have hx_T₁ : (x : H) ∈ T₁.domain := by rw [hdom₁]; exact x.2
      have h1 : inner ℂ (A x + Complex.I • B ⟨x.1, hdom x.2⟩) (y₀ : H) =
          inner ℂ (x : H) (T₂ ⟨y₀.1, hy₀_T₂⟩) :=
        hT₁_fa ⟨x.1, hx_T₁⟩ ⟨y₀.1, hy₀_T₂⟩
      rw [inner_add_left, h1, inner_smul_left]
      have hw_eq : T₂ ⟨y₀.1, hy₀_T₂⟩ - (μ * Complex.I) • (y₀ : H) = w := by
        have hT₂y₀ : (T₂ ⟨y₀.1, hy₀_T₂⟩ : H) = A y₀ - Complex.I • B ⟨y₀.1, hdom y₀.2⟩ := rfl
        rw [hT₂y₀]
        simpa [sub_eq_add_neg, neg_smul, Complex.ofReal_neg] using hy₀
      rw [← hw_eq, inner_sub_right, inner_smul_right]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have h_orth : ∀ v : H, inner ℂ v (y - (y₀ : H)) = 0 := by
      intro v
      obtain ⟨x, rfl⟩ := hsurj₁ v
      rw [inner_sub_right, h_inner_y x, h_inner_y₀ x, sub_self]
    have h_zero : y - (y₀ : H) = 0 := by
      have h := h_orth (y - (y₀ : H))
      rwa [inner_self_eq_zero] at h
    have hy_eq : y = (y₀ : H) := sub_eq_zero.mp h_zero
    rw [hy_eq]
    exact hy₀_T₂
  apply LinearPMap.ext
  · exact le_antisymm hdom_le hle.1
  · intro x hx₁ hx₂
    exact (hle.2 (x := ⟨x, hx₂⟩) (y := ⟨x, hx₁⟩) rfl).symm

end OMA.S_mo_169119.Proof

theorem OMA.solution : type_of% @OMA.S_mo_169119.main :=
  OMA.S_mo_169119.Proof.solution_aux
