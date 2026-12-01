import OMAStatements.S_arxiv_1812_06586

open MeasureTheory AddCircle Filter Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology

namespace ToeplitzExtremal

open OMA.S_arxiv_1812_06586

noncomputable section

private abbrev Torus := OMA.S_arxiv_1812_06586.Circle
private abbrev μ := circleMeasure
private abbrev LpTwo := Lp ℂ 2 μ

private theorem norm_fourier (n : ℤ) (t : Torus) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private theorem fourierCoeff_mul_fourier (f : Torus → ℂ) (n k : ℤ) :
    fourierCoeff (fun t => fourier n t * f t) k = fourierCoeff f (k - n) := by
  unfold fourierCoeff
  congr 1
  funext t
  simp only [smul_eq_mul, ← mul_assoc, ← fourier_add]
  congr 3
  omega

private theorem fourierCoeff_conj (f : Torus → ℂ) (n : ℤ) :
    fourierCoeff (fun t => conj (f t)) n = conj (fourierCoeff f (-n)) := by
  simp only [fourierCoeff, smul_eq_mul, ← integral_conj, map_mul, neg_neg, ← fourier_neg]

private theorem fourierCoeff_const (c : ℂ) (n : ℤ) :
    fourierCoeff (fun _ : Torus => c) n = c * Pi.single (M := fun _ : ℤ => ℂ) 0 1 n := by
  have h : (fun _ : Torus => c) = fun t => c * fourier 0 t := by
    funext t
    rw [fourier_zero, mul_one]
  rw [h, fourierCoeff.const_mul, fourierCoeff_fourier]

private def coeff (n : ℤ) : LpTwo →L[ℂ] ℂ :=
  innerSL ℂ (fourierLp 2 n)

private theorem coeff_apply (n : ℤ) (f : LpTwo) : coeff n f = fourierCoeff f n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rfl

private theorem lp_eq_of_coeff_eq {f g : LpTwo} (h : ∀ n : ℤ, coeff n f = coeff n g) :
    f = g := by
  apply (fourierBasis (T := 1)).repr.injective
  apply lp.ext
  funext n
  simpa only [fourierBasis_repr, ← coeff_apply] using h n

private def hardy : Submodule ℂ LpTwo :=
  ⨅ n : {n : ℤ // n < 0}, (coeff n).ker

private theorem mem_hardy {f : LpTwo} :
    f ∈ hardy ↔ ∀ n : ℤ, n < 0 → coeff n f = 0 := by
  simp only [hardy, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall, ContinuousLinearMap.coe_coe]

private theorem hardy_closed : IsClosed (hardy : Set LpTwo) := by
  simp only [hardy, Submodule.coe_iInf]
  exact isClosed_iInter fun n => (coeff n).isClosed_ker

private theorem hardy_congr {f g : Torus → ℂ} (h : f =ᵐ[μ] g) (hf : InHardyTwo f) :
    InHardyTwo g :=
  ⟨hf.1.ae_eq h, fun n hn => (congrFun (fourierCoeff_congr_ae h) n).symm.trans (hf.2 n hn)⟩

private theorem hardy_toLp {f : Torus → ℂ} (hf : MemLp f 2 μ) :
    hf.toLp f ∈ hardy ↔ InHardyTwo f := by
  rw [mem_hardy, InHardyTwo, and_iff_right hf]
  simp only [coeff_apply, fourierCoeff_congr_ae hf.coeFn_toLp]

private theorem hardy_coe {f : LpTwo} (hf : f ∈ hardy) : InHardyTwo f :=
  ⟨Lp.memLp f, by simpa only [coeff_apply] using mem_hardy.mp hf⟩

private theorem hardy_add {f g : Torus → ℂ} (hf : InHardyTwo f) (hg : InHardyTwo g) :
    InHardyTwo (f + g) := by
  refine ⟨hf.1.add hg.1, fun n hn => ?_⟩
  rw [fourierCoeff.add (hf.1.integrable (by norm_num)) (hg.1.integrable (by norm_num))]
  simp [hf.2 n hn, hg.2 n hn]

private theorem hardy_smul {f : Torus → ℂ} (hf : InHardyTwo f) (c : ℂ) :
    InHardyTwo (c • f) :=
  ⟨hf.1.const_smul c, fun n hn => by rw [fourierCoeff.const_smul, hf.2 n hn, smul_zero]⟩

private def multiplier (a : Lp ℂ ∞ μ) : LpTwo →L[ℂ] LpTwo :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 a

private theorem coe_multiplier (a : Lp ℂ ∞ μ) (f : LpTwo) :
    (multiplier a f : Torus → ℂ) =ᵐ[μ] fun t => a t * f t :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a f

private def shift (n : ℤ) : LpTwo →L[ℂ] LpTwo :=
  multiplier (ContinuousMap.toLp ∞ μ ℂ (fourier n))

private theorem coe_shift (n : ℤ) (f : LpTwo) :
    (shift n f : Torus → ℂ) =ᵐ[μ] fun t => fourier n t * f t :=
  (coe_multiplier _ _).trans ((ContinuousMap.coeFn_toLp μ (fourier n)).mul (EventuallyEq.rfl))

private theorem coeff_shift (n k : ℤ) (f : LpTwo) :
    coeff k (shift n f) = coeff (k - n) f := by
  simp only [coeff_apply, fourierCoeff_congr_ae (coe_shift n f), fourierCoeff_mul_fourier]

private theorem shift_add (m n : ℤ) (f : LpTwo) :
    shift m (shift n f) = shift (m + n) f := by
  apply lp_eq_of_coeff_eq
  intro k
  simp only [coeff_shift]
  rw [sub_sub]

private theorem shift_zero (f : LpTwo) : shift 0 f = f := by
  apply lp_eq_of_coeff_eq
  simp [coeff_shift]

private theorem shift_mem_hardy {f : LpTwo} (hf : f ∈ hardy) {n : ℤ} (hn : 0 ≤ n) :
    shift n f ∈ hardy := by
  apply mem_hardy.mpr
  intro k hk
  rw [coeff_shift]
  exact mem_hardy.mp hf _ (by omega)

private theorem fourierLp_mem_hardy {n : ℤ} (hn : 0 ≤ n) : fourierLp 2 n ∈ hardy := by
  apply mem_hardy.mpr
  intro k hk
  rw [coeff_apply, fourierCoeff_congr_ae (coeFn_fourierLp 2 n), fourierCoeff_fourier]
  have hkn : k ≠ n := by omega
  simp [Pi.single_eq_of_ne hkn]

private theorem hardy_eq_closure :
    (Submodule.span ℂ (range fun n : ℕ => (fourierLp 2 n : LpTwo))).topologicalClosure = hardy := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ hardy_closed
    exact Submodule.span_le.mpr (range_subset_iff.mpr fun n => fourierLp_mem_hardy (by omega))
  · intro f hf
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (hasSum_fourier_series_L2 f)
    apply Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro n _
    by_cases hn : n < 0
    · simp [← coeff_apply, mem_hardy.mp hf n hn]
    · apply Submodule.smul_mem
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨n.toNat, by change fourierLp 2 (n.toNat : ℤ) = fourierLp 2 n
                         rw [Int.toNat_of_nonneg (by omega)]⟩

private theorem linear_maps_closure (A : LpTwo →L[ℂ] LpTwo) (M N : Submodule ℂ LpTwo)
    (hN : IsClosed (N : Set LpTwo)) (h : ∀ f ∈ M, A f ∈ N) :
    ∀ f ∈ M.topologicalClosure, A f ∈ N := by
  have hmap : M.map A.toLinearMap ≤ N :=
    Submodule.map_le_iff_le_comap.mpr h
  have hcl := (M.topologicalClosure_map A).trans
    (Submodule.topologicalClosure_minimal _ hmap hN)
  exact fun f hf => hcl ⟨f, hf, rfl⟩

private theorem hardy_mul {a f : Torus → ℂ} (ha : InHardyTwo a) (haTop : MemLp a ∞ μ)
    (hf : InHardyTwo f) : InHardyTwo (fun t => a t * f t) := by
  let A := haTop.toLp a
  let F := hf.1.toLp f
  have hF : F ∈ hardy := (hardy_toLp hf.1).mpr hf
  rw [← hardy_eq_closure] at hF
  have hmap : ∀ v ∈ Submodule.span ℂ (range fun n : ℕ => (fourierLp 2 n : LpTwo)),
      multiplier A v ∈ hardy := by
    change Submodule.span ℂ _ ≤ hardy.comap (multiplier A).toLinearMap
    apply Submodule.span_le.mpr
    rintro - ⟨n, rfl⟩
    change multiplier A (fourierLp 2 n) ∈ hardy
    have heq : multiplier A (fourierLp 2 n) = shift n (ha.1.toLp a) := by
      apply Lp.ext
      filter_upwards [coe_multiplier A (fourierLp 2 n), coe_shift n (ha.1.toLp a),
        haTop.coeFn_toLp, ha.1.coeFn_toLp, coeFn_fourierLp 2 n] with t h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₂, h₃, h₄, h₅, mul_comm]
    rw [heq]
    exact shift_mem_hardy ((hardy_toLp ha.1).mpr ha) (by omega)
  refine hardy_congr ?_ (hardy_coe (linear_maps_closure (multiplier A) _ _ hardy_closed hmap F hF))
  exact (coe_multiplier A F).trans (haTop.coeFn_toLp.mul hf.1.coeFn_toLp)

private theorem const_of_hardy_conj {f : Torus → ℂ} (hf : InHardyTwo f)
    (hg : InHardyTwo (fun t => conj (f t))) :
    ∃ c : ℂ, ∀ᵐ t ∂μ, f t = c := by
  let c := fourierCoeff f 0
  have hc : MemLp (fun _ : Torus => c) 2 μ := memLp_const c
  have heq : hf.1.toLp f = hc.toLp (fun _ => c) := by
    apply lp_eq_of_coeff_eq
    intro n
    simp only [coeff_apply, fourierCoeff_congr_ae hf.1.coeFn_toLp,
      fourierCoeff_congr_ae hc.coeFn_toLp, fourierCoeff_const]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [hf.2 n hn, Pi.single_eq_of_ne (ne_of_lt hn)]
    · simp [c]
    · have h := hg.2 (-n) (by omega)
      rw [fourierCoeff_conj, neg_neg, map_eq_zero] at h
      simp [h, Pi.single_eq_of_ne (ne_of_gt hn)]
  exact ⟨c, hf.1.coeFn_toLp.symm.trans (heq.symm ▸ hc.coeFn_toLp)⟩

private def integralContinuous (ν : Measure Torus) [IsFiniteMeasure ν] :
    C(Torus, ℂ) →L[ℂ] ℂ :=
  L1.integralCLM' ℂ ∘L ContinuousMap.toLp 1 ν ℂ

private theorem integralContinuous_apply (ν : Measure Torus) [IsFiniteMeasure ν]
    (g : C(Torus, ℂ)) : integralContinuous ν g = ∫ t, g t ∂ν := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 ν ℂ g) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp ν g)

private theorem measure_eq_of_char_integrals (ν : Measure Torus) [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, (∫ t, fourier n t ∂ν) = ∫ t, fourier n t ∂μ) : ν = μ := by
  let D := integralContinuous ν - integralContinuous μ
  have hd : (⊤ : Submodule ℂ C(Torus, ℂ)) ≤ D.ker := by
    rw [← span_fourier_closure_eq_top (T := 1)]
    apply Submodule.topologicalClosure_minimal _ _ D.isClosed_ker
    apply Submodule.span_le.mpr
    rintro - ⟨n, rfl⟩
    change integralContinuous ν (fourier n) - integralContinuous μ (fourier n) = 0
    rw [integralContinuous_apply, integralContinuous_apply, h n, sub_self]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let G : C(Torus, ℂ) := ⟨fun t => (g t : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hg : G ∈ D.ker := hd Submodule.mem_top
  change integralContinuous ν G - integralContinuous μ G = 0 at hg
  rw [integralContinuous_apply, integralContinuous_apply, sub_eq_zero] at hg
  apply Complex.ofReal_injective
  simpa only [G, ContinuousMap.coe_mk, integral_complex_ofReal] using hg

private theorem inner_shift_integral (u f : LpTwo) (n : ℤ) :
    ⟪u, shift n f⟫_ℂ = ∫ t, fourier n t * (conj (u t) * f t) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_shift n f] with t ht
  rw [RCLike.inner_apply', ht]
  ring

-- The spectral measure of a unit vector orthogonal to its positive shifts is Haar measure.
private theorem norm_one_of_orthogonal_shifts (u : LpTwo) (hu : ‖u‖ = 1)
    (horth : ∀ n : ℤ, 0 < n → ⟪u, shift n u⟫_ℂ = 0) :
    ∀ᵐ t ∂μ, ‖u t‖ = 1 := by
  let ρ : Torus → ℝ≥0 := fun t => ‖u t‖₊ ^ 2
  have hρ : AEMeasurable ρ μ := (Lp.aestronglyMeasurable u).aemeasurable.nnnorm.pow_const 2
  let ν := μ.withDensity fun t => (ρ t : ℝ≥0∞)
  have hpow : Integrable (fun t => ‖u t‖ ^ 2) μ := (Lp.memLp u).norm.integrable_sq
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity (by
    have hh := hasFiniteIntegral_iff_enorm.mp hpow.hasFiniteIntegral
    exact ne_of_lt (by simpa only [ρ, enorm_eq_nnnorm, nnnorm_pow, nnnorm_norm, ENNReal.coe_pow] using hh))
  have hInt (n : ℤ) : (∫ t, fourier n t ∂ν) = ⟪u, shift n u⟫_ℂ := by
    rw [show ν = μ.withDensity (fun t => (ρ t : ℝ≥0∞)) by rfl,
      integral_withDensity_eq_integral_smul₀ hρ, inner_shift_integral]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change ρ t • fourier n t = fourier n t * (conj (u t) * u t)
    rw [NNReal.smul_def, Complex.real_smul, Complex.conj_mul']
    change ((↑(‖u t‖ ^ 2) : ℂ) * _) = _
    rw [Complex.ofReal_pow, mul_comm]
  have hpos (n : ℤ) (hn : 0 < n) :
      (∫ t, fourier n t ∂ν) = ∫ t, fourier n t ∂μ := by
    rw [hInt, horth n hn]
    have h := congrFun (fourierCoeff_fourier (T := 1) n) 0
    simpa [fourierCoeff, fourier_zero, Pi.single_eq_of_ne (ne_of_lt hn)] using h.symm
  have hν : ν = μ := measure_eq_of_char_integrals ν fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simpa only [← integral_conj, ← fourier_neg, neg_neg] using
        congrArg (starRingEnd ℂ) (hpos (-n) (by omega))
    · rw [hInt, shift_zero, inner_self_eq_norm_sq_to_K, hu]
      simp
    · exact hpos n hn
  have hρone : (fun t => (ρ t : ℝ≥0∞)) =ᵐ[μ] fun _ => 1 := by
    apply (withDensity_eq_iff_of_sigmaFinite hρ.coe_nnreal_ennreal aemeasurable_const).mp
    change ν = μ.withDensity 1
    simpa only [withDensity_one] using hν
  filter_upwards [hρone] with t ht
  have hs : ‖u t‖ ^ 2 = 1 := by
    simpa only [ρ, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnnorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal ht
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hs.trans (one_pow 2).symm)

private def cyclicSpan (f : LpTwo) : Submodule ℂ LpTwo :=
  Submodule.span ℂ (range fun n : ℕ => shift n f)

private def cyclic (f : LpTwo) : Submodule ℂ LpTwo :=
  (cyclicSpan f).topologicalClosure

private theorem cyclic_closed (f : LpTwo) : IsClosed (cyclic f : Set LpTwo) :=
  (cyclicSpan f).isClosed_topologicalClosure

private theorem shift_mem_cyclic (f : LpTwo) (n : ℕ) : shift n f ∈ cyclic f :=
  (cyclicSpan f).le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)

private theorem mem_cyclic (f : LpTwo) : f ∈ cyclic f := by
  simpa only [Nat.cast_zero, shift_zero] using shift_mem_cyclic f 0

private theorem cyclic_le_hardy {f : LpTwo} (hf : f ∈ hardy) : cyclic f ≤ hardy := by
  apply Submodule.topologicalClosure_minimal _ _ hardy_closed
  apply Submodule.span_le.mpr
  rintro - ⟨n, rfl⟩
  exact shift_mem_hardy hf (by omega)

private theorem linear_maps_closed_span {ι : Type*} (A : LpTwo →L[ℂ] LpTwo)
    (N : Submodule ℂ LpTwo) (hN : IsClosed (N : Set LpTwo)) (z : ι → LpTwo)
    (hz : ∀ i, A (z i) ∈ N) {v : LpTwo}
    (hv : v ∈ (Submodule.span ℂ (range z)).topologicalClosure) : A v ∈ N := by
  refine linear_maps_closure A _ N hN ?_ v hv
  change Submodule.span ℂ (range z) ≤ N.comap A.toLinearMap
  exact Submodule.span_le.mpr (range_subset_iff.mpr hz)

set_option maxHeartbeats 800000 in
private theorem shift_cyclic {f v : LpTwo} (hv : v ∈ cyclic f) (n : ℕ) :
    shift n v ∈ cyclic f := by
  refine linear_maps_closed_span (shift n) (cyclic f) (cyclic_closed f)
    (fun m : ℕ => shift m f) ?_ hv
  intro m
  have h : shift n (shift m f) = shift (n + m : ℕ) f :=
    (shift_add n m f).trans (congrArg (fun k : ℤ => shift k f) (Nat.cast_add n m).symm)
  exact h.symm ▸ shift_mem_cyclic f (n + m)

private theorem multiplier_commutes_shift (a : Lp ℂ ∞ μ) (f : LpTwo) (n : ℤ) :
    multiplier a (shift n f) = shift n (multiplier a f) := by
  apply Lp.ext
  filter_upwards [coe_multiplier a (shift n f), coe_multiplier a f,
    coe_shift n (multiplier a f), coe_shift n f] with t h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂, h₄]
  ring

set_option maxHeartbeats 800000 in
private theorem multiplier_cyclic (a : Lp ℂ ∞ μ) {f v : LpTwo} (hv : v ∈ cyclic f) :
    multiplier a v ∈ cyclic (multiplier a f) := by
  refine linear_maps_closed_span (multiplier a) _ (cyclic_closed _)
    (fun n : ℕ => shift n f) ?_ hv
  intro n
  exact (multiplier_commutes_shift a f n).symm ▸ shift_mem_cyclic (multiplier a f) n

private theorem cyclic_zero : cyclic (0 : LpTwo) = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro - ⟨n, rfl⟩
    simp
  · simpa only [Submodule.bot_coe] using (isClosed_singleton (x := (0 : LpTwo)))

-- Projecting the first Fourier mode present in the cyclic subspace gives a
-- vector orthogonal to every positive shift of that subspace.
private theorem cyclic_inner {f : LpTwo} (hf : f ∈ hardy) (hf0 : f ≠ 0) :
    ∃ u : LpTwo, u ∈ cyclic f ∧ (∀ᵐ t ∂μ, ‖u t‖ = 1) ∧
      InHardyTwo (fun t => conj (u t) * f t) := by
  classical
  have hex : ∃ n : ℕ, coeff n f ≠ 0 := by
    by_contra! h
    apply hf0
    apply lp_eq_of_coeff_eq
    intro k
    rw [map_zero]
    by_cases hk : k < 0
    · exact mem_hardy.mp hf k hk
    · simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ k)] using h k.toNat
  let n := Nat.find hex
  have hn : coeff (n : ℤ) f ≠ 0 := Nat.find_spec hex
  let M := cyclic f
  have hz (k : ℤ) (hk : k < (n : ℤ)) : M ≤ (coeff k).ker := by
    apply (cyclicSpan f).topologicalClosure_minimal _ (coeff k).isClosed_ker
    apply Submodule.span_le.mpr
    rintro - ⟨j, rfl⟩
    change coeff k (shift j f) = 0
    rw [coeff_shift]
    by_cases h : k - (j : ℤ) < 0
    · exact mem_hardy.mp hf _ h
    · have hlt : (k - (j : ℤ)).toNat < n := by omega
      have hh := not_not.mp (Nat.find_min hex hlt)
      simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ k - (j : ℤ))] using hh
  let _ : IsClosed (M : Set LpTwo) := cyclic_closed f
  let _ : CompleteSpace M := IsClosed.completeSpace_coe
  let e : LpTwo := fourierLp 2 n
  let v := M.starProjection e
  have hvM : v ∈ M := M.starProjection_apply_mem e
  have hp (w : LpTwo) (hw : w ∈ M) : ⟪v, w⟫_ℂ = coeff n w := by
    have h := Submodule.inner_left_of_mem_orthogonal hw (M.sub_starProjection_mem_orthogonal e)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have hv0 : v ≠ 0 := by
    intro h
    exact hn (by simpa only [h, inner_zero_left] using (hp f (mem_cyclic f)).symm)
  let u := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have huM : u ∈ M := M.smul_mem _ hvM
  have huNorm : ‖u‖ = 1 := by
    change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have horth (w : LpTwo) (hw : w ∈ M) (k : ℤ) (hk : 0 < k) : ⟪u, shift k w⟫_ℂ = 0 := by
    have hs : shift k w ∈ M := by
      simpa only [Int.toNat_of_nonneg hk.le] using shift_cyclic hw k.toNat
    have hz' : coeff n (shift k w) = 0 := by
      rw [coeff_shift]
      exact hz _ (by omega) hw
    change ⟪((‖v‖⁻¹ : ℝ) : ℂ) • v, shift k w⟫_ℂ = 0
    rw [inner_smul_left, hp _ hs, hz', mul_zero]
  have huMod : ∀ᵐ t ∂μ, ‖u t‖ = 1 :=
    norm_one_of_orthogonal_shifts u huNorm (horth u huM)
  have hTop : MemLp (fun t => conj (u t)) ∞ μ := by
    apply memLp_top_of_bound (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)) 1
    filter_upwards [huMod] with t ht
    simpa only [Complex.norm_conj, ht] using (le_refl (1 : ℝ))
  refine ⟨u, huM, huMod, (Lp.memLp f).mul' hTop, fun k hk => ?_⟩
  rw [fourierCoeff]
  simp only [smul_eq_mul, ← inner_shift_integral]
  exact horth f (mem_cyclic f) (-k) (by omega)

private theorem toLp_eq_zero_iff {f : Torus → ℂ} (hf : MemLp f 2 μ) :
    hf.toLp f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [Lp.ext_iff]
  exact ⟨fun h => hf.coeFn_toLp.symm.trans (h.trans (Lp.coeFn_zero ℂ 2 μ)),
    fun h => hf.coeFn_toLp.trans (h.trans (Lp.coeFn_zero ℂ 2 μ).symm)⟩

set_option maxHeartbeats 800000 in
private theorem eventually_ne_zero_of_hardy {f : Torus → ℂ} (hf : InHardyTwo f)
    (hf0 : ¬ (∀ᵐ t ∂μ, f t = 0)) : ∀ᵐ t ∂μ, f t ≠ 0 := by
  let F := hf.1.toLp f
  obtain ⟨u, hu, hMod, _⟩ := cyclic_inner ((hardy_toLp hf.1).mpr hf)
    (fun h => hf0 ((toLp_eq_zero_iff hf.1).mp h))
  let a : Torus → ℂ := fun t => 1 - f t / f t
  have ha : MemLp a ∞ μ := by
    have hm : AEMeasurable a μ :=
      aemeasurable_const.sub (hf.1.1.aemeasurable.div hf.1.1.aemeasurable)
    apply memLp_top_of_bound hm.aestronglyMeasurable 1
    apply Eventually.of_forall
    intro t
    by_cases ht : f t = 0 <;> simp [a, ht]
  let A := ha.toLp a
  have hAF : multiplier A F = 0 := by
    apply Lp.ext
    filter_upwards [coe_multiplier A F, ha.coeFn_toLp, hf.1.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 μ] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    by_cases ht : f t = 0 <;> simp [a, ht]
  have hAu := multiplier_cyclic A hu
  change multiplier A u ∈ cyclic (multiplier A F) at hAu
  rw [hAF, cyclic_zero, Submodule.mem_bot] at hAu
  have hz : (multiplier A u : Torus → ℂ) =ᵐ[μ] 0 := by
    rw [hAu]
    exact Lp.coeFn_zero ℂ 2 μ
  filter_upwards [coe_multiplier A u, ha.coeFn_toLp, hMod, hz] with t h₁ h₂ h₃ h₄ h
  rw [h₄, h₂] at h₁
  have h' : u t = 0 := by simpa [a, h] using h₁.symm
  simp [h'] at h₃

private theorem one_mem_cyclic_of_no_inner {f : Torus → ℂ} (hf : InHardyTwo f)
    (hf0 : ¬ (∀ᵐ t ∂μ, f t = 0)) (hn : ¬ HasNonconstantInnerFactor f) :
    Lp.const 2 μ (1 : ℂ) ∈ cyclic (hf.1.toLp f) := by
  let F := hf.1.toLp f
  have hF := (hardy_toLp hf.1).mpr hf
  obtain ⟨u, hu, hMod, hQuot⟩ := cyclic_inner hF
    (fun h => hf0 ((toLp_eq_zero_iff hf.1).mp h))
  have huH := hardy_coe (cyclic_le_hardy hF hu)
  by_cases hc : ∃ c : ℂ, ∀ᵐ t ∂μ, u t = c
  · obtain ⟨c, hc⟩ := hc
    have hcn : ‖c‖ = 1 := by
      obtain ⟨t, h₁, h₂⟩ := (hc.and hMod).exists
      rwa [h₁] at h₂
    have hc0 : c ≠ 0 := by
      intro h
      simp [h] at hcn
    have hEq : c⁻¹ • u = Lp.const 2 μ (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c⁻¹ u, Lp.coeFn_const 2 μ (1 : ℂ), hc] with t h₁ h₂ h₃
      rw [h₁, h₂]
      change c⁻¹ * u t = 1
      rw [h₃, inv_mul_cancel₀ hc0]
    rw [← hEq]
    exact (cyclic F).smul_mem _ hu
  · exfalso
    refine hn ⟨u, (fun t => conj (u t) * F t), huH, hMod, hc, hQuot, ?_⟩
    filter_upwards [hf.1.coeFn_toLp, hMod] with t h₁ h₂
    rw [← mul_assoc, Complex.mul_conj', h₂, Complex.ofReal_one, one_pow, one_mul]
    exact h₁.symm

private theorem hardy_div_of_no_inner {f g : Torus → ℂ} {C : ℝ} (hf : InHardyTwo f)
    (hg : InHardyTwo g) (hf0 : ¬ (∀ᵐ t ∂μ, f t = 0)) (hfne : ∀ᵐ t ∂μ, f t ≠ 0)
    (hn : ¬ HasNonconstantInnerFactor f) (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ C * ‖f t‖) :
    InHardyTwo (fun t => g t / f t) := by
  let a : Torus → ℂ := fun t => g t / f t
  have ha : MemLp a ∞ μ := by
    apply memLp_top_of_bound (hg.1.1.aemeasurable.div hf.1.1.aemeasurable).aestronglyMeasurable C
    filter_upwards [hbound, hfne] with t ht ht0
    change ‖g t / f t‖ ≤ C
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr ht0)).mpr ht
  let A := ha.toLp a
  let F := hf.1.toLp f
  let G := hg.1.toLp g
  have hFG : multiplier A F = G := by
    apply Lp.ext
    filter_upwards [coe_multiplier A F, ha.coeFn_toLp, hf.1.coeFn_toLp,
      hg.1.coeFn_toLp, hfne] with t h₁ h₂ h₃ h₄ ht
    rw [h₁, h₂, h₃, h₄]
    exact div_mul_cancel₀ _ ht
  have h := multiplier_cyclic A (one_mem_cyclic_of_no_inner hf hf0 hn)
  change multiplier A (Lp.const 2 μ (1 : ℂ)) ∈ cyclic (multiplier A F) at h
  rw [hFG] at h
  refine hardy_congr ?_ (hardy_coe (cyclic_le_hardy ((hardy_toLp hg.1).mpr hg) h))
  filter_upwards [coe_multiplier A (Lp.const 2 μ (1 : ℂ)), ha.coeFn_toLp,
    Lp.coeFn_const 2 μ (1 : ℂ)] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, Function.const_apply, mul_one]

private theorem nonzero_of_norm_one {f : Torus → ℂ} (h : eLpNorm f 2 μ = 1) :
    ¬ (∀ᵐ t ∂μ, f t = 0) := by
  intro hf
  have he := eLpNorm_congr_ae (p := 2) (show f =ᵐ[μ] 0 from hf)
  simp [h] at he

private theorem norm_companion (φ f : Torus → ℂ) (t : Torus) :
    ‖companion φ f t‖ = ‖φ t‖ * ‖f t‖ := by
  simp only [companion, norm_star, norm_mul, norm_fourier, one_mul]

private theorem norm_eq_of_no_inner {φ f g : Torus → ℂ} {C : ℝ}
    (hf : InToeplitzKernel φ f) (hg : InToeplitzKernel φ g)
    (hfne : ∀ᵐ t ∂μ, f t ≠ 0) (hcne : ∀ᵐ t ∂μ, companion φ f t ≠ 0)
    (hf0 : ¬ (∀ᵐ t ∂μ, f t = 0)) (hc0 : ¬ (∀ᵐ t ∂μ, companion φ f t = 0))
    (hfn : eLpNorm f 2 μ = 1) (hgn : eLpNorm g 2 μ = 1)
    (hfi : ¬ HasNonconstantInnerFactor f) (hci : ¬ HasNonconstantInnerFactor (companion φ f))
    (hbound : ∀ᵐ t ∂μ, ‖g t‖ ≤ C * ‖f t‖) :
    ∀ᵐ t ∂μ, ‖g t‖ = ‖f t‖ := by
  have h₁ := hardy_div_of_no_inner hf.1 hg.1 hf0 hfne hfi hbound
  have hbound' : ∀ᵐ t ∂μ, ‖companion φ g t‖ ≤ C * ‖companion φ f t‖ := by
    filter_upwards [hbound] with t ht
    rw [norm_companion, norm_companion, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have h₂ := hardy_div_of_no_inner hf.2 hg.2 hc0 hcne hci hbound'
  have heq : (fun t => companion φ g t / companion φ f t) =ᵐ[μ]
      fun t => conj (g t / f t) := by
    filter_upwards [hcne] with t ht
    have hφt : fourier 1 t * φ t ≠ 0 := by
      intro h
      apply ht
      change star ((fourier 1 t * φ t) * f t) = 0
      rw [h, zero_mul, star_zero]
    simp only [companion, Complex.star_def, ← map_div₀]
    rw [mul_div_mul_left _ _ hφt]
  obtain ⟨c, hc⟩ := const_of_hardy_conj h₁ (hardy_congr heq h₂)
  have hgf : g =ᵐ[μ] c • f := by
    filter_upwards [hc, hfne] with t ht ht0
    exact (div_eq_iff ht0).mp ht
  have hcn : ‖c‖ = 1 := by
    have h := eLpNorm_congr_ae (p := 2) hgf
    rw [hgn, eLpNorm_const_smul, hfn, mul_one] at h
    simpa using congrArg ENNReal.toReal h.symm
  filter_upwards [hgf] with t ht
  rw [ht, Pi.smul_apply, norm_smul, hcn, one_mul]

private def HasMidpoint (φ f : Torus → ℂ) : Prop :=
  ∃ g₁ g₂ : Torus → ℂ,
    InToeplitzKernel φ g₁ ∧ InToeplitzKernel φ g₂ ∧
    eLpNorm g₁ 2 μ = 1 ∧ eLpNorm g₂ 2 μ = 1 ∧
    (∀ᵐ t ∂μ, ‖f t‖ ^ 2 = (‖g₁ t‖ ^ 2 + ‖g₂ t‖ ^ 2) / 2) ∧
    ¬ (∀ᵐ t ∂μ, ‖g₁ t‖ = ‖g₂ t‖)

private theorem inner_of_midpoint {φ f : Torus → ℂ}
    (hφ : ¬ (∀ᵐ t ∂μ, φ t = 0)) (hf : InToeplitzKernel φ f) (hfn : eLpNorm f 2 μ = 1)
    (hm : HasMidpoint φ f) : HasNonconstantInnerFactor f ∨
      HasNonconstantInnerFactor (companion φ f) := by
  classical
  by_contra hn
  have hf0 := nonzero_of_norm_one hfn
  have hfne := eventually_ne_zero_of_hardy hf.1 hf0
  have hc0 : ¬ (∀ᵐ t ∂μ, companion φ f t = 0) := by
    intro h
    apply hφ
    filter_upwards [h, hfne] with t ht ht0
    have he := congrArg norm ht
    rw [norm_companion, norm_zero] at he
    exact norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (norm_ne_zero_iff.mpr ht0))
  have hcne := eventually_ne_zero_of_hardy hf.2 hc0
  obtain ⟨g₁, g₂, hg₁, hg₂, hn₁, hn₂, hmid, hne⟩ := hm
  have hbounds : ∀ᵐ t ∂μ, ‖g₁ t‖ ≤ 2 * ‖f t‖ ∧ ‖g₂ t‖ ≤ 2 * ‖f t‖ := by
    filter_upwards [hmid] with t ht
    constructor <;> apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <;>
      nlinarith [sq_nonneg ‖g₁ t‖, sq_nonneg ‖g₂ t‖, sq_nonneg ‖f t‖]
  have hnorm (g : Torus → ℂ) (hg : InToeplitzKernel φ g) (hgn : eLpNorm g 2 μ = 1)
      (hb : ∀ᵐ t ∂μ, ‖g t‖ ≤ 2 * ‖f t‖) : ∀ᵐ t ∂μ, ‖g t‖ = ‖f t‖ :=
    norm_eq_of_no_inner hf hg hfne hcne hf0 hc0 hfn hgn
      (fun h => hn (.inl h)) (fun h => hn (.inr h)) hb
  apply hne
  filter_upwards [hnorm g₁ hg₁ hn₁ (hbounds.mono fun _ h => h.1),
    hnorm g₂ hg₂ hn₂ (hbounds.mono fun _ h => h.2)] with t h₁ h₂
  exact h₁.trans h₂.symm

private theorem kernel_add {φ f g : Torus → ℂ} (hf : InToeplitzKernel φ f)
    (hg : InToeplitzKernel φ g) : InToeplitzKernel φ (f + g) := by
  refine ⟨hardy_add hf.1 hg.1, ?_⟩
  have he : companion φ (f + g) = companion φ f + companion φ g := by
    funext t
    simp only [companion, Pi.add_apply, mul_add, star_add]
  rw [he]
  exact hardy_add hf.2 hg.2

private theorem kernel_smul {φ f : Torus → ℂ} (hf : InToeplitzKernel φ f) (c : ℂ) :
    InToeplitzKernel φ (c • f) := by
  refine ⟨hardy_smul hf.1 c, ?_⟩
  have he : companion φ (c • f) = conj c • companion φ f := by
    funext t
    simp only [companion, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul]
    ring
  rw [he]
  exact hardy_smul hf.2 _

private theorem norm_toLp_eq_one {f : Torus → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = 1 ↔ eLpNorm f 2 μ = 1 := by
  rw [Lp.norm_toLp, ENNReal.toReal_eq_one_iff]

private theorem exists_phase (w : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * w).re = 0 := by
  by_cases hw : w = 0
  · exact ⟨1, by simp [hw]⟩
  · refine ⟨Complex.I * (↑‖w‖ : ℂ) / w, ?_, ?_⟩
    · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]
    · rw [div_mul_cancel₀ _ hw]
      simp [Complex.mul_re]

-- A phase makes the sum and difference unit vectors. Their squared moduli differ
-- by the real part of the resulting cross term.
private theorem midpoint_of_inner_multiple {φ a b u : Torus → ℂ}
    (ha : InToeplitzKernel φ a) (hb : InToeplitzKernel φ b) (han : eLpNorm a 2 μ = 1)
    (hu : InHardyTwo u) (hun : ∀ᵐ t ∂μ, ‖u t‖ = 1)
    (huc : ¬ ∃ c : ℂ, ∀ᵐ t ∂μ, u t = c)
    (hFactor : ∀ᵐ t ∂μ, b t = u t * a t) : HasMidpoint φ a := by
  have hMod : ∀ᵐ t ∂μ, ‖b t‖ = ‖a t‖ := by
    filter_upwards [hFactor, hun] with t ht ht'
    rw [ht, norm_mul, ht', one_mul]
  let A := ha.1.1.toLp a
  let B := hb.1.1.toLp b
  have hAn : ‖A‖ = 1 := (norm_toLp_eq_one ha.1.1).mpr han
  have hBn : ‖B‖ = 1 := (norm_toLp_eq_one hb.1.1).mpr
    ((eLpNorm_congr_norm_ae hMod).trans han)
  let W := ⟪A, B⟫_ℂ
  obtain ⟨c, hc, hW⟩ := exists_phase W
  let d : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hd : ‖d‖ ^ 2 = 1 / 2 := by
    change ‖((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  let g (k : ℂ) : Torus → ℂ := d • (a + k • b)
  have hKg (k : ℂ) : InToeplitzKernel φ (g k) :=
    kernel_smul (kernel_add ha (kernel_smul hb k)) d
  have hng (k : ℂ) (hk : ‖k‖ = 1) (hr : (k * W).re = 0) :
      eLpNorm (g k) 2 μ = 1 := by
    let hkB := hb.1.1.const_smul k
    let hAB := ha.1.1.add hkB
    let h := hAB.const_smul d
    apply (norm_toLp_eq_one h).mp
    rw [MemLp.toLp_const_smul d hAB, MemLp.toLp_add ha.1.1 hkB,
      MemLp.toLp_const_smul k hb.1.1]
    change ‖d • (A + k • B)‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, norm_smul, mul_pow, hd, norm_add_sq (𝕜 := ℂ),
      inner_smul_right, RCLike.re_to_complex]
    change 1 / 2 * (‖A‖ ^ 2 + 2 * (k * W).re + ‖k • B‖ ^ 2) = 1
    rw [hr, hAn, norm_smul, hk, hBn]
    norm_num
  have hnegc : ‖-c‖ = 1 := by simpa only [norm_neg] using hc
  have hform (k : ℂ) (hk : ‖k‖ = 1) (t : Torus) :
      ‖g k t‖ ^ 2 = (‖a t‖ ^ 2 + 2 * (⟪a t, k • b t⟫_ℂ).re + ‖b t‖ ^ 2) / 2 := by
    change ‖d • (a t + k • b t)‖ ^ 2 = _
    rw [norm_smul, mul_pow, hd, norm_add_sq (𝕜 := ℂ), norm_smul, hk, one_mul,
      RCLike.re_to_complex]
    ring
  have hminus (t : Torus) :
      ‖g (-c) t‖ ^ 2 = (‖a t‖ ^ 2 - 2 * (⟪a t, c • b t⟫_ℂ).re + ‖b t‖ ^ 2) / 2 := by
    rw [hform (-c) hnegc, neg_smul, inner_neg_right, Complex.neg_re, sub_eq_add_neg, mul_neg]
  refine ⟨g c, g (-c), hKg c, hKg (-c), hng c hc hW,
    hng (-c) hnegc (by simp [neg_mul, hW]), ?_, ?_⟩
  · filter_upwards [hMod] with t ht
    rw [hform c hc, hminus, ht]
    ring
  · intro heq
    have hne := eventually_ne_zero_of_hardy ha.1 (nonzero_of_norm_one han)
    have hRe : ∀ᵐ t ∂μ, (c * u t).re = 0 := by
      filter_upwards [heq, hFactor, hne] with t ht ht' ht0
      have hCross : (⟪a t, c • b t⟫_ℂ).re = 0 := by
        have hsq := congrArg (fun r : ℝ => r ^ 2) ht
        rw [hform c hc, hminus] at hsq
        linarith
      have hCross' : ⟪a t, c • b t⟫_ℂ = (↑(‖a t‖ ^ 2) : ℂ) * (c * u t) := by
        rw [RCLike.inner_apply', smul_eq_mul, ht', Complex.ofReal_pow, ← Complex.conj_mul']
        ring
      rw [hCross', Complex.re_ofReal_mul] at hCross
      exact (mul_eq_zero.mp hCross).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr ht0))
    have hConj : -(c • u) =ᵐ[μ] fun t => conj ((c • u) t) := by
      filter_upwards [hRe] with t ht
      change -(c * u t) = conj (c * u t)
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.conj_re, ht, neg_zero]
      · simp only [Complex.neg_im, Complex.conj_im]
    have hNeg : InHardyTwo (-(c • u)) := by
      simpa only [neg_one_smul] using hardy_smul (hardy_smul hu c) (-1)
    obtain ⟨v, hConst⟩ := const_of_hardy_conj (hardy_smul hu c) (hardy_congr hConj hNeg)
    apply huc
    refine ⟨v / c, ?_⟩
    have hc0 : c ≠ 0 := by
      intro h
      simp [h] at hc
    filter_upwards [hConst] with t ht
    apply (eq_div_iff hc0).mpr
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (u t) c] using ht

private theorem mul_conj_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private theorem midpoint_of_inner {φ f : Torus → ℂ} (hf : InToeplitzKernel φ f)
    (hfn : eLpNorm f 2 μ = 1)
    (hi : HasNonconstantInnerFactor f ∨ HasNonconstantInnerFactor (companion φ f)) :
    HasMidpoint φ f := by
  rcases hi with ⟨u, a, hu, hun, huc, ha, hFactor⟩ | ⟨u, a, hu, hun, huc, ha, hFactor⟩
  · have huTop := memLp_top_of_bound hu.1.1 1 (hun.mono fun _ h => h.le)
    have hka : InToeplitzKernel φ a := by
      refine ⟨ha, hardy_congr ?_ (hardy_mul hu huTop hf.2)⟩
      filter_upwards [hFactor, hun] with t ht ht'
      calc
        u t * companion φ f t = (u t * conj (u t)) * companion φ a t := by
          simp only [companion, Complex.star_def, ht, map_mul]
          ring
        _ = companion φ a t := by rw [mul_conj_eq_one ht', one_mul]
    have hNorm : ∀ᵐ t ∂μ, ‖a t‖ = ‖f t‖ := by
      filter_upwards [hFactor, hun] with t ht ht'
      rw [ht, norm_mul, ht', one_mul]
    have han := (eLpNorm_congr_norm_ae hNorm).trans hfn
    obtain ⟨g₁, g₂, hg₁, hg₂, hn₁, hn₂, hmid, hne⟩ :=
      midpoint_of_inner_multiple hka hf han hu hun huc hFactor
    refine ⟨g₁, g₂, hg₁, hg₂, hn₁, hn₂, ?_, hne⟩
    filter_upwards [hmid, hNorm] with t ht ht'
    rw [← ht', ht]
  · have huTop := memLp_top_of_bound hu.1.1 1 (hun.mono fun _ h => h.le)
    let b : Torus → ℂ := fun t => u t * f t
    have hkb : InToeplitzKernel φ b := by
      refine ⟨hardy_mul hu huTop hf.1, hardy_congr ?_ ha⟩
      filter_upwards [hFactor, hun] with t ht ht'
      calc
        a t = conj (u t) * (u t * a t) := by
          rw [← mul_assoc, mul_comm (conj (u t)) (u t), mul_conj_eq_one ht', one_mul]
        _ = companion φ b t := by
          rw [← ht]
          simp only [b, companion, Complex.star_def, map_mul]
          ring
    exact midpoint_of_inner_multiple hf hkb hfn hu hun huc (Eventually.of_forall fun _ => rfl)


end

end ToeplitzExtremal

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06586.main := by
  intro φ f _ hφ hf hfn
  exact ⟨ToeplitzExtremal.inner_of_midpoint hφ hf hfn, ToeplitzExtremal.midpoint_of_inner hf hfn⟩
