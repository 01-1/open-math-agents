import OMAStatements.S_mo_160593

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal ENNReal

namespace OMA_mo_160593_aux

open OMA.S_mo_160593

private noncomputable def toComplexVec : ℝ × ℝ → ℂ :=
  fun p => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)

private lemma continuous_toComplexVec : Continuous toComplexVec := by
  unfold toComplexVec
  fun_prop

private lemma measurable_toComplexVec : Measurable toComplexVec :=
  continuous_toComplexVec.measurable

private noncomputable def halfGauss : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)

private instance : IsProbabilityMeasure halfGauss := by
  unfold halfGauss
  infer_instance

private lemma halfGauss_ne_zero_var : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num

private lemma complexStdNormal_eq_map :
    complexStdNormal = (halfGauss.prod halfGauss).map toComplexVec := rfl

private instance : IsProbabilityMeasure complexStdNormal := by
  rw [complexStdNormal_eq_map]
  exact Measure.isProbabilityMeasure_map measurable_toComplexVec.aemeasurable

private instance (n : ℕ) : IsProbabilityMeasure (complexStdNormalVec n) := by
  unfold complexStdNormalVec
  infer_instance

private lemma norm_sq_toComplexVec (p : ℝ × ℝ) :
    ‖toComplexVec p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have h1 : ‖toComplexVec p‖ ^ 2 = Complex.normSq (toComplexVec p) := by
    rw [sq, Complex.norm_mul_self_eq_normSq]
  rw [h1]
  simp [toComplexVec, Complex.normSq_apply]
  ring

private lemma integrable_pow_halfGauss (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) halfGauss := by
  have hk : MemLp (id : ℝ → ℝ) (k : ℝ≥0) halfGauss := memLp_id_gaussianReal k
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [integrable_const (1 : ℝ)]
  · have hnorm : Integrable (fun x : ℝ => ‖x‖ ^ (k : ℝ)) halfGauss :=
      hk.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk0) ENNReal.coe_ne_top
    have hpow : Integrable (fun x : ℝ => |x| ^ k) halfGauss := by
      refine hnorm.congr (ae_of_all _ fun x => ?_)
      simp [Real.norm_eq_abs, Real.rpow_natCast]
    exact hpow.mono' (by fun_prop) (ae_of_all _ fun x => by
      simp [Real.norm_eq_abs])

private lemma integrable_norm_sq_complexStdNormal :
    Integrable (fun z : ℂ => ‖z‖ ^ 2) complexStdNormal := by
  rw [complexStdNormal_eq_map,
    integrable_map_measure (by fun_prop) measurable_toComplexVec.aemeasurable]
  have h : (fun z : ℂ => ‖z‖ ^ 2) ∘ toComplexVec = fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by
    ext p
    exact norm_sq_toComplexVec p
  rw [h]
  exact ((integrable_pow_halfGauss 2).comp_fst halfGauss).add
    ((integrable_pow_halfGauss 2).comp_snd halfGauss)

private lemma integrable_norm_pow_four_complexStdNormal :
    Integrable (fun z : ℂ => ‖z‖ ^ 4) complexStdNormal := by
  rw [complexStdNormal_eq_map,
    integrable_map_measure (by fun_prop) measurable_toComplexVec.aemeasurable]
  have h : (fun z : ℂ => ‖z‖ ^ 4) ∘ toComplexVec =
      fun p : ℝ × ℝ => p.1 ^ 4 + 2 * (p.1 ^ 2 * p.2 ^ 2) + p.2 ^ 4 := by
    ext p
    dsimp [Function.comp_def]
    calc ‖toComplexVec p‖ ^ 4 = (‖toComplexVec p‖ ^ 2) ^ 2 := by ring
      _ = (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by rw [norm_sq_toComplexVec]
      _ = p.1 ^ 4 + 2 * (p.1 ^ 2 * p.2 ^ 2) + p.2 ^ 4 := by ring
  rw [h]
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 4) (halfGauss.prod halfGauss) :=
    (integrable_pow_halfGauss 4).comp_fst halfGauss
  have h2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 4) (halfGauss.prod halfGauss) :=
    (integrable_pow_halfGauss 4).comp_snd halfGauss
  have h12 : Integrable (fun p : ℝ × ℝ => 2 * (p.1 ^ 2 * p.2 ^ 2)) (halfGauss.prod halfGauss) :=
    ((integrable_pow_halfGauss 2).mul_prod (integrable_pow_halfGauss 2)).const_mul 2
  exact (h1.add h12).add h2

private lemma integrable_norm_sq_sub_one_sq_complexStdNormal :
    Integrable (fun z : ℂ => (‖z‖ ^ 2 - 1) ^ 2) complexStdNormal := by
  have h : (fun z : ℂ => (‖z‖ ^ 2 - 1) ^ 2) =
      fun z => ‖z‖ ^ 4 - 2 * ‖z‖ ^ 2 + 1 := by
    ext z
    ring
  rw [h]
  exact ((integrable_norm_pow_four_complexStdNormal).sub
    (integrable_norm_sq_complexStdNormal.const_mul 2)).add (integrable_const 1)

private lemma integrable_id_complexStdNormal :
    Integrable (fun z : ℂ => z) complexStdNormal := by
  have h1 : Integrable (fun z : ℂ => 1 + ‖z‖ ^ 2) complexStdNormal :=
    (integrable_const 1).add integrable_norm_sq_complexStdNormal
  refine h1.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

private lemma integrable_star_complexStdNormal :
    Integrable (fun z : ℂ => star z) complexStdNormal := by
  have h1 : Integrable (fun z : ℂ => 1 + ‖z‖ ^ 2) complexStdNormal :=
    (integrable_const 1).add integrable_norm_sq_complexStdNormal
  refine h1.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp only [RCLike.star_def, Complex.norm_conj]
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

private lemma integrable_norm_sq_complex_complexStdNormal :
    Integrable (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) complexStdNormal := by
  exact integrable_norm_sq_complexStdNormal.ofReal

private lemma integrable_norm_pow_four_complex_complexStdNormal :
    Integrable (fun z : ℂ => ((‖z‖ ^ 4 : ℝ) : ℂ)) complexStdNormal := by
  exact integrable_norm_pow_four_complexStdNormal.ofReal

private lemma integrable_norm_sq_mul_id_complexStdNormal :
    Integrable (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ) * z) complexStdNormal := by
  have h1 : Integrable (fun z : ℂ => 1 + ‖z‖ ^ 4) complexStdNormal :=
    (integrable_const 1).add integrable_norm_pow_four_complexStdNormal
  refine h1.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖)]
  nlinarith [sq_nonneg (‖z‖ ^ 2 * ‖z‖ - 1), sq_nonneg (‖z‖ - 1), norm_nonneg z]

private lemma integrable_norm_sq_mul_star_complexStdNormal :
    Integrable (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ) * star z) complexStdNormal := by
  have h1 : Integrable (fun z : ℂ => 1 + ‖z‖ ^ 4) complexStdNormal :=
    (integrable_const 1).add integrable_norm_pow_four_complexStdNormal
  refine h1.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖),
    RCLike.star_def, Complex.norm_conj]
  nlinarith [sq_nonneg (‖z‖ ^ 2 * ‖z‖ - 1), sq_nonneg (‖z‖ - 1), norm_nonneg z]

private lemma integral_id_halfGauss : ∫ x : ℝ, x ∂halfGauss = 0 := by
  unfold halfGauss
  exact integral_id_gaussianReal

private lemma integral_sq_halfGauss : ∫ x : ℝ, x ^ 2 ∂halfGauss = 1 / 2 := by
  have hv : Var[id; halfGauss] = ∫ x : ℝ, x ^ 2 ∂halfGauss :=
    variance_of_integral_eq_zero measurable_id'.aemeasurable integral_id_halfGauss
  rw [← hv]
  unfold halfGauss
  rw [variance_id_gaussianReal]
  norm_num

private lemma integral_norm_sq_complexStdNormal :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂complexStdNormal = 1 := by
  rw [complexStdNormal_eq_map,
    integral_map measurable_toComplexVec.aemeasurable (by fun_prop)]
  have h : (fun p : ℝ × ℝ => ‖toComplexVec p‖ ^ 2) = fun p => p.1 ^ 2 + p.2 ^ 2 := by
    ext p
    exact norm_sq_toComplexVec p
  rw [h, integral_add ((integrable_pow_halfGauss 2).comp_fst halfGauss)
      ((integrable_pow_halfGauss 2).comp_snd halfGauss)]
  have hf : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(halfGauss.prod halfGauss) = ∫ x : ℝ, x ^ 2 ∂halfGauss := by
    simpa using integral_fun_fst (μ := halfGauss) (ν := halfGauss) (fun x : ℝ => x ^ 2)
  have hs : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(halfGauss.prod halfGauss) = ∫ y : ℝ, y ^ 2 ∂halfGauss := by
    simpa using integral_fun_snd (μ := halfGauss) (ν := halfGauss) (fun y : ℝ => y ^ 2)
  rw [hf, hs, integral_sq_halfGauss]
  norm_num

private lemma integral_norm_sq_complex_complexStdNormal :
    ∫ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) ∂complexStdNormal = 1 := by
  have h := Complex.ofRealCLM.integral_comp_comm integrable_norm_sq_complexStdNormal
  simp only [Complex.ofRealCLM_apply] at h
  rw [h, integral_norm_sq_complexStdNormal]
  norm_num

private lemma integral_id_complexStdNormal :
    ∫ z : ℂ, z ∂complexStdNormal = 0 := by
  rw [complexStdNormal_eq_map,
    integral_map measurable_toComplexVec.aemeasurable (by fun_prop)]
  have hid : Integrable (fun x : ℝ => x) halfGauss :=
    (integrable_pow_halfGauss 1).congr (ae_of_all _ fun x => by simp)
  have hp1 : Integrable (fun x : ℝ => (x : ℂ)) halfGauss := hid.ofReal
  have h1 : Integrable (fun p : ℝ × ℝ => (p.1 : ℂ)) (halfGauss.prod halfGauss) :=
    hp1.comp_fst halfGauss
  have h2 : Integrable (fun p : ℝ × ℝ => Complex.I * (p.2 : ℂ)) (halfGauss.prod halfGauss) :=
    (hp1.comp_snd halfGauss).const_mul Complex.I
  unfold toComplexVec
  rw [integral_add h1 h2, integral_const_mul]
  have hc := Complex.ofRealCLM.integral_comp_comm hid
  simp only [Complex.ofRealCLM_apply] at hc
  have hf : ∫ p : ℝ × ℝ, (p.1 : ℂ) ∂(halfGauss.prod halfGauss) =
      ((∫ x : ℝ, x ∂halfGauss : ℝ) : ℂ) := by
    have hf1 : ∫ p : ℝ × ℝ, (p.1 : ℂ) ∂(halfGauss.prod halfGauss) =
        ∫ x : ℝ, (x : ℂ) ∂halfGauss := by
      simpa using integral_fun_fst (μ := halfGauss) (ν := halfGauss) (fun x : ℝ => (x : ℂ))
    rw [hf1, hc]
  have hs : ∫ p : ℝ × ℝ, (p.2 : ℂ) ∂(halfGauss.prod halfGauss) =
      ((∫ y : ℝ, y ∂halfGauss : ℝ) : ℂ) := by
    have hs1 : ∫ p : ℝ × ℝ, (p.2 : ℂ) ∂(halfGauss.prod halfGauss) =
        ∫ y : ℝ, (y : ℂ) ∂halfGauss := by
      simpa using integral_fun_snd (μ := halfGauss) (ν := halfGauss) (fun y : ℝ => (y : ℂ))
    rw [hs1, hc]
  rw [hf, hs, integral_id_halfGauss]
  simp

private lemma integral_star_complexStdNormal :
    ∫ z : ℂ, star z ∂complexStdNormal = 0 := by
  have h : ∫ z : ℂ, star z ∂complexStdNormal = star (∫ z : ℂ, z ∂complexStdNormal) := by
    simpa [RCLike.star_def] using
      (integral_conj (μ := complexStdNormal) (f := fun z : ℂ => z))
  rw [h, integral_id_complexStdNormal, star_zero]

private def basisMat (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i' j' => if i' = i ∧ j' = j then 1 else 0

private lemma sampleMatrix_eq_sum (n : ℕ) [NeZero n] (a : Fin n → ℂ) :
    sampleMatrix n a =
      ∑ i : Fin n, ∑ j : Fin n,
        (((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) • basisMat n i j := by
  ext i' j'
  simp only [sampleMatrix, basisMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · simp [mul_assoc]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hj; exact (hj (Finset.mem_univ j')).elim
  · intro i _ hi
    rw [Finset.sum_eq_zero]
    intro j _
    simp [Ne.symm hi]
  · intro hi; exact (hi (Finset.mem_univ i')).elim

private lemma entry_integrable_and_integral (n : ℕ) [NeZero n] (i j : Fin n) :
    Integrable (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j))
      (complexStdNormalVec n) ∧
    ∫ a : Fin n → ℂ, ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j) ∂(complexStdNormalVec n) =
      if i = j then
        if i = 0 then ∫ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) ∂complexStdNormal else 1
      else 0 := by
  unfold complexStdNormalVec
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0
    · subst hi0
      let f : Fin n → ℂ → ℂ := fun k z => if k = 0 then ((‖z‖ ^ 4 : ℝ) : ℂ) else 1
      have hf_int : ∀ k, Integrable (f k) complexStdNormal := fun k => by
        dsimp [f]
        split_ifs
        · exact integrable_norm_pow_four_complex_complexStdNormal
        · exact integrable_const 1
      have hprod : (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a 0 * star (a 0)) =
          fun a => ∏ k : Fin n, f k (a k) := by
        ext a
        have hmul : a 0 * star (a 0) = ((‖a 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq]
          norm_cast
          ring
        have h4 : ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a 0 * star (a 0) = ((‖a 0‖ ^ 4 : ℝ) : ℂ) := by
          calc ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a 0 * star (a 0)
              = ((‖a 0‖ ^ 2 : ℝ) : ℂ) * (a 0 * star (a 0)) := by ring
            _ = ((‖a 0‖ ^ 2 : ℝ) : ℂ) * ((‖a 0‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
            _ = ((‖a 0‖ ^ 4 : ℝ) : ℂ) := by norm_cast; ring
        rw [h4, Finset.prod_eq_single 0]
        · simp [f]
        · intro k _ hk; simp [f, hk]
        · intro hk; exact (hk (Finset.mem_univ 0)).elim
      rw [hprod]
      refine ⟨Integrable.fintype_prod hf_int, ?_⟩
      rw [integral_fintype_prod_eq_prod f]
      rw [Finset.prod_eq_single 0]
      · simp [f]
      · intro k _ hk; simp [f, hk]
      · intro hk; exact (hk (Finset.mem_univ 0)).elim
    · let f : Fin n → ℂ → ℂ := fun k z =>
        if k = 0 then ((‖z‖ ^ 2 : ℝ) : ℂ) else if k = i then ((‖z‖ ^ 2 : ℝ) : ℂ) else 1
      have hf_int : ∀ k, Integrable (f k) complexStdNormal := fun k => by
        dsimp [f]
        split_ifs
        · exact integrable_norm_sq_complex_complexStdNormal
        · exact integrable_norm_sq_complex_complexStdNormal
        · exact integrable_const 1
      have hprod : (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a i)) =
          fun a => ∏ k : Fin n, f k (a k) := by
        ext a
        have hmul : a i * star (a i) = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq]
          norm_cast
          ring
        rw [mul_assoc, hmul]
        have h0i : ({0, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset h0i (fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [f, hk.1, hk.2])]
        rw [Finset.prod_pair (Ne.symm hi0)]
        simp [f, hi0]
      rw [hprod]
      refine ⟨Integrable.fintype_prod hf_int, ?_⟩
      rw [integral_fintype_prod_eq_prod f]
      have h0i : ({0, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset h0i (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [f, hk.1, hk.2])]
      rw [Finset.prod_pair (Ne.symm hi0)]
      simp only [f, hi0, ↓reduceIte, integral_norm_sq_complex_complexStdNormal, mul_one]
  · by_cases hi0 : i = 0
    · subst hi0
      have hj0 : j ≠ 0 := Ne.symm hij
      let f : Fin n → ℂ → ℂ := fun k z =>
        if k = 0 then ((‖z‖ ^ 2 : ℝ) : ℂ) * z else if k = j then star z else 1
      have hf_int : ∀ k, Integrable (f k) complexStdNormal := fun k => by
        dsimp [f]
        split_ifs
        · exact integrable_norm_sq_mul_id_complexStdNormal
        · exact integrable_star_complexStdNormal
        · exact integrable_const 1
      have hprod : (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a 0 * star (a j)) =
          fun a => ∏ k : Fin n, f k (a k) := by
        ext a
        have h0j : ({0, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset h0j (fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [f, hk.1, hk.2])]
        rw [Finset.prod_pair (Ne.symm hj0)]
        simp [f, hj0]
      rw [hprod]
      refine ⟨Integrable.fintype_prod hf_int, ?_⟩
      rw [integral_fintype_prod_eq_prod f]
      simp only [hij, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp only [f, hj0, ↓reduceIte, integral_star_complexStdNormal])
    · by_cases hj0 : j = 0
      · subst hj0
        let f : Fin n → ℂ → ℂ := fun k z =>
          if k = 0 then ((‖z‖ ^ 2 : ℝ) : ℂ) * star z else if k = i then z else 1
        have hf_int : ∀ k, Integrable (f k) complexStdNormal := fun k => by
          dsimp [f]
          split_ifs
          · exact integrable_norm_sq_mul_star_complexStdNormal
          · exact integrable_id_complexStdNormal
          · exact integrable_const 1
        have hprod : (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a 0)) =
            fun a => ∏ k : Fin n, f k (a k) := by
          ext a
          have h0i : ({0, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_subset h0i (fun k _ hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [f, hk.1, hk.2])]
          rw [Finset.prod_pair (Ne.symm hi0)]
          simp [f, hi0]
          ring
        rw [hprod]
        refine ⟨Integrable.fintype_prod hf_int, ?_⟩
        rw [integral_fintype_prod_eq_prod f]
        simp only [hij, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp [f, hi0, integral_id_complexStdNormal])
      · let f : Fin n → ℂ → ℂ := fun k z =>
          if k = 0 then ((‖z‖ ^ 2 : ℝ) : ℂ)
          else if k = i then z
          else if k = j then star z
          else 1
        have hf_int : ∀ k, Integrable (f k) complexStdNormal := fun k => by
          dsimp [f]
          split_ifs
          · exact integrable_norm_sq_complex_complexStdNormal
          · exact integrable_id_complexStdNormal
          · exact integrable_star_complexStdNormal
          · exact integrable_const 1
        have hprod : (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) =
            fun a => ∏ k : Fin n, f k (a k) := by
          ext a
          have h0ij : ({0, i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_subset h0ij (fun k _ hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [f, hk.1, hk.2.1, hk.2.2])]
          rw [Finset.prod_insert (by simp [Ne.symm hi0, Ne.symm hj0]),
            Finset.prod_pair hij]
          simp [f, hi0, hj0, Ne.symm hij]
          ring
        rw [hprod]
        refine ⟨Integrable.fintype_prod hf_int, ?_⟩
        rw [integral_fintype_prod_eq_prod f]
        simp only [hij, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp [f, hi0, integral_id_complexStdNormal])

private noncomputable def fourthMomentC : ℂ :=
  ∫ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) ∂complexStdNormal

private lemma norm_expMat_le (n : ℕ) [NeZero n] :
    ‖∫ a : Fin n → ℂ, sampleMatrix n a ∂(complexStdNormalVec n)‖ ≤
      max ‖fourthMomentC‖ 1 := by
  have heq : (fun a : Fin n → ℂ => sampleMatrix n a) =
      fun a => ∑ i : Fin n, ∑ j : Fin n,
        (((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) • basisMat n i j := by
    ext a i' j'
    rw [sampleMatrix_eq_sum]
  rw [heq]
  have hint : ∀ i j : Fin n, Integrable
      (fun a : Fin n → ℂ => (((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) • basisMat n i j)
      (complexStdNormalVec n) := fun i j =>
    (entry_integrable_and_integral n i j).1.smul_const (basisMat n i j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have hsum : (∑ i : Fin n, ∫ a : Fin n → ℂ, ∑ j : Fin n,
        (((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) • basisMat n i j ∂(complexStdNormalVec n)) =
      Matrix.diagonal (fun i : Fin n => if i = 0 then fourthMomentC else (1 : ℂ)) := by
    have hinner : ∀ i : Fin n, (∫ a : Fin n → ℂ, ∑ j : Fin n,
          (((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) • basisMat n i j ∂(complexStdNormalVec n)) =
        ∑ j : Fin n, (∫ a : Fin n → ℂ,
          ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j) ∂(complexStdNormalVec n)) • basisMat n i j := by
      intro i
      rw [integral_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_smul_const
        (fun a : Fin n → ℂ => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * a i * star (a j)) (basisMat n i j)
    simp_rw [hinner]
    ext i' j'
    simp only [Matrix.sum_apply, Matrix.smul_apply, basisMat, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp only [and_self, ↓reduceIte, (entry_integrable_and_integral n i' j').2]
        by_cases h : i' = j'
        · subst h; simp [fourthMomentC]
        · simp [h]
      · intro j _ hj
        simp [Ne.symm hj]
      · intro hj; exact (hj (Finset.mem_univ j')).elim
    · intro i _ hi
      rw [Finset.sum_eq_zero]
      intro j _
      simp [Ne.symm hi]
    · intro hi; exact (hi (Finset.mem_univ i')).elim
  rw [hsum, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
  intro i
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

private lemma complexStdNormal_tail_ge (t : ℝ) (ht : 1 ≤ t) :
    ENNReal.ofReal
      ((2 * Real.sqrt t)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t)) ≤
      complexStdNormal {z : ℂ | t ≤ ‖z‖ ^ 2} := by
  let u : ℝ := Real.sqrt t
  let v : ℝ := u + (2 * u)⁻¹
  have hu1 : 1 ≤ u := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_sq : u ^ 2 = t := Real.sq_sqrt (le_trans zero_le_one ht)
  have huv : u ≤ v := by
    dsimp [v]
    linarith [inv_nonneg.mpr (by linarith : 0 ≤ 2 * u)]
  have hsub_real : Set.Icc u v ⊆ {x : ℝ | t ≤ x ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq]
    calc t = u ^ 2 := hu_sq.symm
      _ ≤ x ^ 2 := by nlinarith [hx.1, hu_pos]
  have hsub_prod : Set.Icc u v ×ˢ (Set.univ : Set ℝ) ⊆
      toComplexVec ⁻¹' {z : ℂ | t ≤ ‖z‖ ^ 2} := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_sq_toComplexVec]
    have h1 : t ≤ p.1 ^ 2 := hsub_real hp.1
    linarith [sq_nonneg p.2]
  calc ENNReal.ofReal
        ((2 * Real.sqrt t)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t))
      ≤ halfGauss (Set.Icc u v) := by
        unfold halfGauss
        rw [gaussianReal_apply_eq_integral 0 halfGauss_ne_zero_var]
        apply ENNReal.ofReal_le_ofReal
        have h_const_int : ∫ _x in Set.Icc u v,
            ((Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t)) =
            (v - u) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le huv]
        have hlen : (2 * Real.sqrt t)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t) =
            (v - u) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t)) := by
          dsimp [v, u]
          ring
        rw [hlen, ← h_const_int]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).integrableOn measurableSet_Icc ?_
        intro x hx
        have hx_sq : x ^ 2 ≤ t + 2 := by
          have hv2 : v ^ 2 ≤ t + 2 := by
            have hinv : (2 * u)⁻¹ ^ 2 ≤ 1 := by
              rw [inv_pow]
              apply inv_le_one_of_one_le₀
              nlinarith
            calc v ^ 2 = u ^ 2 + 1 + (2 * u)⁻¹ ^ 2 := by
                  dsimp [v]
                  field_simp
                  ring
              _ = t + 1 + (2 * u)⁻¹ ^ 2 := by rw [hu_sq]
              _ ≤ t + 1 + 1 := by linarith
              _ = t + 2 := by ring
          nlinarith [hx.1, hx.2, hu_pos]
        have hpdf : gaussianPDFReal 0 (1 / 2 : ℝ≥0) x =
            (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
          simp [gaussianPDFReal]
          field_simp
        rw [hpdf]
        have hexp : Real.exp (-2) * Real.exp (-t) ≤ Real.exp (-x ^ 2) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          linarith
        have hsqrt_nonneg : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
        calc (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t)
            = (Real.sqrt Real.pi)⁻¹ * (Real.exp (-2) * Real.exp (-t)) := by ring
          _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) :=
              mul_le_mul_of_nonneg_left hexp hsqrt_nonneg
    _ = (halfGauss.prod halfGauss) (Set.Icc u v ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ (halfGauss.prod halfGauss) (toComplexVec ⁻¹' {z : ℂ | t ≤ ‖z‖ ^ 2}) :=
        measure_mono hsub_prod
    _ = complexStdNormal {z : ℂ | t ≤ ‖z‖ ^ 2} := by
        rw [complexStdNormal_eq_map, Measure.map_apply measurable_toComplexVec]
        exact measurableSet_le measurable_const (continuous_norm.pow 2).measurable

private noncomputable def varNormSq : ℝ :=
  ∫ z : ℂ, (‖z‖ ^ 2 - 1) ^ 2 ∂complexStdNormal

private lemma varNormSq_nonneg : 0 ≤ varNormSq :=
  integral_nonneg fun _ => sq_nonneg _

private lemma chebyshev_rest (k' : ℕ) (hk3 : 3 ≤ k') (hkV : 18 * varNormSq ≤ (k' : ℝ)) :
    (1 / 2 : ℝ≥0∞) ≤ (Measure.pi fun _ : Fin k' => complexStdNormal)
      {b : Fin k' → ℂ | ((k' + 1 : ℕ) : ℝ) / 2 ≤ ∑ j : Fin k', ‖b j‖ ^ 2} := by
  let μ : Measure (Fin k' → ℂ) := Measure.pi fun _ : Fin k' => complexStdNormal
  have : IsProbabilityMeasure μ := by infer_instance
  let Y : (Fin k' → ℂ) → ℝ := fun b => ∑ j : Fin k', (‖b j‖ ^ 2 - 1)
  have hY_sq_int_val : ∫ b, (Y b) ^ 2 ∂μ = (k' : ℝ) * varNormSq := by
    have hY_sq : (fun b => (Y b) ^ 2) = fun b =>
        ∑ i : Fin k', ∑ j : Fin k', (‖b i‖ ^ 2 - 1) * (‖b j‖ ^ 2 - 1) := by
      ext b
      dsimp [Y]
      rw [sq, Finset.sum_mul_sum]
    have hterm_int : ∀ i j : Fin k',
        Integrable (fun b : Fin k' → ℂ => (‖b i‖ ^ 2 - 1) * (‖b j‖ ^ 2 - 1)) μ ∧
        ∫ b : Fin k' → ℂ, (‖b i‖ ^ 2 - 1) * (‖b j‖ ^ 2 - 1) ∂μ =
          if i = j then varNormSq else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        let f : Fin k' → ℂ → ℝ := fun m z => if m = i then (‖z‖ ^ 2 - 1) ^ 2 else 1
        have hf : ∀ m, Integrable (f m) complexStdNormal := fun m => by
          dsimp [f]
          split_ifs
          · exact integrable_norm_sq_sub_one_sq_complexStdNormal
          · exact integrable_const 1
        have hprod : (fun b : Fin k' → ℂ => (‖b i‖ ^ 2 - 1) * (‖b i‖ ^ 2 - 1)) =
            fun b => ∏ m : Fin k', f m (b m) := by
          ext b
          rw [Finset.prod_eq_single i]
          · simp [f, sq]
          · intro m _ hm; simp [f, hm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hprod]
        refine ⟨Integrable.fintype_prod hf, ?_⟩
        rw [integral_fintype_prod_eq_prod f, Finset.prod_eq_single i]
        · simp [f, varNormSq]
        · intro m _ hm; simp [f, hm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · let f : Fin k' → ℂ → ℝ := fun m z =>
          if m = i then ‖z‖ ^ 2 - 1 else if m = j then ‖z‖ ^ 2 - 1 else 1
        have hf : ∀ m, Integrable (f m) complexStdNormal := fun m => by
          dsimp [f]
          split_ifs
          · exact integrable_norm_sq_complexStdNormal.sub (integrable_const 1)
          · exact integrable_norm_sq_complexStdNormal.sub (integrable_const 1)
          · exact integrable_const 1
        have hprod : (fun b : Fin k' → ℂ => (‖b i‖ ^ 2 - 1) * (‖b j‖ ^ 2 - 1)) =
            fun b => ∏ m : Fin k', f m (b m) := by
          ext b
          have hij_sub : ({i, j} : Finset (Fin k')) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_subset hij_sub (fun m _ hm => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            simp [f, hm.1, hm.2])]
          rw [Finset.prod_pair hij]
          simp [f]
        rw [hprod]
        refine ⟨Integrable.fintype_prod hf, ?_⟩
        rw [integral_fintype_prod_eq_prod f]
        simp only [hij, ↓reduceIte]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [f, integral_sub integrable_norm_sq_complexStdNormal (integrable_const 1),
          integral_norm_sq_complexStdNormal]
    rw [hY_sq, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hterm_int i j).1]
    simp_rw [integral_finsetSum _ fun j _ => (hterm_int _ j).1, (hterm_int _ _).2]
    simp
  have hY_sq_int : Integrable (fun b : Fin k' → ℂ => (Y b) ^ 2) μ := by
    have hY_sq : (fun b => (Y b) ^ 2) = fun b =>
        ∑ i : Fin k', ∑ j : Fin k', (‖b i‖ ^ 2 - 1) * (‖b j‖ ^ 2 - 1) := by
      ext b; dsimp [Y]; rw [sq, Finset.sum_mul_sum]
    rw [hY_sq]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      let f : Fin k' → ℂ → ℝ := fun m z => if m = i then (‖z‖ ^ 2 - 1) ^ 2 else 1
      have hprod : (fun b : Fin k' → ℂ => (‖b i‖ ^ 2 - 1) * (‖b i‖ ^ 2 - 1)) =
          fun b => ∏ m : Fin k', f m (b m) := by
        ext b
        rw [Finset.prod_eq_single i]
        · simp [f, sq]
        · intro m _ hm; simp [f, hm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hprod]
      exact Integrable.fintype_prod fun m => by
        dsimp [f]
        split_ifs
        · exact integrable_norm_sq_sub_one_sq_complexStdNormal
        · exact integrable_const 1
    · let f : Fin k' → ℂ → ℝ := fun m z =>
        if m = i then ‖z‖ ^ 2 - 1 else if m = j then ‖z‖ ^ 2 - 1 else 1
      have hprod : (fun b : Fin k' → ℂ => (‖b i‖ ^ 2 - 1) * (‖b j‖ ^ 2 - 1)) =
          fun b => ∏ m : Fin k', f m (b m) := by
        ext b
        rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin k'))) (fun m _ hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [f, hm.1, hm.2])]
        rw [Finset.prod_pair hij]
        simp [f]
      rw [hprod]
      exact Integrable.fintype_prod fun m => by
        dsimp [f]
        split_ifs
        · exact integrable_norm_sq_complexStdNormal.sub (integrable_const 1)
        · exact integrable_norm_sq_complexStdNormal.sub (integrable_const 1)
        · exact integrable_const 1
  let bad : Set (Fin k' → ℂ) :=
    {b : Fin k' → ℂ | ∑ j : Fin k', ‖b j‖ ^ 2 < ((k' + 1 : ℕ) : ℝ) / 2}
  have hbad_meas : MeasurableSet bad :=
    measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (continuous_norm.comp (continuous_apply j)).pow 2 |>.measurable) measurable_const
  have hbound : ((k' : ℝ) ^ 2 / 9) * (μ bad).toReal ≤ (k' : ℝ) * varNormSq := by
    have hk_pos : (0 : ℝ) < k' := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hk3)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun b => sq_nonneg (Y b)) hY_sq_int ((k' : ℝ) ^ 2 / 9)
    have hsub : bad ⊆ {b : Fin k' → ℂ | (k' : ℝ) ^ 2 / 9 ≤ (Y b) ^ 2} := by
      intro b hb
      simp only [bad, Set.mem_ofPred_eq] at hb ⊢
      have hY_val : Y b = (∑ j : Fin k', ‖b j‖ ^ 2) - (k' : ℝ) := by
        simp [Y, Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fin]
      have hk3r : (3 : ℝ) ≤ k' := by exact_mod_cast hk3
      have hneg : (k' : ℝ) / 3 ≤ -Y b := by
        rw [hY_val]
        have hcast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hb
        linarith
      nlinarith
    calc ((k' : ℝ) ^ 2 / 9) * (μ bad).toReal
        ≤ ((k' : ℝ) ^ 2 / 9) * (μ {b | (k' : ℝ) ^ 2 / 9 ≤ (Y b) ^ 2}).toReal :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)) (by positivity)
      _ ≤ ∫ b, (Y b) ^ 2 ∂μ := hmarkov
      _ = (k' : ℝ) * varNormSq := hY_sq_int_val
  have hbad_le : μ bad ≤ (1 / 2 : ℝ≥0∞) := by
    have hk_pos : (0 : ℝ) < k' := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hk3)
    have htoReal : (μ bad).toReal ≤ 1 / 2 := by
      have h1 : ((k' : ℝ) ^ 2 / 9) * (μ bad).toReal ≤ ((k' : ℝ) ^ 2 / 9) * (1 / 2) := by
        calc ((k' : ℝ) ^ 2 / 9) * (μ bad).toReal ≤ (k' : ℝ) * varNormSq := hbound
          _ ≤ ((k' : ℝ) ^ 2 / 9) * (1 / 2) := by nlinarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    calc μ bad = ENNReal.ofReal (μ bad).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal htoReal
      _ = (1 / 2 : ℝ≥0∞) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
  have hcompl : {b : Fin k' → ℂ | ((k' + 1 : ℕ) : ℝ) / 2 ≤ ∑ j : Fin k', ‖b j‖ ^ 2} = badᶜ := by
    ext b
    simp [bad]
  rw [hcompl, measure_compl hbad_meas (measure_ne_top μ _), measure_univ]
  have h12 : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) = 1 / 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by simp)]
    norm_num
  calc (1 / 2 : ℝ≥0∞) = 1 - (1 / 2 : ℝ≥0∞) := h12.symm
    _ ≤ 1 - μ bad := tsub_le_tsub_left hbad_le 1

private lemma goodVec_prob_ge (k' : ℕ) (hk3 : 3 ≤ k') (hkV : 18 * varNormSq ≤ (k' : ℝ))
    (ht : 1 ≤ Real.log ((k' + 1 : ℕ) : ℝ) / 2) :
    ENNReal.ofReal
      (((2 * Real.sqrt (Real.log ((k' + 1 : ℕ) : ℝ) / 2))⁻¹ *
        (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) *
        Real.exp (-(Real.log ((k' + 1 : ℕ) : ℝ) / 2))) * (1 / 2)) ≤
      complexStdNormalVec (k' + 1)
        {a : Fin (k' + 1) → ℂ |
          Real.log ((k' + 1 : ℕ) : ℝ) / 2 ≤ ‖a 0‖ ^ 2 ∧
          ((k' + 1 : ℕ) : ℝ) / 2 ≤ ∑ j : Fin (k' + 1), ‖a j‖ ^ 2} := by
  let n := k' + 1
  let t := Real.log (n : ℝ) / 2
  let S₀ : Set ℂ := {z : ℂ | t ≤ ‖z‖ ^ 2}
  let S₁ : Set (Fin k' → ℂ) := {b : Fin k' → ℂ | (n : ℝ) / 2 ≤ ∑ j : Fin k', ‖b j‖ ^ 2}
  let G : Set (Fin n → ℂ) := {a : Fin n → ℂ | t ≤ ‖a 0‖ ^ 2 ∧ (n : ℝ) / 2 ≤ ∑ j : Fin n, ‖a j‖ ^ 2}
  let mp := measurePreserving_piFinSuccAbove (fun _ : Fin n => complexStdNormal) (0 : Fin n)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℂ) (0 : Fin n)
  have hsub : e ⁻¹' (S₀ ×ˢ S₁) ⊆ G := by
    intro a ha
    simp only [Set.mem_preimage, Set.mem_prod, S₀, S₁, Set.mem_ofPred_eq, e,
      MeasurableEquiv.piFinSuccAbove_apply] at ha
    refine ⟨ha.1, ?_⟩
    rw [Fin.sum_univ_succ]
    have ha2 : (n : ℝ) / 2 ≤ ∑ i : Fin k', ‖a i.succ‖ ^ 2 := ha.2
    linarith [sq_nonneg ‖a 0‖]
  have hS₀ : MeasurableSet S₀ := measurableSet_le measurable_const (continuous_norm.pow 2).measurable
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _ => (continuous_norm.comp (continuous_apply j)).pow 2 |>.measurable)
  have hmp_eq : complexStdNormalVec n (e ⁻¹' (S₀ ×ˢ S₁)) =
      (complexStdNormal.prod (Measure.pi fun _ : Fin k' => complexStdNormal)) (S₀ ×ˢ S₁) := by
    have h := mp.measure_preimage (hS₀.prod hS₁).nullMeasurableSet
    simpa [complexStdNormalVec, e, mp] using h
  rw [Measure.prod_prod] at hmp_eq
  have hS₀_ge := complexStdNormal_tail_ge t ht
  have hS₁_ge := chebyshev_rest k' hk3 hkV
  have hmul : ENNReal.ofReal
      (((2 * Real.sqrt t)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * Real.exp (-t)) * (1 / 2)) ≤
      complexStdNormal S₀ * (Measure.pi fun _ : Fin k' => complexStdNormal) S₁ := by
    rw [ENNReal.ofReal_mul (by positivity)]
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hhalf]
    exact mul_le_mul' hS₀_ge hS₁_ge
  exact hmul.trans (hmp_eq.symm.trans_le (measure_mono hsub))

private lemma opNorm_lower_bound (m n : ℕ) [NeZero m] [NeZero n]
    (ω : Fin m → Fin n → ℂ) (r₀ : Fin m)
    (h0 : Real.log (n : ℝ) / 2 ≤ ‖ω r₀ 0‖ ^ 2)
    (hsum : (n : ℝ) / 2 ≤ ∑ j : Fin n, ‖ω r₀ j‖ ^ 2) :
    (m : ℝ)⁻¹ * (Real.log (n : ℝ) / 2) * ((n : ℝ) / 2) ≤
      ‖(m : ℂ)⁻¹ • ∑ r : Fin m, sampleMatrix n (ω r)‖ := by
  let a : Fin n → ℂ := ω r₀
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 a
  let M : Matrix (Fin n) (Fin n) ℂ := (m : ℂ)⁻¹ • ∑ r : Fin m, sampleMatrix n (ω r)
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin n, ‖a j‖ ^ 2 := by
    simp [v, PiLp.norm_sq_eq_of_L2]
  have hv_pos : 0 < ‖v‖ ^ 2 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    linarith
  have hinner_val : @inner ℂ _ _ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M v) =
      ((m : ℝ)⁻¹ : ℂ) * ∑ r : Fin m,
        (((‖ω r 0‖ ^ 2 * ‖∑ j : Fin n, star (ω r j) * a j‖ ^ 2 : ℝ)) : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, RCLike.inner_apply,
      RCLike.star_def, v, M, Matrix.smul_apply, Matrix.sum_apply, sampleMatrix, Matrix.of_apply,
      smul_eq_mul]
    have hswap : ∀ i : Fin n,
        (∑ j : Fin n, ((m : ℂ)⁻¹ * ∑ r : Fin m,
            ((‖ω r 0‖ ^ 2 : ℝ) : ℂ) * (ω r i * starRingEnd ℂ (ω r j))) * a j) *
          starRingEnd ℂ (a i) =
        (m : ℂ)⁻¹ * ∑ r : Fin m, ((‖ω r 0‖ ^ 2 : ℝ) : ℂ) *
          ((starRingEnd ℂ (a i) * ω r i) * ∑ j : Fin n, starRingEnd ℂ (ω r j) * a j) := by
      intro i
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => hswap i, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg₂ (· * ·) (by simp) (Finset.sum_congr rfl fun r _ => ?_)
    rw [← Finset.mul_sum]
    have hconj : (∑ i : Fin n, starRingEnd ℂ (a i) * ω r i) *
        (∑ j : Fin n, starRingEnd ℂ (ω r j) * a j) =
        ((‖∑ j : Fin n, starRingEnd ℂ (ω r j) * a j‖ ^ 2 : ℝ) : ℂ) := by
      have hc : ∑ i : Fin n, starRingEnd ℂ (a i) * ω r i =
          starRingEnd ℂ (∑ j : Fin n, starRingEnd ℂ (ω r j) * a j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      rw [hc, Complex.conj_mul']
      norm_cast
    rw [← Finset.sum_mul, hconj]
    simp_rw [← RCLike.star_def]
    norm_cast
  have hre : (m : ℝ)⁻¹ * (‖a 0‖ ^ 2 * (‖v‖ ^ 2) ^ 2) ≤
      (@inner ℂ _ _ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M v)).re := by
    rw [hinner_val]
    have hreal : (((m : ℝ)⁻¹ : ℂ) * ∑ r : Fin m,
        (((‖ω r 0‖ ^ 2 * ‖∑ j : Fin n, star (ω r j) * a j‖ ^ 2 : ℝ)) : ℂ)).re =
        (m : ℝ)⁻¹ * ∑ r : Fin m, ‖ω r 0‖ ^ 2 * ‖∑ j : Fin n, star (ω r j) * a j‖ ^ 2 := by
      norm_cast
    rw [hreal]
    have hm_pos : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hm_pos
    have hterm : ‖a 0‖ ^ 2 * (‖v‖ ^ 2) ^ 2 =
        ‖ω r₀ 0‖ ^ 2 * ‖∑ j : Fin n, star (ω r₀ j) * a j‖ ^ 2 := by
      have hs : ∑ j : Fin n, star (a j) * a j = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have : ∀ j : Fin n, star (a j) * a j = ((‖a j‖ ^ 2 : ℝ) : ℂ) := fun j => by
          rw [RCLike.star_def, Complex.conj_mul']
          norm_cast
        simp_rw [this, ← Complex.ofReal_sum, hv_sq]
      dsimp [a] at hs ⊢
      rw [hs, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv_pos)]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun r => ‖ω r 0‖ ^ 2 * ‖∑ j : Fin n, star (ω r j) * a j‖ ^ 2)
      (fun r _ => by positivity) (Finset.mem_univ r₀)
  have hcs : ‖@inner ℂ _ _ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M v)‖ ≤ ‖M‖ * ‖v‖ ^ 2 := by
    calc ‖@inner ℂ _ _ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M v)‖
        ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := by
          gcongr
          rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M]
          exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).le_opNorm v
      _ = ‖M‖ * ‖v‖ ^ 2 := by ring
  have hle_M : (m : ℝ)⁻¹ * ‖a 0‖ ^ 2 * ‖v‖ ^ 2 ≤ ‖M‖ := by
    have h1 : (m : ℝ)⁻¹ * (‖a 0‖ ^ 2 * (‖v‖ ^ 2) ^ 2) ≤ ‖M‖ * ‖v‖ ^ 2 :=
      hre.trans ((Complex.re_le_norm _).trans hcs)
    have h2 : ((m : ℝ)⁻¹ * ‖a 0‖ ^ 2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 ≤ ‖M‖ * ‖v‖ ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right h2 hv_pos
  calc (m : ℝ)⁻¹ * (Real.log (n : ℝ) / 2) * ((n : ℝ) / 2)
      ≤ (m : ℝ)⁻¹ * ‖a 0‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [hv_sq]
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
        have hlog_nonneg : 0 ≤ Real.log (n : ℝ) / 2 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
          exact div_nonneg (Real.log_nonneg this) (by norm_num)
        calc (m : ℝ)⁻¹ * (Real.log (n : ℝ) / 2) * ((n : ℝ) / 2)
            ≤ (m : ℝ)⁻¹ * ‖a 0‖ ^ 2 * ((n : ℝ) / 2) := by
              gcongr
          _ ≤ (m : ℝ)⁻¹ * ‖a 0‖ ^ 2 * ∑ j : Fin n, ‖a j‖ ^ 2 := by
              gcongr
    _ ≤ ‖M‖ := hle_M

end OMA_mo_160593_aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160593.main) := by
  intro hmain
  obtain ⟨c, hc_pos, N, hN1, hmain'⟩ :=
    hmain (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  let B : ℝ := max ‖OMA_mo_160593_aux.fourthMomentC‖ 1
  let C0 : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) / 8
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    positivity
  have hB_nonneg : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
  let L_req : ℝ := 4 * (c + 1) * (B + 1)
  obtain ⟨k, hk_ge⟩ : ∃ k : ℕ,
      max (max (max N 4) (Nat.ceil (18 * OMA_mo_160593_aux.varNormSq) + 1))
        (max (Nat.ceil (Real.exp L_req) + 1) (Nat.ceil (1 / (c * C0)) + 1)) ≤ k :=
    ⟨_, le_rfl⟩
  have hk4 : 4 ≤ k := by omega
  have hkN : N ≤ k := by omega
  have hkV : 18 * OMA_mo_160593_aux.varNormSq ≤ ((k ^ 4 - 1 : ℕ) : ℝ) := by
    have h1 : Nat.ceil (18 * OMA_mo_160593_aux.varNormSq) + 1 ≤ k := by omega
    have h2 : (18 * OMA_mo_160593_aux.varNormSq : ℝ) ≤ (k : ℝ) - 1 := by
      have hc := Nat.le_ceil (18 * OMA_mo_160593_aux.varNormSq)
      have hk1 : (Nat.ceil (18 * OMA_mo_160593_aux.varNormSq) : ℝ) + 1 ≤ k := by exact_mod_cast h1
      linarith
    have hk_le_k4 : k ≤ k ^ 4 := by
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * k ^ 3 := Nat.mul_le_mul_left k (Nat.one_le_pow 3 k (by omega))
        _ = k ^ 4 := by ring
    have hsub : ((k ^ 4 - 1 : ℕ) : ℝ) = (k ^ 4 : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow 4 k (by omega))]
      simp
    have hk_real : (k : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hk_le_k4
    rw [hsub]
    linarith
  let k' : ℕ := k ^ 4 - 1
  let n : ℕ := k' + 1
  have hn_eq_k4 : n = k ^ 4 := Nat.sub_add_cancel (Nat.one_le_pow 4 k (by omega))
  have hn_pos : 0 < n := Nat.succ_pos k'
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hk_le_k4 : k ≤ k ^ 4 := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * k ^ 3 := Nat.mul_le_mul_left k (Nat.one_le_pow 3 k (by omega))
      _ = k ^ 4 := by ring
  have hn_ge_N : N ≤ n := by omega
  have hn_ge_4 : 4 ≤ n := by omega
  let m : ℕ := Nat.ceil (c * (n : ℝ))
  have hm1 : 1 ≤ m := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact Nat.cast_pos.mp hm_pos_r
  have hcm : c * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_upper : (m : ℝ) ≤ (c + 1) * (n : ℝ) := by
    have h1 : (m : ℝ) < c * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  have hlog_ge : L_req < Real.log (n : ℝ) := by
    have hk_exp : Real.exp L_req < (k : ℝ) := by
      have h1 : Nat.ceil (Real.exp L_req) + 1 ≤ k := by omega
      have h2 : Real.exp L_req ≤ Nat.ceil (Real.exp L_req) := Nat.le_ceil _
      have h3 : (Nat.ceil (Real.exp L_req) : ℝ) + 1 ≤ k := by exact_mod_cast h1
      linarith
    have hL_lt_logk : L_req < Real.log (k : ℝ) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hk_exp
    have hlog_n : Real.log (n : ℝ) = 4 * Real.log (k : ℝ) := by
      rw [hn_eq_k4]
      simp [Real.log_pow]
    have hk_ge_2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    rw [hlog_n]
    linarith
  have hlog_ge_2 : 1 ≤ Real.log (n : ℝ) / 2 := by
    have hL2 : 2 ≤ L_req := by
      dsimp [L_req]
      nlinarith
    linarith
  have hconc := hmain' n hn_ge_N m hm1 hcm
  let E : Set (Fin m → Fin n → ℂ) :=
    {ω | ‖((m : ℂ)⁻¹ • ∑ r : Fin m, OMA.S_mo_160593.sampleMatrix n (ω r)) -
      (∫ a : Fin n → ℂ, OMA.S_mo_160593.sampleMatrix n a ∂
        (OMA.S_mo_160593.complexStdNormalVec n))‖ ≤ 1 / 2}
  let G : Set (Fin n → ℂ) :=
    {a : Fin n → ℂ | Real.log (n : ℝ) / 2 ≤ ‖a 0‖ ^ 2 ∧
      (n : ℝ) / 2 ≤ ∑ j : Fin n, ‖a j‖ ^ 2}
  have hE_sub : E ⊆ Set.univ.pi fun _ : Fin m => Gᶜ := by
    intro ω hω r _
    simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and_or, not_le]
    by_contra hnot
    push Not at hnot
    have : NeZero m := ⟨Nat.ne_of_gt hm1⟩
    have hlow := OMA_mo_160593_aux.opNorm_lower_bound m n ω r hnot.1 hnot.2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have h1 : Real.log (n : ℝ) / (4 * (c + 1)) ≤
        (m : ℝ)⁻¹ * (Real.log (n : ℝ) / 2) * ((n : ℝ) / 2) := by
      have hdiv : (c + 1)⁻¹ * (n : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ hm_pos hm_upper
      have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) / 2 := by linarith
      calc Real.log (n : ℝ) / (4 * (c + 1))
          = ((c + 1)⁻¹ * (n : ℝ)⁻¹) * (Real.log (n : ℝ) / 2) * ((n : ℝ) / 2) := by
            field_simp
            norm_num
        _ ≤ (m : ℝ)⁻¹ * (Real.log (n : ℝ) / 2) * ((n : ℝ) / 2) := by
            gcongr
    have hnorm_emp : ‖(m : ℂ)⁻¹ • ∑ r : Fin m, OMA.S_mo_160593.sampleMatrix n (ω r)‖ ≤
        B + 1 / 2 := by
      have hexp := OMA_mo_160593_aux.norm_expMat_le n
      calc ‖(m : ℂ)⁻¹ • ∑ r : Fin m, OMA.S_mo_160593.sampleMatrix n (ω r)‖
          = ‖((m : ℂ)⁻¹ • ∑ r : Fin m, OMA.S_mo_160593.sampleMatrix n (ω r) -
              (∫ a : Fin n → ℂ, OMA.S_mo_160593.sampleMatrix n a ∂
                (OMA.S_mo_160593.complexStdNormalVec n))) +
              (∫ a : Fin n → ℂ, OMA.S_mo_160593.sampleMatrix n a ∂
                (OMA.S_mo_160593.complexStdNormalVec n))‖ := by
            simp only [sub_add_cancel]
        _ ≤ ‖((m : ℂ)⁻¹ • ∑ r : Fin m, OMA.S_mo_160593.sampleMatrix n (ω r)) -
              (∫ a : Fin n → ℂ, OMA.S_mo_160593.sampleMatrix n a ∂
                (OMA.S_mo_160593.complexStdNormalVec n))‖ +
            ‖∫ a : Fin n → ℂ, OMA.S_mo_160593.sampleMatrix n a ∂
              (OMA.S_mo_160593.complexStdNormalVec n)‖ := norm_add_le _ _
        _ ≤ 1 / 2 + B := add_le_add hω hexp
        _ = B + 1 / 2 := add_comm _ _
    have hgt : B + 1 / 2 < Real.log (n : ℝ) / (4 * (c + 1)) := by
      have hc1 : 0 < 4 * (c + 1) := by positivity
      calc B + 1 / 2 < B + 1 := by linarith
        _ = L_req / (4 * (c + 1)) := by dsimp [L_req]; field_simp
        _ < Real.log (n : ℝ) / (4 * (c + 1)) := by gcongr
    linarith
  have hG_ge' : ENNReal.ofReal
      (((2 * Real.sqrt (Real.log (n : ℝ) / 2))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
        Real.exp (-2) * Real.exp (-(Real.log (n : ℝ) / 2))) * (1 / 2)) ≤
      OMA.S_mo_160593.complexStdNormalVec n G :=
    OMA_mo_160593_aux.goodVec_prob_ge k' (by omega) hkV hlog_ge_2
  have hG_poly_ge : C0 / (k : ℝ) ^ 3 ≤
      ((2 * Real.sqrt (Real.log (n : ℝ) / 2))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
        Real.exp (-2) * Real.exp (-(Real.log (n : ℝ) / 2))) * (1 / 2) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hexp_n : Real.exp (-(Real.log (n : ℝ) / 2)) = ((k : ℝ) ^ 2)⁻¹ := by
      have hln : Real.log (n : ℝ) = 4 * Real.log (k : ℝ) := by
        rw [hn_eq_k4]
        simp [Real.log_pow]
      rw [hln]
      have : -(4 * Real.log (k : ℝ) / 2) = Real.log (((k : ℝ) ^ 2)⁻¹) := by
        rw [Real.log_inv, Real.log_pow]
        ring
      rw [this, Real.exp_log (by positivity)]
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / 2) ≤ 2 * (k : ℝ) := by
      have hln : Real.log (n : ℝ) / 2 = 2 * Real.log (k : ℝ) := by
        rw [hn_eq_k4]
        simp [Real.log_pow]
        ring
      rw [hln]
      have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hk_pos]
      have h1 : 2 * Real.log (k : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hinv_sqrt : (4 * (k : ℝ))⁻¹ ≤ (2 * Real.sqrt (Real.log (n : ℝ) / 2))⁻¹ := by
      exact inv_anti₀ (by positivity) (by linarith)
    rw [hexp_n]
    calc C0 / (k : ℝ) ^ 3
        = (4 * (k : ℝ))⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-2) * ((k : ℝ) ^ 2)⁻¹ * (1 / 2) := by
          dsimp [C0]
          ring
      _ ≤ (2 * Real.sqrt (Real.log (n : ℝ) / 2))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
            Real.exp (-2) * ((k : ℝ) ^ 2)⁻¹ * (1 / 2) := by
          gcongr
      _ = ((2 * Real.sqrt (Real.log (n : ℝ) / 2))⁻¹ * (Real.sqrt Real.pi)⁻¹ *
            Real.exp (-2) * ((k : ℝ) ^ 2)⁻¹) * (1 / 2) := by ring
  have hG_simple : ENNReal.ofReal (C0 / (k : ℝ) ^ 3) ≤ OMA.S_mo_160593.complexStdNormalVec n G :=
    (ENNReal.ofReal_le_ofReal hG_poly_ge).trans hG_ge'
  have hG_meas : MeasurableSet G := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le measurable_const
        ((continuous_norm.comp (continuous_apply 0)).pow 2).measurable
    · exact measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ =>
          ((continuous_norm.comp (continuous_apply j)).pow 2).measurable)
  have hGc_le : OMA.S_mo_160593.complexStdNormalVec n Gᶜ ≤
      ENNReal.ofReal (1 - C0 / (k : ℝ) ^ 3) := by
    rw [measure_compl hG_meas (measure_ne_top _ _), measure_univ]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h_pos : 0 ≤ C0 / (k : ℝ) ^ 3 := by positivity
    have h_le_one : C0 / (k : ℝ) ^ 3 ≤ 1 := by
      have := hG_simple.trans (prob_le_one (μ := OMA.S_mo_160593.complexStdNormalVec n) (s := G))
      rw [← ENNReal.ofReal_one] at this
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ h_pos]
    exact tsub_le_tsub_left hG_simple (ENNReal.ofReal 1)
  have hpi_le : (Measure.pi fun _ : Fin m => OMA.S_mo_160593.complexStdNormalVec n)
      (Set.univ.pi fun _ : Fin m => Gᶜ) ≤
      ENNReal.ofReal ((1 - C0 / (k : ℝ) ^ 3) ^ m) := by
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h01 : 0 ≤ 1 - C0 / (k : ℝ) ^ 3 := by
      have := hG_simple.trans (prob_le_one (μ := OMA.S_mo_160593.complexStdNormalVec n) (s := G))
      rw [← ENNReal.ofReal_one] at this
      linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this]
    calc (OMA.S_mo_160593.complexStdNormalVec n Gᶜ) ^ m
        ≤ (ENNReal.ofReal (1 - C0 / (k : ℝ) ^ 3)) ^ m := pow_le_pow_left' hGc_le m
      _ = ENNReal.ofReal ((1 - C0 / (k : ℝ) ^ 3) ^ m) := (ENNReal.ofReal_pow h01 m).symm
  have hexp_bound : (1 - C0 / (k : ℝ) ^ 3) ^ m < 1 / 2 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h01 : 0 ≤ 1 - C0 / (k : ℝ) ^ 3 := by
      have := hG_simple.trans (prob_le_one (μ := OMA.S_mo_160593.complexStdNormalVec n) (s := G))
      rw [← ENNReal.ofReal_one] at this
      linarith [(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp this]
    have h1 : 1 - C0 / (k : ℝ) ^ 3 ≤ Real.exp (-(C0 / (k : ℝ) ^ 3)) := by
      linarith [Real.add_one_le_exp (-(C0 / (k : ℝ) ^ 3))]
    have h2 : (1 - C0 / (k : ℝ) ^ 3) ^ m ≤ Real.exp (-((m : ℝ) * (C0 / (k : ℝ) ^ 3))) := by
      calc (1 - C0 / (k : ℝ) ^ 3) ^ m
          ≤ (Real.exp (-(C0 / (k : ℝ) ^ 3))) ^ m := pow_le_pow_left₀ h01 h1 m
        _ = Real.exp ((m : ℝ) * -(C0 / (k : ℝ) ^ 3)) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-((m : ℝ) * (C0 / (k : ℝ) ^ 3))) := by ring_nf
    have hmC : 1 < (m : ℝ) * (C0 / (k : ℝ) ^ 3) := by
      have hk_gt : 1 / (c * C0) < (k : ℝ) := by
        have h1 : Nat.ceil (1 / (c * C0)) + 1 ≤ k := by omega
        have h2 : 1 / (c * C0) ≤ Nat.ceil (1 / (c * C0)) := Nat.le_ceil _
        have h3 : (Nat.ceil (1 / (c * C0)) : ℝ) + 1 ≤ k := by exact_mod_cast h1
        linarith
      have hkc : 1 < (k : ℝ) * (c * C0) := by
        have hcC : 0 < c * C0 := mul_pos hc_pos hC0_pos
        calc 1 = (1 / (c * C0)) * (c * C0) := by field_simp
          _ < (k : ℝ) * (c * C0) := by gcongr
      calc 1 < (k : ℝ) * (c * C0) := hkc
        _ = (c * (k : ℝ) ^ 4) * (C0 / (k : ℝ) ^ 3) := by field_simp
        _ ≤ (m : ℝ) * (C0 / (k : ℝ) ^ 3) := by
            have hn_eq : (n : ℝ) = (k : ℝ) ^ 4 := by exact_mod_cast hn_eq_k4
            rw [← hn_eq]
            gcongr
    have hexp_lt : Real.exp (-((m : ℝ) * (C0 / (k : ℝ) ^ 3))) < Real.exp (-1) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        have h := Real.exp_one_gt_d9
        linarith
      have hmul : 2 * Real.exp (-1) < 1 := by
        rw [Real.exp_neg]
        calc 2 * (Real.exp 1)⁻¹ < Real.exp 1 * (Real.exp 1)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
      linarith
    linarith
  have hE_le : (Measure.pi fun _ : Fin m => OMA.S_mo_160593.complexStdNormalVec n) E <
      ENNReal.ofReal (1 / 2) := by
    calc (Measure.pi fun _ : Fin m => OMA.S_mo_160593.complexStdNormalVec n) E
        ≤ (Measure.pi fun _ : Fin m => OMA.S_mo_160593.complexStdNormalVec n)
            (Set.univ.pi fun _ : Fin m => Gᶜ) := measure_mono hE_sub
      _ ≤ ENNReal.ofReal ((1 - C0 / (k : ℝ) ^ 3) ^ m) := hpi_le
      _ < ENNReal.ofReal (1 / 2) :=
          ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hexp_bound
  have hconc' : ENNReal.ofReal (1 - 1 / 2) ≤
      (Measure.pi fun _ : Fin m => OMA.S_mo_160593.complexStdNormalVec n) E := hconc
  norm_num at hconc'
  have hE_ge : ENNReal.ofReal (1 / 2) ≤
      (Measure.pi fun _ : Fin m => OMA.S_mo_160593.complexStdNormalVec n) E := by
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] using hconc'
  exact absurd (lt_of_le_of_lt hE_ge hE_le) (lt_irrefl _)
