import OMAStatements.S_mo_103457

open OMA.S_mo_103457
open MeasureTheory Filter Topology Set Matrix
open scoped RealInnerProductSpace ContDiff

namespace OMA.P_mo_103457

/-- Smooth, nonnegative, rapidly decaying weight agreeing with `e^{-t} - (1/4) e^{-2t}` on `[0, ∞)`. -/
private noncomputable def wFun (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) * (Real.exp (-t) - (1 / 4 : ℝ) * Real.exp (-2 * t))

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  linarith [Real.exp_one_lt_d9]

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma wFun_contDiff : ContDiff ℝ ∞ wFun := by
  unfold wFun
  refine (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul ?_
  refine (Real.contDiff_exp.comp contDiff_id.neg).sub ?_
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma wFun_nonneg (t : ℝ) : 0 ≤ wFun t := by
  unfold wFun
  rcases le_or_gt t (-1) with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
    have hexp : (1 / 4 : ℝ) ≤ Real.exp t := by
      have h1 : Real.exp (-1) ≤ Real.exp t := Real.exp_le_exp.mpr ht.le
      have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) exp_one_lt_four.le
      exact h2.trans h1
    have hmul : (1 / 4 : ℝ) * Real.exp (-2 * t) ≤ Real.exp t * Real.exp (-2 * t) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    have hcomb : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith

private lemma wFun_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    wFun t = Real.exp (-t) - (1 / 4 : ℝ) * Real.exp (-2 * t) := by
  unfold wFun
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private lemma wFun_eq_zero_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : wFun t = 0 := by
  unfold wFun
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma iteratedDeriv_exp_mul (a : ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, iteratedDeriv n (fun x : ℝ => Real.exp (a * x)) t = a ^ n * Real.exp (a * t)
  | 0, t => by simp
  | n + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun x : ℝ => Real.exp (a * x)) = fun x : ℝ => a ^ n * Real.exp (a * x) :=
      funext (iteratedDeriv_exp_mul a n)
    rw [hfun]
    have hderiv : HasDerivAt (fun x : ℝ => a ^ n * Real.exp (a * x)) (a ^ n * (Real.exp (a * t) * a)) t := by
      have h1 : HasDerivAt (fun x : ℝ => a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      exact (h1.exp).const_mul (a ^ n)
    rw [hderiv.deriv]
    ring

private lemma iteratedDeriv_model (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x : ℝ => Real.exp (-x) - (1 / 4 : ℝ) * Real.exp (-2 * x)) t =
      (-1 : ℝ) ^ n * Real.exp (-t) - (1 / 4 : ℝ) * (-2 : ℝ) ^ n * Real.exp (-2 * t) := by
  have hf1 : ContDiff ℝ n (fun x : ℝ => Real.exp (-x)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  have hf2' : ContDiff ℝ n (fun x : ℝ => Real.exp (-2 * x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hf2 : ContDiff ℝ n (fun x : ℝ => (1 / 4 : ℝ) * Real.exp (-2 * x)) :=
    contDiff_const.mul hf2'
  change iteratedDeriv n ((fun x : ℝ => Real.exp (-x)) - (fun x : ℝ => (1 / 4 : ℝ) * Real.exp (-2 * x))) t = _
  rw [iteratedDeriv_sub hf1.contDiffAt hf2.contDiffAt, iteratedDeriv_const_mul (hf := hf2'.contDiffAt)]
  have h1 : (fun x : ℝ => Real.exp (-x)) = (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) := by
    ext x; ring_nf
  rw [h1, iteratedDeriv_exp_mul (-1) n t, iteratedDeriv_exp_mul (-2) n t]
  ring_nf

private lemma iteratedDeriv_wFun_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n wFun t =
      (-1 : ℝ) ^ n * Real.exp (-t) - (1 / 4 : ℝ) * (-2 : ℝ) ^ n * Real.exp (-2 * t) := by
  have hev : wFun =ᶠ[𝓝 t] fun x : ℝ => Real.exp (-x) - (1 / 4 : ℝ) * Real.exp (-2 * x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact wFun_eq_of_nonneg hx.le
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_model]

private lemma pow_mul_exp_neg_le_factorial (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (-x) ≤ (k.factorial : ℝ) := by
  have hsum : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg hx (k + 1))
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
    have := (div_le_iff₀ hfac).mp hsum
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

private lemma wFun_decay (k n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n wFun x‖ ≤ C := by
  have hcont_d : Continuous (iteratedFDeriv ℝ n wFun) :=
    (wFun_contDiff.of_le (mod_cast le_top) : ContDiff ℝ n wFun).continuous_iteratedFDeriv le_rfl
  have hcont : Continuous (fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n wFun x‖) :=
    (continuous_norm.pow k).mul hcont_d.norm
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  let Cpos : ℝ := (k.factorial : ℝ) * (1 + (1 / 4 : ℝ) * (2 : ℝ) ^ n)
  refine ⟨max (max M Cpos) 0, fun x => ?_⟩
  rcases lt_or_ge x (-1) with hlt | hge
  · have hev : wFun =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact wFun_eq_zero_of_le_neg_one hy.le
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n]
    simp
  · rcases le_or_gt x 1 with hle | hgt
    · have hb := hM x ⟨hge, hle⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
      exact hb.trans ((le_max_left M Cpos).trans (le_max_left _ _))
    · have hxpos : 0 < x := by linarith
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_wFun_of_pos n hxpos,
        Real.norm_eq_abs, abs_of_pos hxpos, Real.norm_eq_abs]
      have hderiv_le :
          |(-1 : ℝ) ^ n * Real.exp (-x) - (1 / 4 : ℝ) * (-2 : ℝ) ^ n * Real.exp (-2 * x)| ≤
          (1 + (1 / 4 : ℝ) * (2 : ℝ) ^ n) * Real.exp (-x) := by
        have htri := abs_sub ((-1 : ℝ) ^ n * Real.exp (-x))
          ((1 / 4 : ℝ) * (-2 : ℝ) ^ n * Real.exp (-2 * x))
        have h1 : |(-1 : ℝ) ^ n * Real.exp (-x)| = Real.exp (-x) := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
        have h2 : |(1 / 4 : ℝ) * (-2 : ℝ) ^ n * Real.exp (-2 * x)| =
            (1 / 4 : ℝ) * (2 : ℝ) ^ n * Real.exp (-2 * x) := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-2 * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        rw [h1, h2] at htri
        have h3 : (1 / 4 : ℝ) * (2 : ℝ) ^ n * Real.exp (-2 * x) ≤
            (1 / 4 : ℝ) * (2 : ℝ) ^ n * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        linarith
      have hmul : x ^ k *
          |(-1 : ℝ) ^ n * Real.exp (-x) - (1 / 4 : ℝ) * (-2 : ℝ) ^ n * Real.exp (-2 * x)| ≤
          (x ^ k * Real.exp (-x)) * (1 + (1 / 4 : ℝ) * (2 : ℝ) ^ n) := by
        have := mul_le_mul_of_nonneg_left hderiv_le (pow_nonneg hxpos.le k)
        linarith
      have hfac := mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le_factorial k hxpos.le)
        (by positivity : 0 ≤ 1 + (1 / 4 : ℝ) * (2 : ℝ) ^ n)
      exact (hmul.trans hfac).trans ((le_max_right M Cpos).trans (le_max_left _ _))

private noncomputable def wSchwartz : SchwartzMap ℝ ℝ where
  toFun := wFun
  smooth' := wFun_contDiff
  decay' := wFun_decay

private lemma not_completelyMonotone_wFun : ¬ CompletelyMonotone wFun := by
  intro hcm
  have h4 := hcm 4 1 zero_lt_one
  rw [iteratedDeriv_wFun_of_pos 4 zero_lt_one] at h4
  have hval : (-1 : ℝ) ^ 4 * ((-1 : ℝ) ^ 4 * Real.exp (-1) - (1 / 4 : ℝ) * (-2 : ℝ) ^ 4 * Real.exp (-2 * 1)) =
      Real.exp (-2) * (Real.exp 1 - 4) := by
    have hmul : Real.exp (-2) * Real.exp 1 = Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have hneg2 : (-2 : ℝ) * 1 = -2 := by ring
    rw [hneg2]
    norm_num
    linarith
  rw [hval] at h4
  have hneg : Real.exp (-2) * (Real.exp 1 - 4) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [exp_one_lt_four])
  linarith

private lemma re_cexp_gauss (m : ℕ) (lam : ℝ) (ξ x : EuclideanSpace ℝ (Fin m)) :
    Complex.re (Complex.exp (-(lam : ℂ) * (‖x‖ : ℂ) ^ 2 +
      (2 * Real.pi : ℂ) * Complex.I * (inner ℝ ξ x : ℂ))) =
    Real.cos (2 * Real.pi * inner ℝ x ξ) * Real.exp (-lam * ‖x‖ ^ 2) := by
  rw [Complex.exp_add]
  have h1 : Complex.exp (-(lam : ℂ) * (‖x‖ : ℂ) ^ 2) = ((Real.exp (-lam * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  have h2 : (2 * Real.pi : ℂ) * Complex.I * (inner ℝ ξ x : ℂ) =
      ((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    real_inner_comm x ξ]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma integrable_cos_mul_gauss (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) =>
      Real.cos (2 * Real.pi * inner ℝ x ξ) * Real.exp (-lam * ‖x‖ ^ 2)) := by
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (lam : ℂ)) (show 0 < (lam : ℂ).re by simpa using hlam) ((2 * Real.pi : ℂ) * Complex.I) ξ
  exact (Complex.reCLM.integrable_comp hint).congr
    (Filter.Eventually.of_forall fun x => re_cexp_gauss m lam ξ x)

private lemma fhat_gauss (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m),
        Real.cos (2 * Real.pi * inner ℝ x ξ) * Real.exp (-lam * ‖x‖ ^ 2) =
      (Real.pi / lam) ^ ((m : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / lam) * ‖ξ‖ ^ 2) := by
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (lam : ℂ)) (show 0 < (lam : ℂ).re by simpa using hlam) ((2 * Real.pi : ℂ) * Complex.I) ξ
  have hcexp := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (lam : ℂ)) (show 0 < (lam : ℂ).re by simpa using hlam) ((2 * Real.pi : ℂ) * Complex.I) ξ
  have hre_comm := Complex.reCLM.integral_comp_comm hint
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin m),
      Complex.reCLM (Complex.exp (-(lam : ℂ) * (‖x‖ : ℂ) ^ 2 +
        (2 * Real.pi : ℂ) * Complex.I * (inner ℝ ξ x : ℂ)))) =
      ∫ x : EuclideanSpace ℝ (Fin m),
        Real.cos (2 * Real.pi * inner ℝ x ξ) * Real.exp (-lam * ‖x‖ ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => re_cexp_gauss m lam ξ x)
  rw [← hlhs, hre_comm, hcexp]
  change Complex.re ((Real.pi / (lam : ℂ)) ^ ((Fintype.card (Fin m) : ℂ) / 2) *
      Complex.exp (((2 * Real.pi : ℂ) * Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (lam : ℂ)))) = _
  have hpow : ((Real.pi : ℂ) / (lam : ℂ)) ^ ((Fintype.card (Fin m) : ℂ) / 2) =
      (((Real.pi / lam) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Fintype.card_fin, ← Complex.ofReal_div,
      show ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (by positivity)]
  have hexp : Complex.exp (((2 * Real.pi : ℂ) * Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (lam : ℂ))) =
      ((Real.exp (-(Real.pi ^ 2 / lam) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp [hlam0]
    ring
  rw [hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma fhat_wFun (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fhat m wFun ξ =
      Real.pi ^ ((m : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) -
      (1 / 4 : ℝ) * (Real.pi / 2) ^ ((m : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / 2) * ‖ξ‖ ^ 2) := by
  unfold fhat radial
  have heq : (fun x : EuclideanSpace ℝ (Fin m) => Real.cos (2 * Real.pi * inner ℝ x ξ) * wFun (‖x‖ ^ 2)) =
      fun x => Real.cos (2 * Real.pi * inner ℝ x ξ) * Real.exp (-1 * ‖x‖ ^ 2) -
        (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * inner ℝ x ξ) * Real.exp (-2 * ‖x‖ ^ 2)) := by
    ext x
    rw [wFun_eq_of_nonneg (sq_nonneg _)]
    ring_nf
  rw [heq, integral_sub (integrable_cos_mul_gauss m zero_lt_one ξ)
    ((integrable_cos_mul_gauss m (by norm_num : (0 : ℝ) < 2) ξ).const_mul _),
    integral_const_mul, fhat_gauss m zero_lt_one ξ, fhat_gauss m (by norm_num : (0 : ℝ) < 2) ξ]
  simp only [div_one]
  ring_nf

private noncomputable def innerCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  innerSL ℝ

private lemma innerCLM_apply (m : ℕ) (u v : EuclideanSpace ℝ (Fin m)) :
    innerCLM m u v = inner ℝ u v := rfl

private noncomputable def gaussExp (m : ℕ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-c * ‖ξ‖ ^ 2)

private noncomputable def gaussExpDeriv (m : ℕ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (-2 * c * gaussExp m c ξ) • innerCLM m ξ

private lemma hasFDerivAt_gaussExp (m : ℕ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (gaussExp m c) (gaussExpDeriv m c ξ) ξ := by
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2)
      ((2 : ℝ) • innerCLM m ξ) ξ := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => inner ℝ x x)
        (fderivInnerCLM ℝ (ξ, ξ) ∘L (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) ξ :=
      (hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)
    have hfun : (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) = fun x => inner ℝ x x := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    refine h1.congr_fderiv ?_
    ext v
    simp [innerCLM_apply, fderivInnerCLM_apply, two_smul, real_inner_comm]
  have hmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => -c * ‖x‖ ^ 2)
      ((-2 * c) • innerCLM m ξ) ξ := by
    refine (hsq.const_mul (-c)).congr_fderiv ?_
    ext v
    simp [innerCLM]
    ring
  refine (hmul.exp).congr_fderiv ?_
  ext v
  simp [gaussExpDeriv, gaussExp, innerCLM]
  ring

private lemma hasFDerivAt_gaussExpDeriv (m : ℕ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (gaussExpDeriv m c)
      ((-2 * c * gaussExp m c ξ) • innerCLM m +
        ((-2 * c) • gaussExpDeriv m c ξ).smulRight (innerCLM m ξ)) ξ := by
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => -2 * c * gaussExp m c x)
      ((-2 * c) • gaussExpDeriv m c ξ) ξ :=
    (hasFDerivAt_gaussExp m c ξ).const_mul (-2 * c)
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => innerCLM m x) (innerCLM m) ξ :=
    (innerCLM m).hasFDerivAt
  exact hf.smul hg

private lemma hessian_wFun_formula (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    hessian m wFun ξ i j =
      Real.pi ^ ((m : ℝ) / 2) *
        ((4 * Real.pi ^ 4 * ξ i * ξ j - 2 * Real.pi ^ 2 * (if i = j then (1 : ℝ) else 0)) *
          Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)) -
      (1 / 4 : ℝ) * (Real.pi / 2) ^ ((m : ℝ) / 2) *
        ((Real.pi ^ 4 * ξ i * ξ j - Real.pi ^ 2 * (if i = j then (1 : ℝ) else 0)) *
          Real.exp (-(Real.pi ^ 2 / 2) * ‖ξ‖ ^ 2)) := by
  let A : ℝ := Real.pi ^ ((m : ℝ) / 2)
  let B : ℝ := (1 / 4 : ℝ) * (Real.pi / 2) ^ ((m : ℝ) / 2)
  let c₁ : ℝ := Real.pi ^ 2
  let c₂ : ℝ := Real.pi ^ 2 / 2
  have hfhat_eq : fhat m wFun = fun x => A * gaussExp m c₁ x - B * gaussExp m c₂ x := by
    ext x
    rw [fhat_wFun]
    simp only [A, B, c₁, c₂, gaussExp]
  have hfderiv1 : fderiv ℝ (fhat m wFun) =
      fun x => A • gaussExpDeriv m c₁ x - B • gaussExpDeriv m c₂ x := by
    ext x v
    rw [hfhat_eq]
    have hd : HasFDerivAt (fun y => A * gaussExp m c₁ y - B * gaussExp m c₂ y)
        (A • gaussExpDeriv m c₁ x - B • gaussExpDeriv m c₂ x) x :=
      ((hasFDerivAt_gaussExp m c₁ x).const_mul A).sub ((hasFDerivAt_gaussExp m c₂ x).const_mul B)
    rw [hd.fderiv]
  have hd2 : HasFDerivAt (fderiv ℝ (fhat m wFun))
      (A • ((-2 * c₁ * gaussExp m c₁ ξ) • innerCLM m +
          ((-2 * c₁) • gaussExpDeriv m c₁ ξ).smulRight (innerCLM m ξ)) -
        B • ((-2 * c₂ * gaussExp m c₂ ξ) • innerCLM m +
          ((-2 * c₂) • gaussExpDeriv m c₂ ξ).smulRight (innerCLM m ξ))) ξ := by
    rw [hfderiv1]
    exact ((hasFDerivAt_gaussExpDeriv m c₁ ξ).const_smul A).sub
      ((hasFDerivAt_gaussExpDeriv m c₂ ξ).const_smul B)
  unfold hessian
  rw [iteratedFDeriv_two_apply, hd2.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply,
    gaussExpDeriv, gaussExp, smul_eq_mul, innerCLM_apply]
  have hinner_i : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
    rw [PiLp.inner_apply]
    simp
  have hinner_j : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    rw [PiLp.inner_apply]
    simp
  have hinner_ij : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then (1 : ℝ) else 0 := by
    rw [PiLp.inner_apply]
    simp [eq_comm]
  rw [hinner_i, hinner_j, hinner_ij]
  dsimp only [A, B, c₁, c₂]
  ring

private lemma exp_ratio_bound {r u c : ℝ} (hr : 0 < r) (hu : 0 < u) (hc0 : 0 ≤ c) (hcu : c ≤ r * u) :
    (1 - Real.exp (-(r / 2))) * u + Real.exp (-(r / 2)) * c ≤
      5 * ((1 - Real.exp (-r)) * u + 2 * Real.exp (-r) * c) := by
  have h1 : 1 - Real.exp (-(r / 2)) ≤ 1 - Real.exp (-r) := by
    have : Real.exp (-r) ≤ Real.exp (-(r / 2)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hterm1 : (1 - Real.exp (-(r / 2))) * u ≤ (1 - Real.exp (-r)) * u :=
    mul_le_mul_of_nonneg_right h1 hu.le
  have hterm2 : Real.exp (-(r / 2)) * c ≤ 4 * ((1 - Real.exp (-r)) * u + 2 * Real.exp (-r) * c) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · have hexp_half : Real.exp (r / 2) ≤ 2 := by
        have hsq : Real.exp (r / 2) ^ 2 ≤ 4 := by
          rw [← Real.exp_nat_mul]
          have : (2 : ℕ) * (r / 2) ≤ 1 := by push_cast; linarith
          exact (Real.exp_le_exp.mpr this).trans exp_one_lt_four.le
        nlinarith [Real.exp_pos (r / 2)]
      have hratio : Real.exp (-(r / 2)) ≤ 2 * Real.exp (-r) := by
        have heq : Real.exp (-(r / 2)) = Real.exp (r / 2) * Real.exp (-r) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
      have hnonneg : 0 ≤ (1 - Real.exp (-r)) * u := by
        have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hratio hc0]
    · have hrexp : r * Real.exp (-(r / 2)) ≤ 2 := by
        have hlin : 1 + r / 2 ≤ Real.exp (r / 2) := by
          linarith [Real.add_one_le_exp (r / 2)]
        have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(r / 2))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        have : 0 ≤ Real.exp (-(r / 2)) := (Real.exp_pos _).le
        nlinarith
      have h1_minus : (1 / 2 : ℝ) ≤ 1 - Real.exp (-r) := by
        have he1 : Real.exp (-r) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) two_le_exp_one
        linarith
      have hbound_c : Real.exp (-(r / 2)) * c ≤ 2 * u := by
        calc Real.exp (-(r / 2)) * c
            ≤ Real.exp (-(r / 2)) * (r * u) := mul_le_mul_of_nonneg_left hcu (Real.exp_pos _).le
          _ = (r * Real.exp (-(r / 2))) * u := by ring
          _ ≤ 2 * u := mul_le_mul_of_nonneg_right hrexp hu.le
      have hnonneg_c : 0 ≤ 2 * Real.exp (-r) * c := by positivity
      nlinarith
  have hnonneg1 : 0 ≤ (1 - Real.exp (-r)) * u := by
    have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hnonneg2 : 0 ≤ 2 * Real.exp (-r) * c := by positivity
  linarith

private lemma inW_wFun (m : ℕ) (_hm : 0 < m) : InW m wFun := by
  intro ξ hξ
  let M : Matrix (Fin m) (Fin m) ℝ := fun i j => hessian m wFun ξ i j - hessian m wFun 0 i j
  change M.PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  let A : ℝ := 2 * Real.pi ^ 2 * Real.pi ^ ((m : ℝ) / 2)
  let B : ℝ := (1 / 4 : ℝ) * Real.pi ^ 2 * (Real.pi / 2) ^ ((m : ℝ) / 2)
  let r : ℝ := Real.pi ^ 2 * ‖ξ‖ ^ 2
  have hMentry : ∀ i j : Fin m,
      M i j =
        A * ((1 - Real.exp (-r)) * (if i = j then (1 : ℝ) else 0) +
          2 * Real.pi ^ 2 * Real.exp (-r) * (ξ i * ξ j)) -
        B * ((1 - Real.exp (-(r / 2))) * (if i = j then (1 : ℝ) else 0) +
          Real.pi ^ 2 * Real.exp (-(r / 2)) * (ξ i * ξ j)) := by
    intro i j
    dsimp only [M]
    rw [hessian_wFun_formula m ξ i j, hessian_wFun_formula m 0 i j]
    simp only [PiLp.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      Real.exp_zero, mul_one, zero_sub]
    have hr2 : -(Real.pi ^ 2 / 2) * ‖ξ‖ ^ 2 = -(r / 2) := by dsimp [r]; ring
    have hr1 : -Real.pi ^ 2 * ‖ξ‖ ^ 2 = -r := by dsimp [r]; ring
    rw [hr1, hr2]
    dsimp only [A, B]
    ring
  refine ⟨?_, ?_⟩
  · ext i j
    change star (M j i) = M i j
    rw [star_trivial, hMentry j i, hMentry i j]
    simp only [eq_comm (a := j) (b := i), mul_comm (ξ j) (ξ i)]
  · intro x hx
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hx
      ext i
      have := congrFun (congrArg WithLp.ofLp hv0) i
      exact this
    have hu_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hr_pos : 0 < r := mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    have hsum_v : ∑ i : Fin m, x i ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change x i ^ 2 = ‖x i‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have hsum_inner : ∑ i : Fin m, ξ i * x i = inner ℝ ξ v := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ξ i * x i = x i * ξ i
      ring
    have hquad : star x ⬝ᵥ (M *ᵥ x) =
        A * ((1 - Real.exp (-r)) * ‖v‖ ^ 2 + 2 * Real.exp (-r) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2)) -
        B * ((1 - Real.exp (-(r / 2))) * ‖v‖ ^ 2 + Real.exp (-(r / 2)) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2)) := by
      simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
      have hterm : ∀ i : Fin m, ∑ j : Fin m, x i * (M i j * x j) =
          (A * (1 - Real.exp (-r)) - B * (1 - Real.exp (-(r / 2)))) * x i ^ 2 +
          (A * (2 * Real.pi ^ 2 * Real.exp (-r)) - B * (Real.pi ^ 2 * Real.exp (-(r / 2)))) *
            (ξ i * x i) * (∑ j : Fin m, ξ j * x j) := by
        intro i
        have hsplit : ∀ j : Fin m, x i * (M i j * x j) =
            (A * (1 - Real.exp (-r)) - B * (1 - Real.exp (-(r / 2)))) *
              (if i = j then x i ^ 2 else 0) +
            (A * (2 * Real.pi ^ 2 * Real.exp (-r)) - B * (Real.pi ^ 2 * Real.exp (-(r / 2)))) *
              (ξ i * x i) * (ξ j * x j) := by
          intro j
          rw [hMentry i j]
          split_ifs with hij
          · subst hij; ring
          · ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsum_v, hsum_inner]
      ring
    rw [hquad]
    have hcs : Real.pi ^ 2 * (inner ℝ ξ v) ^ 2 ≤ r * ‖v‖ ^ 2 := by
      have h1 : (inner ℝ ξ v) ^ 2 ≤ (‖ξ‖ * ‖v‖) ^ 2 := by
        rw [← sq_abs (inner ℝ ξ v)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ v) 2
      have h2 : Real.pi ^ 2 * (inner ℝ ξ v) ^ 2 ≤ Real.pi ^ 2 * (‖ξ‖ * ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      dsimp only [r]
      linarith [show Real.pi ^ 2 * (‖ξ‖ * ‖v‖) ^ 2 = Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖v‖ ^ 2 by ring]
    have hbound := exp_ratio_bound hr_pos hu_pos (by positivity) hcs
    have hB_le : B ≤ (1 / 8 : ℝ) * A := by
      dsimp only [A, B]
      have hdiv : (Real.pi / 2) ^ ((m : ℝ) / 2) = Real.pi ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) / 2) :=
        Real.div_rpow Real.pi_pos.le (by norm_num) _
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hle : (Real.pi / 2) ^ ((m : ℝ) / 2) ≤ Real.pi ^ ((m : ℝ) / 2) := by
        rw [hdiv]
        exact div_le_self (Real.rpow_nonneg Real.pi_pos.le _) h2ge1
      have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
      nlinarith
    have hA_pos : 0 < A := by
      dsimp only [A]
      exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
        (Real.rpow_pos_of_pos Real.pi_pos _)
    have hB_nonneg : 0 ≤ B := by
      dsimp only [B]
      positivity
    have hmain_pos : 0 < (1 - Real.exp (-r)) * ‖v‖ ^ 2 + 2 * Real.exp (-r) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2) := by
      have h1 : 0 < 1 - Real.exp (-r) := by
        have : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have h2 : 0 ≤ 2 * Real.exp (-r) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2) := by positivity
      nlinarith
    have hstep1 : B * ((1 - Real.exp (-(r / 2))) * ‖v‖ ^ 2 +
          Real.exp (-(r / 2)) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2)) ≤
        B * (5 * ((1 - Real.exp (-r)) * ‖v‖ ^ 2 + 2 * Real.exp (-r) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2))) :=
      mul_le_mul_of_nonneg_left hbound hB_nonneg
    have hstep2 : B * (5 * ((1 - Real.exp (-r)) * ‖v‖ ^ 2 + 2 * Real.exp (-r) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2))) ≤
        ((1 / 8 : ℝ) * A) * (5 * ((1 - Real.exp (-r)) * ‖v‖ ^ 2 + 2 * Real.exp (-r) * (Real.pi ^ 2 * (inner ℝ ξ v) ^ 2))) :=
      mul_le_mul_of_nonneg_right hB_le (by linarith)
    nlinarith

end OMA.P_mo_103457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103457.main) := by
  intro hmain
  have hiff := hmain OMA.P_mo_103457.wSchwartz OMA.P_mo_103457.wFun_nonneg
  have hinW : ∀ m : ℕ, 0 < m → InW m (OMA.P_mo_103457.wSchwartz : ℝ → ℝ) :=
    fun m hm => OMA.P_mo_103457.inW_wFun m hm
  exact OMA.P_mo_103457.not_completelyMonotone_wFun (hiff.mp hinW)
