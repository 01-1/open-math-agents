import OMAStatements.S_mo_209033

open Complex Real Filter Topology Set MeasureTheory

namespace OMA.P_mo_209033

private noncomputable def crit (t : ℝ) : ℂ := 1 / 2 + I * t

private lemma crit_re (t : ℝ) : (crit t).re = 1 / 2 := by
  simp [crit]

private lemma crit_im (t : ℝ) : (crit t).im = t := by
  simp [crit]

private lemma one_sub_crit (t : ℝ) : 1 - crit t = star (crit t) := by
  apply Complex.ext
  · simp [crit]; norm_num
  · simp [crit]

private lemma crit_inj : Function.Injective crit := by
  intro t₁ t₂ h
  have := congrArg Complex.im h
  simpa [crit] using this

private noncomputable def chi (z : ℂ) : ℂ :=
  (2 : ℂ) ^ z * (Real.pi : ℂ) ^ (z - 1) * Complex.sin ((Real.pi : ℂ) * z / 2) *
    Complex.Gamma (1 - z)

private noncomputable def f (t : ℝ) : ℂ := chi (crit t)

private noncomputable def g (t : ℝ) : ℂ :=
  -(((2 : ℂ) ^ crit t - (2 : ℂ) ^ (2 * crit t - 1)) / ((2 : ℂ) ^ crit t - 1))

private lemma two_cpow_crit_normSq (t : ℝ) :
    Complex.normSq ((2 : ℂ) ^ crit t) = 2 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hc : (2 : ℂ) ^ crit t = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (I * t * Real.log 2) := by
    rw [crit, Complex.cpow_add _ _ h2]
    have hhalf : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
      have hbase : (2 : ℂ) ^ (1 / 2 : ℂ) = ((2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hbase, ← Complex.ofReal_cpow (by norm_num), Real.sqrt_eq_rpow]
    have hit : (2 : ℂ) ^ (I * (t : ℂ)) = Complex.exp (I * t * Real.log 2) := by
      have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
      rw [Complex.cpow_def_of_ne_zero h2, hlog2]
      ring_nf
    rw [hhalf, hit]
  rw [hc, Complex.normSq_mul, Complex.normSq_ofReal]
  have hnorm : Complex.normSq (Complex.exp (I * t * Real.log 2)) = 1 := by
    rw [← Complex.sq_norm, show I * (t : ℂ) * (Real.log 2 : ℂ) =
      ((t * Real.log 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hnorm, mul_one]
  norm_num

private lemma two_cpow_crit_ne_one (t : ℝ) : (2 : ℂ) ^ crit t - 1 ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ^ crit t = 1 := sub_eq_zero.mp h
  have hns := two_cpow_crit_normSq t
  rw [h1, Complex.normSq_one] at hns
  norm_num at hns

private lemma two_cpow_two_mul_sub_one (t : ℝ) :
    (2 : ℂ) ^ (2 * crit t - 1) = ((2 : ℂ) ^ crit t) ^ 2 / 2 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [sub_eq_add_neg, Complex.cpow_add _ _ h2, Complex.cpow_neg, Complex.cpow_one,
    two_mul, Complex.cpow_add _ _ h2, ← sq, div_eq_mul_inv]

private lemma g_norm (t : ℝ) : ‖g t‖ = 1 := by
  set w : ℂ := (2 : ℂ) ^ crit t
  have hw2 : Complex.normSq w = 2 := two_cpow_crit_normSq t
  have hden : w - 1 ≠ 0 := two_cpow_crit_ne_one t
  have hnum_ns : Complex.normSq (w - (2 : ℂ) ^ (2 * crit t - 1)) = Complex.normSq (w - 1) := by
    rw [two_cpow_two_mul_sub_one]
    have hw_eq : w - w ^ 2 / 2 = w * (1 - w / 2) := by ring
    rw [hw_eq, Complex.normSq_mul, hw2]
    have hre_sq : w.re ^ 2 + w.im ^ 2 = 2 := by
      simpa [Complex.normSq_apply, sq] using hw2
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.sub_im, Complex.one_im, Complex.div_ofNat_im, sub_zero]
    linarith
  rw [g, norm_neg, norm_div]
  have hns_eq : ‖w - (2 : ℂ) ^ (2 * crit t - 1)‖ = ‖w - 1‖ := by
    rw [Complex.norm_def, Complex.norm_def, hnum_ns]
  rw [hns_eq, div_self (norm_ne_zero_iff.mpr hden)]

private lemma g_ne_one (t : ℝ) : g t ≠ 1 := by
  intro hg
  set w : ℂ := (2 : ℂ) ^ crit t
  have hw2 : Complex.normSq w = 2 := two_cpow_crit_normSq t
  have hden : w - 1 ≠ 0 := two_cpow_crit_ne_one t
  have h1 : -(w - (2 : ℂ) ^ (2 * crit t - 1)) = w - 1 := by
    rw [g, neg_eq_iff_eq_neg, div_eq_iff hden] at hg
    linear_combination -hg
  rw [two_cpow_two_mul_sub_one] at h1
  have hquad : (w - 2) ^ 2 = 2 := by linear_combination 2 * h1
  have hns : Complex.normSq (w - 2) = 2 := by
    have : ‖(w - 2) ^ 2‖ = 2 := by rw [hquad]; norm_num
    rw [norm_pow, Complex.sq_norm] at this
    exact this
  have hre_sq : w.re ^ 2 + w.im ^ 2 = 2 := by
    simpa [Complex.normSq_apply, sq] using hw2
  have hre : w.re = 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.re_ofNat,
      Complex.sub_im, Complex.im_ofNat, sub_zero] at hns
    linarith
  have him2 : w.im ^ 2 = 1 := by
    rw [hre] at hre_sq
    linarith
  have hquad_im := congrArg Complex.im hquad
  simp only [sq, Complex.mul_im, Complex.sub_re, Complex.re_ofNat, Complex.sub_im,
    Complex.im_ofNat, sub_zero] at hquad_im
  rw [hre] at hquad_im
  have him0 : w.im = 0 := by linarith
  rw [him0] at him2
  norm_num at him2

private lemma continuous_g : Continuous g := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hcrit : Continuous crit := by unfold crit; fun_prop
  have hc1 : Continuous (fun t => (2 : ℂ) ^ crit t) :=
    Continuous.const_cpow hcrit (Or.inl h2)
  have hc2 : Continuous (fun t => (2 : ℂ) ^ (2 * crit t - 1)) :=
    Continuous.const_cpow ((continuous_const.mul hcrit).sub continuous_const) (Or.inl h2)
  exact ((hc1.sub hc2).div (hc1.sub continuous_const) two_cpow_crit_ne_one).neg

private noncomputable def phi (t : ℝ) : ℝ := Real.pi + Complex.arg (-g t)

private lemma neg_g_mem_slitPlane (t : ℝ) : -g t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hnorm : ‖-g t‖ = 1 := by simpa using g_norm t
  have him : (-g t).im = 0 := h.2
  have hre_sq : (-g t).re ^ 2 = 1 := by
    have := Complex.sq_norm (-g t)
    rw [hnorm, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at this
    exact this.symm
  have hre : (-g t).re = -1 := by nlinarith [h.1]
  have heq : -g t = -1 := Complex.ext (by simpa using hre) (by simpa using him)
  exact g_ne_one t (by linear_combination -heq)

private lemma continuous_phi : Continuous phi := by
  refine continuous_const.add ?_
  rw [continuous_iff_continuousAt]
  intro t
  exact (Complex.continuousAt_arg (neg_g_mem_slitPlane t)).comp
    (f := fun u : ℝ => -g u) continuous_g.continuousAt.neg

private lemma phi_bounds (t : ℝ) : 0 < phi t ∧ phi t < 2 * Real.pi := by
  have hlt : Complex.arg (-g t) < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) ?_
    intro heq
    have hmem := neg_g_mem_slitPlane t
    rw [Complex.arg_eq_pi_iff] at heq
    rw [Complex.mem_slitPlane_iff] at hmem
    rcases hmem with h1 | h2
    · linarith [heq.1]
    · exact h2 heq.2
  have hgt : -Real.pi < Complex.arg (-g t) := Complex.neg_pi_lt_arg _
  rw [phi]
  constructor <;> linarith

private lemma exp_phi_eq_g (t : ℝ) : Complex.exp (I * phi t) = g t := by
  have hnorm : ‖-g t‖ = 1 := by simpa using g_norm t
  rw [phi, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hexp : Complex.exp (I * (Complex.arg (-g t) : ℂ)) = -g t := by
    have := Complex.norm_mul_exp_arg_mul_I (-g t)
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at this
    exact this
  rw [show I * (Real.pi : ℂ) = (Real.pi : ℂ) * I by ring, Complex.exp_pi_mul_I, hexp]
  ring

private lemma chi_conj (z : ℂ) : chi (star z) = star (chi z) := by
  have h2arg : Complex.arg (2 : ℂ) ≠ Real.pi := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_ne_zero.symm
  have hpi_arg : Complex.arg (Real.pi : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have h2s : (2 : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((2 : ℂ) ^ z) := by
    rw [Complex.cpow_conj _ _ h2arg, map_ofNat]
  have hpis : (Real.pi : ℂ) ^ (starRingEnd ℂ z - 1) =
      starRingEnd ℂ ((Real.pi : ℂ) ^ (z - 1)) := by
    rw [show starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) by simp,
      Complex.cpow_conj _ _ hpi_arg, Complex.conj_ofReal]
  have hsin : Complex.sin ((Real.pi : ℂ) * starRingEnd ℂ z / 2) =
      starRingEnd ℂ (Complex.sin ((Real.pi : ℂ) * z / 2)) := by
    rw [show (Real.pi : ℂ) * starRingEnd ℂ z / 2 = starRingEnd ℂ ((Real.pi : ℂ) * z / 2) by
      simp [Complex.conj_ofReal, map_ofNat], Complex.sin_conj]
  have hgam : Complex.Gamma (1 - starRingEnd ℂ z) =
      starRingEnd ℂ (Complex.Gamma (1 - z)) := by
    rw [show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp, Complex.Gamma_conj]
  change (2 : ℂ) ^ (starRingEnd ℂ z) * (Real.pi : ℂ) ^ (starRingEnd ℂ z - 1) *
      Complex.sin ((Real.pi : ℂ) * starRingEnd ℂ z / 2) * Complex.Gamma (1 - starRingEnd ℂ z) =
    starRingEnd ℂ ((2 : ℂ) ^ z * (Real.pi : ℂ) ^ (z - 1) *
      Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.Gamma (1 - z))
  rw [map_mul, map_mul, map_mul, h2s, hpis, hsin, hgam]

private lemma sin_pi_crit_ne_zero (t : ℝ) : Complex.sin ((Real.pi : ℂ) * crit t) ≠ 0 := by
  rw [crit, mul_add, ← mul_assoc, show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring,
    Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul, add_zero,
    show (Real.pi : ℂ) * I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cos_mul_I]
  exact_mod_cast (Real.cosh_pos (Real.pi * t)).ne'

private lemma chi_mul_chi_one_sub (z : ℂ) (hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0) :
    chi z * chi (1 - z) = 1 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [chi, sub_sub_cancel]
  have h2mul : (2 : ℂ) ^ z * (2 : ℂ) ^ (1 - z) = 2 := by
    rw [← Complex.cpow_add _ _ h2, add_sub_cancel, Complex.cpow_one]
  have hpimul : (Real.pi : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ ((1 - z) - 1) = (Real.pi : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hpi, show z - 1 + (1 - z - 1) = (-1 : ℂ) by ring,
      Complex.cpow_neg_one]
  have hsin_half : Complex.sin ((Real.pi : ℂ) * (1 - z) / 2) =
      Complex.cos ((Real.pi : ℂ) * z / 2) := by
    rw [show (Real.pi : ℂ) * (1 - z) / 2 = Real.pi / 2 - (Real.pi : ℂ) * z / 2 by ring,
      Complex.sin_pi_div_two_sub]
  have hsin_prod : Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.sin ((Real.pi : ℂ) * (1 - z) / 2) =
      Complex.sin ((Real.pi : ℂ) * z) / 2 := by
    rw [hsin_half, show (Real.pi : ℂ) * z = 2 * ((Real.pi : ℂ) * z / 2) by ring,
      Complex.sin_two_mul]
    ring
  have hgam : Complex.Gamma (1 - z) * Complex.Gamma z = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) := by
    rw [mul_comm, Complex.Gamma_mul_Gamma_one_sub]
  calc
    ((2 : ℂ) ^ z * (Real.pi : ℂ) ^ (z - 1) * Complex.sin ((Real.pi : ℂ) * z / 2) *
        Complex.Gamma (1 - z)) *
      ((2 : ℂ) ^ (1 - z) * (Real.pi : ℂ) ^ (1 - z - 1) *
        Complex.sin ((Real.pi : ℂ) * (1 - z) / 2) * Complex.Gamma z)
      = ((2 : ℂ) ^ z * (2 : ℂ) ^ (1 - z)) * ((Real.pi : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ (1 - z - 1)) *
          (Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.sin ((Real.pi : ℂ) * (1 - z) / 2)) *
          (Complex.Gamma (1 - z) * Complex.Gamma z) := by ring
    _ = 2 * (Real.pi : ℂ)⁻¹ * (Complex.sin ((Real.pi : ℂ) * z) / 2) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
      rw [h2mul, hpimul, hsin_prod, hgam]
    _ = 1 := by field_simp [hpi, hsin]

private lemma f_mul_star (t : ℝ) : f t * star (f t) = 1 := by
  rw [f, ← chi_conj, ← one_sub_crit]
  exact chi_mul_chi_one_sub (crit t) (sin_pi_crit_ne_zero t)

private lemma f_norm (t : ℝ) : ‖f t‖ = 1 := by
  have h := congrArg Complex.re (f_mul_star t)
  have hns : Complex.normSq (f t) = 1 := by
    simpa [Complex.normSq_apply, Complex.mul_re, sq] using h
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, hns, Real.sqrt_one]

private lemma f_ne_zero (t : ℝ) : f t ≠ 0 := by
  intro h
  have := f_norm t
  rw [h, norm_zero] at this
  norm_num at this

private lemma sin_pi_crit_div_two_ne_zero (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) * crit t / 2) ≠ 0 := by
  intro h
  apply f_ne_zero t
  simp [f, chi, h]

private lemma gamma_one_sub_crit_ne_zero (t : ℝ) :
    Complex.Gamma (1 - crit t) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp [crit]
  norm_num

private lemma one_sub_crit_ne_neg_nat (t : ℝ) (m : ℕ) : 1 - crit t ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, crit_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma crit_ne_neg_nat (t : ℝ) (m : ℕ) : crit t ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [crit_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma hasDerivAt_Gamma_conj {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasDerivAt Complex.Gamma (star (deriv Complex.Gamma z)) (star z) := by
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma z) z :=
    (Complex.differentiableAt_Gamma z hz).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  have hconj : (fun t : ℂ => t⁻¹ • (Complex.Gamma (star z + t) - Complex.Gamma (star z))) =
      (fun t : ℂ => star ((star t)⁻¹ • (Complex.Gamma (z + star t) - Complex.Gamma z))) := by
    ext t
    have h1 := Complex.Gamma_conj (z + star t)
    have h2 := Complex.Gamma_conj z
    simp only [starRingEnd_apply] at h1 h2
    simp only [smul_eq_mul]
    rw [show star z + t = star (z + star t) by simp, h1, h2]
    simp
  rw [hconj]
  have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_star.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact star_ne_zero.mpr hw
  exact continuous_star.continuousAt.tendsto.comp (hd.comp hstar_tend)

private lemma digamma_conj {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    Complex.digamma (star z) = star (Complex.digamma z) := by
  have hgc : Complex.Gamma (star z) = star (Complex.Gamma z) := Complex.Gamma_conj z
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply,
    (hasDerivAt_Gamma_conj hz).deriv, hgc]
  simp

private noncomputable def lDeriv (t : ℝ) : ℂ :=
  I * ((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ) +
    ((Real.pi : ℂ) / 2) * (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
      Complex.sin ((Real.pi : ℂ) * crit t / 2)) -
    Complex.digamma (1 - crit t))

private lemma hasDerivAt_f (t : ℝ) : HasDerivAt f (f t * lDeriv t) t := by
  have hcrit : HasDerivAt crit I t := by
    have h1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℂ) + I * (u : ℂ)) (I * 1) t :=
      ((hasDerivAt_id t).ofReal_comp.const_mul I).const_add (1 / 2 : ℂ)
    exact h1.congr_deriv (by ring)
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have hlogpi : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) := by
    rw [← Complex.ofReal_log Real.pi_pos.le]
  have hd1 : HasDerivAt (fun u : ℝ => (2 : ℂ) ^ crit u)
      (I * ((2 : ℂ) ^ crit t * (Real.log 2 : ℂ))) t := by
    have hpow := (HasDerivAt.const_cpow (hasDerivAt_id (crit t)) (Or.inl h2)).scomp t hcrit
    exact hpow.congr_deriv (by rw [hlog2]; simp)
  have hd2 : HasDerivAt (fun u : ℝ => (Real.pi : ℂ) ^ (crit u - 1))
      (I * ((Real.pi : ℂ) ^ (crit t - 1) * (Real.log Real.pi : ℂ))) t := by
    have hsub : HasDerivAt (fun u : ℝ => crit u - 1) I t := hcrit.sub_const 1
    have hpow := (HasDerivAt.const_cpow (hasDerivAt_id (crit t - 1)) (Or.inl hpi)).scomp t hsub
    exact hpow.congr_deriv (by rw [hlogpi]; simp)
  have hd3 : HasDerivAt (fun u : ℝ => Complex.sin ((Real.pi : ℂ) * crit u / 2))
      (((Real.pi : ℂ) / 2 * I) * Complex.cos ((Real.pi : ℂ) * crit t / 2)) t := by
    have hin : HasDerivAt (fun u : ℝ => (Real.pi : ℂ) * crit u / 2) ((Real.pi : ℂ) / 2 * I) t :=
      ((hcrit.const_mul (Real.pi : ℂ)).div_const 2).congr_deriv (by ring)
    exact (Complex.hasDerivAt_sin _).scomp t hin
  have hd4 : HasDerivAt (fun u : ℝ => Complex.Gamma (1 - crit u))
      ((-I) * deriv Complex.Gamma (1 - crit t)) t := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - crit u) (-I) t := hcrit.const_sub 1
    have hgam := (Complex.differentiableAt_Gamma (1 - crit t) (one_sub_crit_ne_neg_nat t)).hasDerivAt
    exact hgam.scomp t hsub
  have hprod := ((hd1.mul hd2).mul hd3).mul hd4
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * crit t / 2) ≠ 0 := sin_pi_crit_div_two_ne_zero t
  have hgam_ne : Complex.Gamma (1 - crit t) ≠ 0 := gamma_one_sub_crit_ne_zero t
  have hdig : deriv Complex.Gamma (1 - crit t) =
      Complex.Gamma (1 - crit t) * Complex.digamma (1 - crit t) := by
    rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hgam_ne]
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, f, chi, lDeriv, hdig]
  have hcancel :
      (2 : ℂ) ^ crit t * (Real.pi : ℂ) ^ (crit t - 1) * Complex.sin ((Real.pi : ℂ) * crit t / 2) *
          Complex.Gamma (1 - crit t) *
        (I * ((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ) +
          ((Real.pi : ℂ) / 2) * (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
            Complex.sin ((Real.pi : ℂ) * crit t / 2)) -
          Complex.digamma (1 - crit t))) =
      (2 : ℂ) ^ crit t * (Real.pi : ℂ) ^ (crit t - 1) * Complex.Gamma (1 - crit t) * I *
        ((Real.log 2 : ℂ) * Complex.sin ((Real.pi : ℂ) * crit t / 2) +
         (Real.log Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * crit t / 2) +
         ((Real.pi : ℂ) / 2) * Complex.cos ((Real.pi : ℂ) * crit t / 2) -
         Complex.sin ((Real.pi : ℂ) * crit t / 2) * Complex.digamma (1 - crit t)) := by
    calc
      (2 : ℂ) ^ crit t * (Real.pi : ℂ) ^ (crit t - 1) * Complex.sin ((Real.pi : ℂ) * crit t / 2) *
          Complex.Gamma (1 - crit t) *
        (I * ((Real.log 2 : ℂ) + (Real.log Real.pi : ℂ) +
          ((Real.pi : ℂ) / 2) * (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
            Complex.sin ((Real.pi : ℂ) * crit t / 2)) -
          Complex.digamma (1 - crit t)))
        = (2 : ℂ) ^ crit t * (Real.pi : ℂ) ^ (crit t - 1) * Complex.Gamma (1 - crit t) * I *
            ((Real.log 2 : ℂ) * Complex.sin ((Real.pi : ℂ) * crit t / 2) +
             (Real.log Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * crit t / 2) +
             ((Real.pi : ℂ) / 2) * (Complex.sin ((Real.pi : ℂ) * crit t / 2) *
               (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
                 Complex.sin ((Real.pi : ℂ) * crit t / 2))) -
             Complex.sin ((Real.pi : ℂ) * crit t / 2) * Complex.digamma (1 - crit t)) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hsin_ne]
  rw [hcancel]
  ring

private lemma lDeriv_re_eq_zero (t : ℝ) : (lDeriv t).re = 0 := by
  have hd := hasDerivAt_f t
  have hre : HasDerivAt (fun u => (f u).re) (f t * lDeriv t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have him : HasDerivAt (fun u => (f u).im) (f t * lDeriv t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have h1 : HasDerivAt (fun u => (f u).re ^ 2) (2 * (f t).re * (f t * lDeriv t).re) t :=
    (hre.pow 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun u => (f u).im ^ 2) (2 * (f t).im * (f t * lDeriv t).im) t :=
    (him.pow 2).congr_deriv (by simp)
  have hns : HasDerivAt (fun u => (f u).re ^ 2 + (f u).im ^ 2)
      (2 * (f t).re * (f t * lDeriv t).re + 2 * (f t).im * (f t * lDeriv t).im) t :=
    h1.add h2
  have hconst : (fun u : ℝ => (f u).re ^ 2 + (f u).im ^ 2) = fun _ => (1 : ℝ) := by
    ext u
    have h := f_norm u
    have hns_u := Complex.sq_norm (f u)
    rw [h, one_pow, Complex.normSq_apply] at hns_u
    linarith [sq (f u).re, sq (f u).im]
  have hd0 : HasDerivAt (fun u => (f u).re ^ 2 + (f u).im ^ 2) 0 t := by
    rw [hconst]; exact hasDerivAt_const t 1
  have heq := hns.unique hd0
  have hns_t : (f t).re ^ 2 + (f t).im ^ 2 = 1 := by
    have h := f_norm t
    have hns_u := Complex.sq_norm (f t)
    rw [h, one_pow, Complex.normSq_apply] at hns_u
    linarith [sq (f t).re, sq (f t).im]
  simp only [Complex.mul_re, Complex.mul_im] at heq
  nlinarith

private noncomputable def thetaDeriv (t : ℝ) : ℝ := (lDeriv t).im

private lemma lDeriv_eq_I_mul_thetaDeriv (t : ℝ) : lDeriv t = I * thetaDeriv t := by
  apply Complex.ext
  · simp [thetaDeriv, lDeriv_re_eq_zero t]
  · simp [thetaDeriv]

private lemma thetaDeriv_eq (t : ℝ) :
    thetaDeriv t = Real.log 2 + Real.log Real.pi +
      (Real.pi / 2) * (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
        Complex.sin ((Real.pi : ℂ) * crit t / 2)).re -
      (Complex.digamma (crit t)).re := by
  have hdig : (Complex.digamma (1 - crit t)).re = (Complex.digamma (crit t)).re := by
    rw [one_sub_crit, digamma_conj (crit_ne_neg_nat t)]
    simp
  rw [thetaDeriv, lDeriv, Complex.I_mul, Complex.sub_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  rw [← hdig]
  ring

private def stripU : Set ℂ := {z : ℂ | (1 / 4 : ℝ) < z.re ∧ z.re < 3 / 4}

private lemma isOpen_stripU : IsOpen stripU :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma crit_mem_stripU (t : ℝ) : crit t ∈ stripU := by
  simp only [stripU, Set.mem_ofPred_eq, crit_re]
  norm_num

private lemma GammaSeq_diff_stripU (n : ℕ) :
    DifferentiableOn ℂ (fun z => Complex.GammaSeq z n) stripU := by
  intro z hz
  have hden : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ hzj
    have := congrArg Complex.re hzj
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [hz.1, Nat.cast_nonneg (α := ℝ) j]
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : Set.EqOn (fun z => Complex.GammaSeq z 0) (fun _ => 0) stripU := by
      intro w hw
      have hw0 : w ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp only [Complex.zero_re] at this
        linarith [hw.1]
      simp [Complex.GammaSeq, Complex.zero_cpow hw0]
    exact ((differentiableOn_const (0 : ℂ)).congr hzero) z hz
  · refine (((differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))).mul_const _).div
      (DifferentiableAt.fun_finsetProd fun j _ => differentiableAt_id.add_const _)
      hden).differentiableWithinAt

private lemma tendstoUniformlyOn_GammaSeq :
    TendstoUniformlyOn (fun n z => Complex.GammaSeq z n) Complex.Gamma atTop stripU := by
  let env : ℝ → ℝ := fun x => Real.exp (-x) * (x ^ (-3 / 4 : ℝ) + x ^ (-1 / 4 : ℝ))
  let diffEnv : ℕ → ℝ → ℝ := fun n x =>
    |(if x ≤ (n : ℝ) then (1 - x / n) ^ n else 0) - Real.exp (-x)| *
      (x ^ (-3 / 4 : ℝ) + x ^ (-1 / 4 : ℝ))
  have henv_int : Integrable env (volume.restrict (Ioi 0)) := by
    have h1_on : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 / 4 : ℝ) - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent (s := 1 / 4) (by norm_num)
    have h2_on : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((3 / 4 : ℝ) - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent (s := 3 / 4) (by norm_num)
    have h_eq : env = fun x : ℝ =>
        Real.exp (-x) * x ^ ((1 / 4 : ℝ) - 1) + Real.exp (-x) * x ^ ((3 / 4 : ℝ) - 1) := by
      ext x
      dsimp [env]
      rw [show (1 / 4 : ℝ) - 1 = (-3 / 4 : ℝ) by norm_num,
        show (3 / 4 : ℝ) - 1 = (-1 / 4 : ℝ) by norm_num]
      ring
    rw [h_eq]
    exact h1_on.integrable.add h2_on.integrable
  have hdiff_tend : Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), diffEnv n x) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence env ?_ henv_int ?_ ?_
    · intro n
      have hm : Measurable (diffEnv n) := by
        refine (Measurable.abs ?_).mul ?_
        · exact (Measurable.ite (measurableSet_Iic)
            ((measurable_const.sub (measurable_id.div_const _)).pow_const _) measurable_const).sub
            (Real.continuous_exp.comp continuous_neg).measurable
        · exact (measurable_id.pow_const _).add (measurable_id.pow_const _)
      exact hm.aestronglyMeasurable
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [mem_Ioi] at hx
      rw [Real.norm_eq_abs, abs_mul]
      have hpos : 0 ≤ x ^ (-3 / 4 : ℝ) + x ^ (-1 / 4 : ℝ) := by positivity
      rw [abs_of_nonneg hpos, abs_abs]
      refine mul_le_mul_of_nonneg_right ?_ hpos
      by_cases hxn : x ≤ (n : ℝ)
      · rw [if_pos hxn]
        have h0 : 0 ≤ (1 - x / n) ^ n := by
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _
        have hle := Real.one_sub_div_pow_le_exp_neg hxn
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        linarith
      · rw [if_neg hxn, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [mem_Ioi] at hx
      have hlim : Tendsto (fun n : ℕ => if x ≤ (n : ℝ) then (1 - x / n) ^ n else 0)
          atTop (𝓝 (Real.exp (-x))) := by
        apply Tendsto.congr'
        · filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
          rw [if_pos (Nat.ceil_le.mp hn)]
        · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
          ext n; ring_nf
      have h0 := (hlim.sub (tendsto_const_nhds (x := Real.exp (-x)))).abs.mul_const
        (x ^ (-3 / 4 : ℝ) + x ^ (-1 / 4 : ℝ))
      simpa [diffEnv] using h0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hdiff_tend ε hε
  filter_upwards [eventually_ge_atTop N0, eventually_ne_atTop 0] with
    n hn_ge hnne z hz
  have hn := hN0 n hn_ge
  rw [dist_comm, dist_eq_norm]
  have hzpos : 0 < z.re := by linarith [hz.1]
  have hseq := Complex.GammaSeq_eq_approx_Gamma_integral hzpos hnne
  have hgam := Complex.Gamma_eq_integral hzpos
  let fn : ℝ → ℂ := Set.indicator (Ioc 0 (n : ℝ)) fun x =>
    ((1 - x / n) ^ n : ℝ) * (x : ℂ) ^ (z - 1)
  let f0 : ℝ → ℂ := fun x => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)
  have hfn_int : Integrable fn (volume.restrict (Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    apply IntervalIntegrable.continuousOn_mul
    · refine intervalIntegral.intervalIntegrable_cpow' ?_
      simpa [sub_re] using hzpos
    · fun_prop
  have hf0_int : Integrable f0 (volume.restrict (Ioi 0)) := by
    have hreal_on : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (z.re - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent hzpos
    refine Integrable.mono hreal_on.integrable ?_ ?_
    · refine ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable).mul ?_
      have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (z - 1)) (Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
          Complex.ofReal_mem_slitPlane.mpr hx
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [mem_Ioi] at hx
      simp only [f0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re,
        Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)).le, le_rfl]
  have hseq_eq : Complex.GammaSeq z n = ∫ x in Ioi (0 : ℝ), fn x := by
    rw [hseq, intervalIntegral.integral_of_le (by positivity),
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  have hgam_eq : Complex.Gamma z = ∫ x in Ioi (0 : ℝ), f0 x := by
    rw [hgam, Complex.GammaIntegral]
  rw [hseq_eq, hgam_eq, ← integral_sub hfn_int hf0_int]
  have hbound : ‖∫ x in Ioi (0 : ℝ), (fn x - f0 x)‖ ≤ ∫ x in Ioi (0 : ℝ), diffEnv n x := by
    refine norm_integral_le_of_norm_le ?_ ?_
    · refine henv_int.mono ?_ ?_
      · have hm : Measurable (diffEnv n) := by
          refine (Measurable.abs ?_).mul ?_
          · exact (Measurable.ite (measurableSet_Iic)
              ((measurable_const.sub (measurable_id.div_const _)).pow_const _) measurable_const).sub
              (Real.continuous_exp.comp continuous_neg).measurable
          · exact (measurable_id.pow_const _).add (measurable_id.pow_const _)
        exact hm.aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with x hx
        rw [mem_Ioi] at hx
        rw [Real.norm_eq_abs, abs_mul]
        have hpos : 0 ≤ x ^ (-3 / 4 : ℝ) + x ^ (-1 / 4 : ℝ) := by positivity
        rw [abs_of_nonneg hpos, abs_abs]
        dsimp [env]
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
        refine mul_le_mul_of_nonneg_right ?_ hpos
        by_cases hxn : x ≤ (n : ℝ)
        · rw [if_pos hxn]
          have h0 : 0 ≤ (1 - x / n) ^ n := pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _
          have hle := Real.one_sub_div_pow_le_exp_neg hxn
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          linarith
        · rw [if_neg hxn, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [mem_Ioi] at hx
      have hpow_le : ‖(x : ℂ) ^ (z - 1)‖ ≤ x ^ (-3 / 4 : ℝ) + x ^ (-1 / 4 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
        rcases le_or_gt x 1 with hx1 | hx1
        · have hle : x ^ (z.re - 1) ≤ x ^ (-3 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hz.1])
          linarith [Real.rpow_pos_of_pos hx (-1 / 4 : ℝ)]
        · have hle : x ^ (z.re - 1) ≤ x ^ (-1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hz.2])
          linarith [Real.rpow_pos_of_pos hx (-3 / 4 : ℝ)]
      have hcoeff : fn x - f0 x =
          (((if x ≤ (n : ℝ) then (1 - x / n) ^ n else 0) - Real.exp (-x) : ℝ) : ℂ) *
            (x : ℂ) ^ (z - 1) := by
        by_cases hxn : x ≤ (n : ℝ)
        · simp [fn, f0, Set.indicator_of_mem (mem_Ioc.mpr ⟨hx, hxn⟩), if_pos hxn, sub_mul]
        · simp [fn, f0, Set.indicator_of_notMem (notMem_Ioc_of_gt (lt_of_not_ge hxn)), if_neg hxn]
      rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
  have hnonneg : 0 ≤ ∫ x in Ioi (0 : ℝ), diffEnv n x := by
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    rw [mem_Ioi] at hx
    exact mul_nonneg (abs_nonneg _) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hn
  exact lt_of_le_of_lt hbound hn

private lemma logDeriv_GammaSeq_eq {n : ℕ} (hn : n ≠ 0) {w : ℂ} (hw : 0 < w.re) :
    logDeriv (fun y : ℂ => Complex.GammaSeq y n) w =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹ := by
  have hnw : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hden : ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ hwj
    have := congrArg Complex.re hwj
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [hw, Nat.cast_nonneg (α := ℝ) j]
  have hld_div := logDeriv_div (f := fun y : ℂ => (n : ℂ) ^ y * (Nat.factorial n : ℂ))
    (g := fun y : ℂ => ∏ j ∈ Finset.range (n + 1), (y + (j : ℂ))) w
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hnw))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hden
    ((differentiableAt_id.const_cpow (Or.inl hnw)).mul_const _)
    (DifferentiableAt.fun_finsetProd fun j _ => differentiableAt_id.add_const _)
  have hpow_ld : logDeriv (fun y : ℂ => (n : ℂ) ^ y * (Nat.factorial n : ℂ)) w =
      Complex.log (n : ℂ) := by
    rw [logDeriv_mul_const _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have hd : HasDerivAt (fun y : ℂ => (n : ℂ) ^ y) ((n : ℂ) ^ w * Complex.log (n : ℂ)) w := by
      simpa using HasDerivAt.const_cpow (hasDerivAt_id w) (Or.inl hnw)
    rw [logDeriv_apply, hd.deriv]
    simp [mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hnw))]
  have hprod_ld : logDeriv (fun y : ℂ => ∏ j ∈ Finset.range (n + 1), (y + (j : ℂ))) w =
      ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹ := by
    rw [logDeriv_prod]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [logDeriv_apply]
      have hd : HasDerivAt (fun y : ℂ => y + (j : ℂ)) 1 w := (hasDerivAt_id w).add_const _
      rw [hd.deriv, one_div]
    · intro j _ h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [hw, Nat.cast_nonneg (α := ℝ) j]
    · intro j _
      exact differentiableAt_id.add_const _
  change logDeriv (fun y : ℂ => ((n : ℂ) ^ y * (Nat.factorial n : ℂ)) /
      ∏ j ∈ Finset.range (n + 1), (y + (j : ℂ))) w = _
  rw [hld_div, hpow_ld, hprod_ld]

private lemma continuousOn_deriv_Gamma_stripU : ContinuousOn (deriv Complex.Gamma) stripU := by
  have hloc := (tendstoUniformlyOn_GammaSeq.tendstoLocallyUniformlyOn).deriv
    (Eventually.of_forall GammaSeq_diff_stripU) isOpen_stripU
  refine hloc.continuousOn (Filter.Eventually.frequently ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  intro z hz
  have hnw : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hEq : Set.EqOn (deriv fun w => Complex.GammaSeq w n)
      (fun w => Complex.GammaSeq w n *
        (Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹)) stripU := by
    intro w hw
    have hwpos : 0 < w.re := by linarith [hw.1]
    have hden : ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ hwj
      have := congrArg Complex.re hwj
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [hwpos, Nat.cast_nonneg (α := ℝ) j]
    have hne : Complex.GammaSeq w n ≠ 0 := by
      rw [Complex.GammaSeq]
      exact div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hnw))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hden
    have hlogd := logDeriv_GammaSeq_eq hn hwpos
    dsimp only
    rw [← hlogd, logDeriv_apply, mul_div_cancel₀ _ hne]
  have hcont_rhs : ContinuousOn
      (fun w => Complex.GammaSeq w n *
        (Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (w + (j : ℂ))⁻¹)) stripU := by
    refine (GammaSeq_diff_stripU n).continuousOn.mul ?_
    refine continuousOn_const.sub (continuousOn_finsetSum _ fun j _ => ?_)
    refine (continuousOn_id.add continuousOn_const).inv₀ fun w hw h0 => ?_
    have := congrArg Complex.re h0
    simp only [Pi.add_apply, id_eq, Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [hw.1, Nat.cast_nonneg (α := ℝ) j]
  exact hcont_rhs.congr hEq z hz

private lemma continuous_thetaDeriv : Continuous thetaDeriv := by
  have hcrit : Continuous crit := by unfold crit; fun_prop
  have hdig_cont : Continuous (fun t => Complex.digamma (crit t)) := by
    have hmem : ∀ t : ℝ, crit t ∈ stripU := crit_mem_stripU
    have hgam_cont : Continuous (fun t => Complex.Gamma (crit t)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (Complex.continuousAt_Gamma (crit t) (crit_ne_neg_nat t)).comp hcrit.continuousAt
    have hdgam_cont : Continuous (fun t => deriv Complex.Gamma (crit t)) :=
      continuousOn_deriv_Gamma_stripU.comp_continuous hcrit hmem
    have : (fun t => Complex.digamma (crit t)) =
        fun t => deriv Complex.Gamma (crit t) / Complex.Gamma (crit t) := by
      ext t; rfl
    rw [this]
    refine hdgam_cont.div hgam_cont fun t => ?_
    exact Complex.Gamma_ne_zero_of_re_pos (by simp [crit])
  have htrig : Continuous (fun t : ℝ =>
      Complex.cos ((Real.pi : ℂ) * crit t / 2) /
        Complex.sin ((Real.pi : ℂ) * crit t / 2)) := by
    refine (Complex.continuous_cos.comp ?_).div (Complex.continuous_sin.comp ?_)
      sin_pi_crit_div_two_ne_zero
    all_goals exact (continuous_const.mul hcrit).div_const 2
  have : thetaDeriv = fun t : ℝ => Real.log 2 + Real.log Real.pi +
      (Real.pi / 2) * (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
        Complex.sin ((Real.pi : ℂ) * crit t / 2)).re -
      (Complex.digamma (crit t)).re := funext thetaDeriv_eq
  rw [this]
  exact (((continuous_const.add (continuous_const.mul (Complex.continuous_re.comp htrig))).sub
    (Complex.continuous_re.comp hdig_cont)))

private lemma tendsto_logDeriv_GammaSeq (t : ℝ) :
    Tendsto (fun n : ℕ => logDeriv (fun z => Complex.GammaSeq z n) (crit t))
      atTop (𝓝 (Complex.digamma (crit t))) := by
  rw [Complex.digamma_def]
  refine Complex.logDeriv_tendsto isOpen_stripU (crit_mem_stripU t)
    tendstoUniformlyOn_GammaSeq.tendstoLocallyUniformlyOn
    (Eventually.of_forall GammaSeq_diff_stripU) ?_
  exact Complex.Gamma_ne_zero_of_re_pos (by simp [crit])

private lemma logDeriv_GammaSeq_re (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (logDeriv (fun z => Complex.GammaSeq z n) (crit t)).re =
      Real.log n - ∑ j ∈ Finset.range (n + 1),
        ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2) := by
  have hld := logDeriv_GammaSeq_eq hn (by simp [crit] : 0 < (crit t).re)
  rw [hld, Complex.sub_re, show Complex.log (n : ℂ) = (Real.log n : ℂ) by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)], Complex.ofReal_re,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, crit_re, crit_im, Complex.natCast_re,
    Complex.natCast_im, add_zero, ← sq]
  ring

private lemma digamma_crit_re_lower (N : ℕ) {t : ℝ} (ht1 : 1 ≤ t) (htN : (N : ℝ) ≤ t ^ 2) :
    -Real.eulerMascheroniConstant - 1 / 2 +
      ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) ≤
      (Complex.digamma (crit t)).re := by
  let M : ℕ := Nat.floor (t ^ 2)
  have hNM : N ≤ M := Nat.le_floor htN
  have hM1 : 1 ≤ M := by
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    exact Nat.le_floor (by simpa using ht2)
  have ht_lim : Tendsto (fun n : ℕ => (logDeriv (fun z => Complex.GammaSeq z n) (crit t)).re)
      atTop (𝓝 (Complex.digamma (crit t)).re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp (tendsto_logDeriv_GammaSeq t)
  have hgamma_lim : Tendsto (fun n : ℕ => Real.log n - (harmonic (n + 1) : ℝ))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log (n + 1 : ℕ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - Real.log n) atTop (𝓝 0) :=
      (Real.tendsto_log_comp_add_sub_log 1).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => -((harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log ((n : ℝ) + 1) - Real.log n)) atTop (𝓝 (-Real.eulerMascheroniConstant - 0)) :=
      h1.neg.sub h2
    have h4 : (fun n : ℕ => -((harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log ((n : ℝ) + 1) - Real.log n)) =
        fun n : ℕ => Real.log n - (harmonic (n + 1) : ℝ) := by
      ext n; rw [Nat.cast_add, Nat.cast_one]; ring
    rw [h4, sub_zero] at h3
    exact h3
  have hrhs : Tendsto (fun n : ℕ => (Real.log n - (harmonic (n + 1) : ℝ)) - 1 / 2 +
      ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)))
      atTop (𝓝 (-Real.eulerMascheroniConstant - 1 / 2 +
        ∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)))) :=
    (hgamma_lim.sub tendsto_const_nhds).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hrhs ht_lim ?_
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  have hnne : n ≠ 0 := by omega
  rw [logDeriv_GammaSeq_re t hnne]
  have hharm : (harmonic (n + 1) : ℝ) = ∑ j ∈ Finset.range (n + 1), (1 / ((j : ℝ) + 1)) := by
    simp [harmonic, Rat.cast_sum]
  have hsplit : (Real.log n - (harmonic (n + 1) : ℝ)) +
      ∑ j ∈ Finset.range (n + 1),
        (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) =
      Real.log n - ∑ j ∈ Finset.range (n + 1),
        ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2) := by
    rw [hharm, Finset.sum_sub_distrib]
    ring
  rw [← hsplit]
  have hsum_split : ∑ j ∈ Finset.range (n + 1),
        (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) =
      ∑ j ∈ Finset.range N,
        (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) +
      ∑ j ∈ Finset.Ico N (M + 1),
        (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) +
      ∑ j ∈ Finset.Ico (M + 1) (n + 1),
        (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) := by
    have h1 : Finset.range (M + 1) = Finset.range N ∪ Finset.Ico N (M + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have h2 : Finset.range (n + 1) = Finset.range (M + 1) ∪ Finset.Ico (M + 1) (n + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h2, Finset.sum_union (Finset.disjoint_left.mpr (by simp; omega)), h1,
      Finset.sum_union (Finset.disjoint_left.mpr (by simp; omega))]
  have hmid : 0 ≤ ∑ j ∈ Finset.Ico N (M + 1),
      (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hjM : (j : ℝ) ≤ t ^ 2 := by
      have h1 : j ≤ M := Nat.lt_succ_iff.mp hj.2
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (sq_nonneg t))
    set u : ℝ := (j : ℝ) + 1 / 2
    have hu_pos : 0 < u := by positivity
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hden_pos : 0 < u ^ 2 + t ^ 2 := by positivity
    have hnum : 0 ≤ t ^ 2 - u / 2 := by
      dsimp [u]
      nlinarith [ht1]
    have heq : 1 / ((j : ℝ) + 1) - u / (u ^ 2 + t ^ 2) =
        (t ^ 2 - u / 2) / (((j : ℝ) + 1) * (u ^ 2 + t ^ 2)) := by
      have hj_eq : (j : ℝ) + 1 = u + 1 / 2 := by dsimp [u]; ring
      rw [hj_eq]
      field_simp
      ring
    rw [heq]
    positivity
  have htail : -(1 / 2 : ℝ) ≤ ∑ j ∈ Finset.Ico (M + 1) (n + 1),
      (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) := by
    have hterm : ∀ j ∈ Finset.Ico (M + 1) (n + 1),
        -(1 / 2 : ℝ) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) ≤
          1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      set u : ℝ := (j : ℝ) + 1 / 2
      have hu_ge : (j : ℝ) ≤ u := by dsimp [u]; linarith
      have hu_pos : 0 < u := by positivity
      have heq1 : 1 / ((j : ℝ) + 1) - u / (u ^ 2 + t ^ 2) =
          (t ^ 2 - u / 2) / (((j : ℝ) + 1) * (u ^ 2 + t ^ 2)) := by
        have hj_eq : (j : ℝ) + 1 = u + 1 / 2 := by dsimp [u]; ring
        rw [hj_eq]; field_simp; ring
      have hge1 : -(u / 2) / (((j : ℝ) + 1) * u ^ 2) ≤
          (t ^ 2 - u / 2) / (((j : ℝ) + 1) * (u ^ 2 + t ^ 2)) := by
        have h1 : -(u / 2) / (((j : ℝ) + 1) * u ^ 2) ≤ -(u / 2) / (((j : ℝ) + 1) * (u ^ 2 + t ^ 2)) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          gcongr
          linarith [sq_nonneg t]
        refine h1.trans ?_
        gcongr
        linarith [sq_nonneg t]
      have hge2 : -(1 / 2 : ℝ) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) ≤
          -(u / 2) / (((j : ℝ) + 1) * u ^ 2) := by
        have htel : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
          field_simp; ring
        have heq2 : -(u / 2) / (((j : ℝ) + 1) * u ^ 2) = -(1 / 2 : ℝ) * (1 / (u * ((j : ℝ) + 1))) := by
          field_simp
        rw [htel, heq2, neg_mul, neg_mul, neg_le_neg_iff]
        gcongr
      exact hge2.trans (hge1.trans_eq heq1.symm)
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum_le
    have htel_sum : ∑ j ∈ Finset.Ico (M + 1) (n + 1), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
        1 / ((M : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      have hsub := Finset.sum_Ico_sub (fun j : ℕ => (1 / (j : ℝ))) (by omega : M + 1 ≤ n + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hsub
      have hneg : ∑ j ∈ Finset.Ico (M + 1) (n + 1), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
          -∑ x ∈ Finset.Ico (M + 1) (n + 1), (1 / ((x : ℝ) + 1) - 1 / (x : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hneg, hsub]
      ring
    rw [htel_sum] at hsum_le
    have hbd : 1 / ((M : ℝ) + 1) - 1 / ((n : ℝ) + 1) ≤ 1 := by
      have hMpos : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have h1 : 1 / ((M : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hMpos (by positivity)
      have h2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    linarith [mul_le_mul_of_nonpos_left hbd (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  linarith [hsum_split]

private lemma tendsto_digamma_crit_re :
    Tendsto (fun t : ℝ => (Complex.digamma (crit t)).re) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hlog_ge : ∀ N : ℕ, Real.log ((N : ℝ) + 1) ≤ (harmonic N : ℝ) := by
    intro N
    have h := Real.strictMono_eulerMascheroniSeq.monotone (Nat.zero_le N)
    rw [Real.eulerMascheroniSeq_zero, Real.eulerMascheroniSeq] at h
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B + Real.eulerMascheroniConstant + 2 ≤ (harmonic N : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (B + Real.eulerMascheroniConstant + 2))
    refine ⟨M, ?_⟩
    have hlog : B + Real.eulerMascheroniConstant + 2 < Real.log ((M : ℝ) + 1) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
      linarith
    exact hlog.le.trans (hlog_ge M)
  have hterm_tend : ∀ j : ℕ,
      Tendsto (fun t : ℝ => ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) atTop (𝓝 0) := by
    intro j
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  have hsum_tend :
      Tendsto (fun t : ℝ => ∑ j ∈ Finset.range N,
        ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) fun j _ => hterm_tend j
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hsum_tend (1 / 2) (by norm_num)
  refine ⟨max (max 1 (Real.sqrt N)) T0, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htsq : (N : ℝ) ≤ t ^ 2 := by
    have h1 : Real.sqrt N ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have h2 : (Real.sqrt N) ^ 2 ≤ t ^ 2 := by nlinarith [Real.sqrt_nonneg N]
    rwa [Real.sq_sqrt (Nat.cast_nonneg N)] at h2
  have htT0 : ∑ j ∈ Finset.range N, ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2) ≤ 1 / 2 := by
    have hdist := hT0 t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at hdist
    linarith [le_abs_self (∑ j ∈ Finset.range N,
      ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2))]
  have hlow := digamma_crit_re_lower N ht1 htsq
  have hsplit_sum : ∑ j ∈ Finset.range N,
        (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2)) =
      (harmonic N : ℝ) - ∑ j ∈ Finset.range N,
        ((j : ℝ) + 1 / 2) / (((j : ℝ) + 1 / 2) ^ 2 + t ^ 2) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    simp [harmonic, Rat.cast_sum]
  linarith

private lemma cot_crit_norm_le {t : ℝ} (ht1 : 1 ≤ t) :
    ‖Complex.cos ((Real.pi : ℂ) * crit t / 2) /
      Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ ≤ 2 := by
  set z : ℂ := (Real.pi : ℂ) * crit t / 2
  have hcos : Complex.cos z = (Complex.exp (I * z) + Complex.exp (-(I * z))) / 2 := by
    rw [Complex.cos]
    ring_nf
  have hsin : Complex.sin z = (Complex.exp (-(I * z)) - Complex.exp (I * z)) * I / 2 := by
    rw [Complex.sin]
    ring_nf
  have hz_eq : z = ((Real.pi / 4 : ℝ) : ℂ) + I * ((Real.pi * t / 2 : ℝ) : ℂ) := by
    dsimp [z, crit]
    push_cast
    ring
  have hre_iz : (I * z).re = -(Real.pi * t / 2) := by
    rw [hz_eq]
    simp
  have ha : ‖Complex.exp (I * z)‖ = Real.exp (-(Real.pi * t / 2)) := by
    rw [Complex.norm_exp, hre_iz]
  have hb : ‖Complex.exp (-(I * z))‖ = Real.exp (Real.pi * t / 2) := by
    rw [Complex.norm_exp, Complex.neg_re, hre_iz, neg_neg]
  have hratio : 3 * Real.exp (-(Real.pi * t / 2)) ≤ Real.exp (Real.pi * t / 2) := by
    have h1 : (3 : ℝ) ≤ Real.exp (Real.pi * t) := by
      have hpi : 3 < Real.pi * t := by nlinarith [Real.pi_gt_three]
      linarith [Real.add_one_le_exp (Real.pi * t)]
    calc
      3 * Real.exp (-(Real.pi * t / 2))
          ≤ Real.exp (Real.pi * t) * Real.exp (-(Real.pi * t / 2)) := by
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (Real.pi * t + -(Real.pi * t / 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.pi * t / 2) := by ring_nf
  have hnum_le : ‖Complex.exp (I * z) + Complex.exp (-(I * z))‖ ≤
      (4 / 3 : ℝ) * Real.exp (Real.pi * t / 2) := by
    have := norm_add_le (Complex.exp (I * z)) (Complex.exp (-(I * z)))
    rw [ha, hb] at this
    linarith
  have hden_ge : (2 / 3 : ℝ) * Real.exp (Real.pi * t / 2) ≤
      ‖Complex.exp (-(I * z)) - Complex.exp (I * z)‖ := by
    have := norm_sub_norm_le (Complex.exp (-(I * z))) (Complex.exp (I * z))
    rw [ha, hb] at this
    linarith
  have hdiv_eq : Complex.cos z / Complex.sin z =
      ((Complex.exp (I * z) + Complex.exp (-(I * z))) /
        (Complex.exp (-(I * z)) - Complex.exp (I * z))) / I := by
    rw [hcos, hsin]
    field_simp [Complex.I_ne_zero]
  rw [hdiv_eq, norm_div, Complex.norm_I, div_one, norm_div]
  refine div_le_of_le_mul₀ (norm_nonneg _) (by norm_num) ?_
  linarith

private noncomputable def theta (t : ℝ) : ℝ :=
  Complex.arg (f 0) + ∫ u in (0 : ℝ)..t, thetaDeriv u

private lemma hasDerivAt_theta (t : ℝ) : HasDerivAt theta (thetaDeriv t) t := by
  have hint : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, thetaDeriv u) (thetaDeriv t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_thetaDeriv.intervalIntegrable 0 t)
      (continuous_thetaDeriv.stronglyMeasurableAtFilter _ _)
      continuous_thetaDeriv.continuousAt
  exact hint.const_add (Complex.arg (f 0))

private lemma continuous_theta : Continuous theta := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hasDerivAt_theta t).continuousAt

private lemma exp_theta_eq_f (t : ℝ) : Complex.exp (I * theta t) = f t := by
  let h : ℝ → ℂ := fun u => f u * Complex.exp (-I * theta u)
  have hderiv : ∀ u : ℝ, HasDerivAt h 0 u := by
    intro u
    have hf := hasDerivAt_f u
    have hth : HasDerivAt (fun x : ℝ => -I * (theta x : ℂ)) (-I * thetaDeriv u) u := by
      have h1 : HasDerivAt (fun x : ℝ => (theta x : ℂ)) (thetaDeriv u : ℂ) u :=
        (hasDerivAt_theta u).ofReal_comp
      simpa using h1.const_mul (-I)
    have hexp := hth.cexp
    have hprod := hf.mul hexp
    have hzero : f u * lDeriv u * Complex.exp (-I * (theta u : ℂ)) +
        f u * (Complex.exp (-I * (theta u : ℂ)) * (-I * (thetaDeriv u : ℂ))) = 0 := by
      rw [lDeriv_eq_I_mul_thetaDeriv u]
      ring
    exact hzero ▸ hprod
  have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
    (fun u => (hderiv u).deriv) t 0
  have h0 : h 0 = 1 := by
    dsimp [h]
    rw [theta, intervalIntegral.integral_same, add_zero]
    have harg : Complex.exp (I * (Complex.arg (f 0) : ℂ)) = f 0 := by
      have := Complex.norm_mul_exp_arg_mul_I (f 0)
      rw [f_norm 0, Complex.ofReal_one, one_mul, mul_comm] at this
      exact this
    calc
      f 0 * Complex.exp (-I * (Complex.arg (f 0) : ℂ))
          = Complex.exp (I * (Complex.arg (f 0) : ℂ)) * Complex.exp (-(I * (Complex.arg (f 0) : ℂ))) := by
        rw [harg]; ring_nf
      _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have ht1 : f t * Complex.exp (-I * theta t) = 1 := hconst.trans h0
  calc
    Complex.exp (I * theta t) = 1 * Complex.exp (I * theta t) := (one_mul _).symm
    _ = (f t * Complex.exp (-I * theta t)) * Complex.exp (I * theta t) := by rw [ht1]
    _ = f t * (Complex.exp (-I * theta t) * Complex.exp (I * theta t)) := by ring
    _ = f t * 1 := by rw [← Complex.exp_add, show -I * (theta t : ℂ) + I * (theta t : ℂ) = 0 by ring,
      Complex.exp_zero]
    _ = f t := mul_one _

private lemma tendsto_theta_atBot : Tendsto theta atTop atBot := by
  have hev : ∀ᶠ t : ℝ in atTop, thetaDeriv t ≤ -1 := by
    have hlim := tendsto_atTop_atTop.mp tendsto_digamma_crit_re
      (Real.log 2 + Real.log Real.pi + Real.pi + 1)
    obtain ⟨T1, hT1⟩ := hlim
    rw [eventually_atTop]
    refine ⟨max 1 T1, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have hdig := hT1 t ((le_max_right _ _).trans ht)
    have hcot := cot_crit_norm_le ht1
    have hre_le : (Complex.cos ((Real.pi : ℂ) * crit t / 2) /
        Complex.sin ((Real.pi : ℂ) * crit t / 2)).re ≤ 2 :=
      (Complex.re_le_norm _).trans hcot
    rw [thetaDeriv_eq]
    nlinarith [Real.pi_pos]
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev
  rw [tendsto_atTop_atBot]
  intro B
  refine ⟨max T0 (T0 + theta T0 - B), fun t ht => ?_⟩
  have htT0 : T0 ≤ t := (le_max_left _ _).trans ht
  have hsplit : theta t = theta T0 + ∫ u in T0..t, thetaDeriv u := by
    have hi : IntervalIntegrable thetaDeriv volume 0 T0 :=
      continuous_thetaDeriv.intervalIntegrable 0 T0
    have hi2 : IntervalIntegrable thetaDeriv volume T0 t :=
      continuous_thetaDeriv.intervalIntegrable T0 t
    rw [theta, theta, add_assoc, intervalIntegral.integral_add_adjacent_intervals hi hi2]
  have hint_le : ∫ u in T0..t, thetaDeriv u ≤ -(t - T0) := by
    have h1 : ∫ u in T0..t, thetaDeriv u ≤ ∫ _ in T0..t, (-1 : ℝ) := by
      refine intervalIntegral.integral_mono_on htT0
        (continuous_thetaDeriv.intervalIntegrable T0 t) (intervalIntegrable_const) ?_
      intro u hu
      exact hT0 u hu.1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hB : T0 + theta T0 - B ≤ t := (le_max_right _ _).trans ht
  linarith

end OMA.P_mo_209033

theorem OMA.solution : type_of% @OMA.S_mo_209033.main := by
  have hnot : ¬ BddAbove {t : ℝ | OMA.P_mo_209033.f t = OMA.P_mo_209033.g t} := by
    intro ⟨M, hM⟩
    let h : ℝ → ℝ := fun t => OMA.P_mo_209033.theta t - OMA.P_mo_209033.phi t
    have hcont : Continuous h :=
      OMA.P_mo_209033.continuous_theta.sub OMA.P_mo_209033.continuous_phi
    have htend : Filter.Tendsto h Filter.atTop Filter.atBot := by
      refine tendsto_atBot_mono (fun t => ?_) OMA.P_mo_209033.tendsto_theta_atBot
      dsimp [h]
      linarith [(OMA.P_mo_209033.phi_bounds t).1]
    let t0 : ℝ := M + 1
    let k : ℤ := ⌊h t0 / (2 * Real.pi)⌋ - 1
    have hkt0 : 2 * Real.pi * (k : ℝ) < h t0 := by
      have hfl : (⌊h t0 / (2 * Real.pi)⌋ : ℝ) ≤ h t0 / (2 * Real.pi) := Int.floor_le _
      have hfl' : 2 * Real.pi * (⌊h t0 / (2 * Real.pi)⌋ : ℝ) ≤ h t0 := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp hfl
      have hk_eq : (k : ℝ) = (⌊h t0 / (2 * Real.pi)⌋ : ℝ) - 1 := by push_cast [k]; ring
      rw [hk_eq]
      linarith [Real.pi_pos]
    obtain ⟨T1, hT1⟩ := Filter.tendsto_atTop_atBot.mp htend (2 * Real.pi * (k : ℝ) - 1)
    let t1 : ℝ := max (t0 + 1) T1
    have ht01 : t0 ≤ t1 := by linarith [le_max_left (t0 + 1) T1]
    have ht1_le : h t1 ≤ 2 * Real.pi * (k : ℝ) := by
      linarith [hT1 t1 (le_max_right (t0 + 1) T1)]
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' ht01 hcont.continuousOn
      ⟨ht1_le, hkt0.le⟩
    have hfg : OMA.P_mo_209033.f t = OMA.P_mo_209033.g t := by
      rw [← OMA.P_mo_209033.exp_theta_eq_f, ← OMA.P_mo_209033.exp_phi_eq_g]
      have hth_eq : (OMA.P_mo_209033.theta t : ℂ) =
          (OMA.P_mo_209033.phi t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ)) := by
        have hreal : OMA.P_mo_209033.theta t = OMA.P_mo_209033.phi t + k * (2 * Real.pi) := by
          dsimp [h] at ht_eq
          linarith
        exact_mod_cast hreal
      rw [show Complex.I * (OMA.P_mo_209033.theta t : ℂ) =
          Complex.I * (OMA.P_mo_209033.phi t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
        rw [hth_eq]; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hleM := hM hfg
    linarith [ht_mem.1]
  have hinf_t : {t : ℝ | OMA.P_mo_209033.f t = OMA.P_mo_209033.g t}.Infinite :=
    fun hfin => hnot hfin.bddAbove
  refine (hinf_t.image OMA.P_mo_209033.crit_inj.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨OMA.P_mo_209033.crit_re t, ?_⟩
  have hsum : OMA.P_mo_209033.f t + -OMA.P_mo_209033.g t = 0 := by rw [ht, add_neg_cancel]
  simpa [OMA.P_mo_209033.f, OMA.P_mo_209033.chi, OMA.P_mo_209033.g] using hsum

