import OMAStatements.S_mo_67011
import Mathlib

open OMA.S_mo_67011
open MeasureTheory Set Filter Topology
open scoped Interval

private lemma segmentPoint_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : segmentPoint z s ∈ Complex.slitPlane := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [segmentPoint, Complex.mem_slitPlane_iff]
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hz_pos | hz_im
  · left
    have : (segmentPoint z s).re = (1 - s) + s * z.re := by
      simp [segmentPoint]; ring
    linarith [hs.2, mul_pos hs0 hz_pos]
  · right
    have : (segmentPoint z s).im = s * z.im := by
      simp [segmentPoint]
    simp [this, hs0.ne', hz_im]

private lemma hasDerivAt_seriesTerm (n : ℕ) (w : ℂ) :
    HasDerivAt (seriesTerm n) (-((-w) ^ n / ((n + 1).factorial : ℂ))) w := by
  unfold seriesTerm
  have h1 : HasDerivAt (fun x : ℂ => (-x) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * (-w) ^ n * (-1)) w := by
    have hpow := (hasDerivAt_pow (n + 1) (-w)).comp w (hasDerivAt_neg w)
    simpa [Function.comp_def, Nat.add_sub_cancel] using hpow
  have h2 := h1.div_const (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))
  refine h2.congr_deriv ?_
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn]

private lemma seriesTerm_summable (w : ℂ) : Summable fun n : ℕ => seriesTerm n w := by
  have h_exp : Summable fun n : ℕ => ‖w‖ ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖w‖
  have h_shift : Summable fun n : ℕ => ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (summable_nat_add_iff 1).mpr h_exp
  refine Summable.of_norm_bounded h_shift fun n => ?_
  simp only [seriesTerm, norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
  have hfac : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
  calc
    ‖w‖ ^ (n + 1) / ((n + 1 : ℕ) * ((n + 1).factorial : ℝ))
        ≤ ‖w‖ ^ (n + 1) / (1 * ((n + 1).factorial : ℝ)) := by
          gcongr
    _ = ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by rw [one_mul]

private lemma hasDerivAt_series (w : ℂ) :
    HasDerivAt (fun z => series z) (∑' n : ℕ, -((-w) ^ n / ((n + 1).factorial : ℂ))) w := by
  let R : ℝ := ‖w‖ + 1
  have ht_open : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have ht_conn : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have hw_mem : w ∈ Metric.ball (0 : ℂ) R := by
    simp [R, Metric.mem_ball, dist_zero_right]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp [R, Metric.mem_ball]; positivity
  have hu : Summable fun n : ℕ => R ^ n / ((n + 1).factorial : ℝ) := by
    have h1 : Summable fun n : ℕ => R ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial R)
    have hR : 0 < R := by positivity
    refine (h1.mul_left R⁻¹).congr fun n => ?_
    rw [pow_succ']
    field_simp [hR.ne']
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) R →
      ‖-((-y) ^ n / ((n + 1).factorial : ℂ))‖ ≤ R ^ n / ((n + 1).factorial : ℝ) := by
    intro n y hy
    simp only [norm_neg, norm_div, norm_pow, Complex.norm_natCast]
    have hyR : ‖y‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    gcongr
  exact hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn
    (fun n y _ => hasDerivAt_seriesTerm n y) hg' h0_mem (seriesTerm_summable 0) hw_mem

private lemma hasDerivAt_series_ne_zero {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun z => series z) ((Complex.exp (-w) - 1) / w) w := by
  refine (hasDerivAt_series w).congr_deriv ?_
  have hexp : Complex.exp (-w) = ∑' n : ℕ, (-w) ^ n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have h_summ : Summable fun n : ℕ => (-w) ^ n / (n.factorial : ℂ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖w‖) fun n => ?_
    simp [norm_pow]
  have hsplit := h_summ.tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  have hshift : w * (∑' n : ℕ, -((-w) ^ n / ((n + 1).factorial : ℂ))) =
      (∑' n : ℕ, (-w) ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [pow_succ']
    ring
  rw [eq_div_iff hw, mul_comm, hshift, hexp, hsplit]
  ring

private lemma hasDerivAt_antideriv {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun z => -Complex.log z - series z) (-(Complex.exp (-w) / w)) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hlog := Complex.hasDerivAt_log hw
  have hser := hasDerivAt_series_ne_zero hw0
  refine (hlog.neg.sub hser).congr_deriv ?_
  field_simp [hw0]
  ring

private lemma series_zero : series 0 = 0 := by
  simp [series, seriesTerm]

private lemma intervalIntegrable_one_sub_exp_neg_div :
    IntervalIntegrable (fun t : ℝ => (1 - Real.exp (-t)) / t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 ?_
  · exact (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn.div
      continuousOn_id fun t ht => ht.1.ne').aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    have h_nn : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    have h_le : 1 - Real.exp (-t) ≤ t := by
      linarith [Real.add_one_le_exp (-t)]
    rw [abs_of_nonneg h_nn, div_le_one ht.1]
    exact h_le

private lemma neg_series_one_eq_integral :
    -series 1 = ((∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t : ℝ) : ℂ) := by
  have hf_cont : ContinuousOn (fun t : ℝ => -series (t : ℂ)) (Icc 0 1) := by
    have hdiff : Differentiable ℝ (fun t : ℝ => -series (t : ℂ)) := by
      intro t
      exact ((hasDerivAt_series (t : ℂ)).comp_ofReal).neg.differentiableAt
    exact hdiff.continuous.continuousOn
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -series (x : ℂ)) (((1 - Real.exp (-t)) / t : ℝ) : ℂ) t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have h1 := ((hasDerivAt_series_ne_zero ht0).comp_ofReal).neg
    refine h1.congr_deriv ?_
    push_cast
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (((1 - Real.exp (-t)) / t : ℝ) : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegrable_one_sub_exp_neg_div)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf_cont hf_deriv hint
  rw [show (-series ((0 : ℝ) : ℂ)) = 0 by simp [series_zero], sub_zero] at hftc
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← hftc]
  exact intervalIntegral.integral_ofReal

private lemma integral_log_mul_exp_neg_Ioi_zero :
    ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have h_gamma : HasDerivAt Complex.Gamma
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) 1 := by
    have h_int := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
    have h_eq : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
      have h_open : IsOpen {s : ℂ | 0 < s.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
      filter_upwards [h_open.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
      exact Complex.Gamma_eq_integral hs
    exact h_int.congr_of_eventuallyEq h_eq
  have h_real_c : HasDerivAt (fun x : ℝ => (Real.Gamma x : ℂ))
      (∫ t : ℝ in Ioi 0, Complex.ofReal (Real.log t * Real.exp (-t))) 1 := by
    have h1 := h_gamma.comp_ofReal
    have h2 : (fun x : ℝ => Complex.Gamma (x : ℂ)) = fun x : ℝ => (Real.Gamma x : ℂ) := by
      ext x; exact Complex.Gamma_ofReal x
    rw [h2] at h1
    refine h1.congr_deriv ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [Complex.cpow_zero]
  have h_real_c2 : HasDerivAt (fun x : ℝ => (Real.Gamma x : ℂ))
      ((-Real.eulerMascheroniConstant : ℝ) : ℂ) 1 :=
    Real.hasDerivAt_Gamma_one.ofReal_comp
  have h_uniq := h_real_c.unique h_real_c2
  rw [integral_complex_ofReal] at h_uniq
  exact Complex.ofReal_inj.mp h_uniq

private lemma integrableOn_log_mul_exp_neg_Ioc :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioc 0 1) := by
  have hlog : IntegrableOn Real.log (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_log'
  refine hlog.norm.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono fun t ht => ht.1.ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))

private lemma integrableOn_log_mul_exp_neg_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 1) := by
  have h2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 1) := by
    have hg := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    refine (hg.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  refine h2.mono' ?_ ?_
  · exact ((Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans ht).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nn, abs_of_pos (Real.exp_pos (-t))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-t)).le
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)).trans (by linarith)

private lemma integrableOn_exp_neg_div_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi 1) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 1) := by
    have hg := Real.GammaIntegral_convergent (s := 1) zero_lt_one
    refine (hg.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  refine h1.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.div
      continuousOn_id fun t ht => (zero_lt_one.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos (-t)), abs_of_pos (zero_lt_one.trans ht)]
    exact div_le_self (Real.exp_pos (-t)).le ht.le

private lemma integral_Ioc_zero_one_identity :
    ∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t) =
      - ∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t := by
  let f : ℝ → ℝ := fun t => Real.log t * (1 - Real.exp (-t))
  let f' : ℝ → ℝ := fun t => (1 - Real.exp (-t)) / t + Real.log t * Real.exp (-t)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have hlog := Real.hasDerivAt_log ht.1.ne'
    have hexp : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-t)) t := by
      have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1
      refine h1.congr_deriv ?_
      ring
    refine (hlog.mul hexp).congr_deriv ?_
    simp only [f']
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 - Real.exp (-t)) / t) volume 0 1 :=
    intervalIntegrable_one_sub_exp_neg_div
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.log t * Real.exp (-t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_log_mul_exp_neg_Ioc
  have ha : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h_mul := tendsto_log_mul_rpow_nhdsGT_zero one_pos
      simpa [Real.rpow_one, mul_comm] using h_mul
    have h2 : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h_der : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
        have h_exp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
          have h0 := (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg 0)
          simpa [Function.comp_def] using h0
        simpa using h_exp.const_sub 1
      have h_sl := h_der.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht => ne_of_gt (mem_Ioi.mp ht))
      refine h_sl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [div_eq_inv_mul]
    have hmul : Tendsto (fun t : ℝ => (t * Real.log t) * ((1 - Real.exp (-t)) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 * 1)) := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [f]
    field_simp [ht.ne']
  have hb : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hf_cont : ContinuousAt f 1 :=
      (Real.continuousAt_log one_ne_zero).mul
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt
    have hf1 : f 1 = 0 := by simp [f]
    rw [← hf1]
    exact hf_cont.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (hint1.add hint2) ha hb
  rw [sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  rw [← intervalIntegral.integral_of_le zero_le_one]
  linarith

private lemma integral_Ioi_one_identity :
    ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t) =
      ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t := by
  let f : ℝ → ℝ := fun t => Real.log t * (-Real.exp (-t))
  let f' : ℝ → ℝ := fun t => -(Real.exp (-t) / t) + Real.log t * Real.exp (-t)
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have hexp : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
      have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
      refine h1.congr_deriv ?_
      ring
    refine (hlog.mul hexp).congr_deriv ?_
    simp only [f']
    ring
  have hf_top : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun t : ℝ => (Real.log t / t) * (t * Real.exp (-t))) atTop (𝓝 (0 * 0)) :=
      hlog.mul h1
    rw [mul_zero] at h2
    have h3 : Tendsto (fun t : ℝ => -((Real.log t / t) * (t * Real.exp (-t)))) atTop (𝓝 0) := by
      simpa using h2.neg
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [f]
    field_simp [ht.ne']
  have hint_tot : IntegrableOn f' (Ioi 1) :=
    integrableOn_exp_neg_div_Ioi_one.neg.add integrableOn_log_mul_exp_neg_Ioi_one
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_tot hf_top
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1, sub_zero] at hftc
  have hadd : ∫ t in Ioi (1 : ℝ), f' t =
      (∫ t in Ioi (1 : ℝ), -(Real.exp (-t) / t)) +
        ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t) :=
    integral_add integrableOn_exp_neg_div_Ioi_one.neg integrableOn_log_mul_exp_neg_Ioi_one
  have hneg : ∫ t in Ioi (1 : ℝ), -(Real.exp (-t) / t) =
      - ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t :=
    integral_neg _
  linarith

private lemma base_identity_one :
    ((∫ t in Ioi (1 : ℝ), Real.exp (-t) / t : ℝ) : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - series 1 := by
  have h_split : ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) =
      (∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t)) +
        ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      integrableOn_log_mul_exp_neg_Ioc integrableOn_log_mul_exp_neg_Ioi_one]
  rw [integral_log_mul_exp_neg_Ioi_zero, integral_Ioc_zero_one_identity,
    integral_Ioi_one_identity] at h_split
  have hreal : ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t =
      -Real.eulerMascheroniConstant + ∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t := by
    linarith
  have hc : ((∫ t in Ioi (1 : ℝ), Real.exp (-t) / t : ℝ) : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) +
        ((∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hc, ← neg_series_one_eq_integral]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_67011.main := by
  intro z hz
  let F : ℝ → ℂ := fun s => -Complex.log (segmentPoint z s) - series (segmentPoint z s)
  let F' : ℝ → ℂ := fun s => -(Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt F (F' s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hsp : segmentPoint z s ∈ Complex.slitPlane := segmentPoint_mem_slitPlane hz hs
    have hseg : HasDerivAt (fun t : ℝ => segmentPoint z t) (z - 1) s := by
      have : (fun t : ℝ => segmentPoint z t) = fun t : ℝ => 1 + (t : ℂ) * (z - 1) := rfl
      rw [this]
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (z - 1)).const_add 1
    exact (hasDerivAt_antideriv hsp).comp s hseg
  have hint : IntervalIntegrable F' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hcont_seg : Continuous (fun s : ℝ => segmentPoint z s) := by
      unfold segmentPoint; fun_prop
    exact (((Complex.continuous_exp.comp hcont_seg.neg).continuousOn.div hcont_seg.continuousOn
      fun s hs => Complex.slitPlane_ne_zero (segmentPoint_mem_slitPlane hz hs)).neg.mul
      continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = -series 1 := by
    simp [F, segmentPoint, Complex.log_one]
  have hF1 : F 1 = -Complex.log z - series z := by
    simp [F, segmentPoint]
  have hint_neg :
      - ∫ s in (0 : ℝ)..1, (Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1) =
        F 1 - F 0 := by
    rw [← hftc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [F']
  unfold exponentialIntegral
  rw [sub_eq_add_neg, hint_neg, hF1, hF0, base_identity_one]
  ring
