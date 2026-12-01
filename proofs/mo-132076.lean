import OMAStatements.S_mo_132076
import Mathlib

namespace OMA.G132076

noncomputable def g (r : ℝ) : ℝ := Real.exp (-r) / r ^ 2

noncomputable def J (z : ℝ) : ℝ := ∫ r in Set.Ioi z, g r

theorem g_cont : ContinuousOn g (Set.Ioi 0) := by
  unfold g
  exact (Real.continuous_exp.comp continuous_neg).continuousOn.div (continuousOn_pow 2)
    (fun r hr => pow_ne_zero 2 (ne_of_gt hr))

theorem g_nonneg (r : ℝ) (hr : 0 < r) : 0 ≤ g r := by unfold g; positivity

theorem g_le (r : ℝ) (hr : 0 < r) : g r ≤ 1 / r ^ 2 := by
  unfold g
  have : Real.exp (-r) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h2 : (0 : ℝ) < r ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right h2]; exact this

theorem g_int (z : ℝ) (hz : 0 < z) : MeasureTheory.IntegrableOn g (Set.Ioi z) := by
  have h1 : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi z) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hz
  refine MeasureTheory.Integrable.mono' h1 ?_ ?_
  · exact (g_cont.mono (Set.Ioi_subset_Ioi hz.le)).aestronglyMeasurable measurableSet_Ioi
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun r hr => ?_)
    have hr0 : 0 < r := lt_trans hz hr
    rw [Real.norm_of_nonneg (g_nonneg r hr0), Real.rpow_neg hr0.le, Real.rpow_two]
    simpa [one_div] using g_le r hr0


theorem J_hasDeriv (z : ℝ) (hz : 0 < z) : HasDerivAt J (-g z) z := by
  have hint : ∀ y : ℝ, 0 < y → J y = J z + ∫ r in y..z, g r := by
    intro y hy
    have := intervalIntegral.integral_Ioi_sub_Ioi' (f := g) (μ := MeasureTheory.volume) (g_int y hy) (g_int z hz)
    unfold J; linarith
  have hcont : ContinuousAt g z := g_cont.continuousAt (Ioi_mem_nhds hz)
  have hii : IntervalIntegrable g MeasureTheory.volume z z := by simp
  have hmeas : StronglyMeasurableAtFilter g (nhds z) := by
    exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi g_cont z hz
  have hd := intervalIntegral.integral_hasDerivAt_left (a := z) (b := z) hii hmeas hcont
  have hd2 := hd.const_add (J z)
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact hint y hy


theorem J_nonneg (z : ℝ) (hz : 0 < z) : 0 ≤ J z := by
  unfold J
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun r hr => g_nonneg r (lt_trans hz hr))

theorem J_le (z : ℝ) (hz : 0 < z) : J z ≤ 1 / z := by
  unfold J
  have h1 : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi z) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hz
  have h2 : ∫ r in Set.Ioi z, r ^ (-2 : ℝ) = 1 / z := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hz]
    norm_num [Real.rpow_neg_one]
  rw [← h2]
  refine MeasureTheory.setIntegral_mono_on (g_int z hz) h1 measurableSet_Ioi (fun r hr => ?_)
  have hr0 : 0 < r := lt_trans hz hr
  rw [Real.rpow_neg hr0.le, Real.rpow_two]
  simpa [one_div] using g_le r hr0

theorem J_low (z ε : ℝ) (hz : 0 < z) (hzε : z < ε) :
    Real.exp (-ε) * (1 / z - 1 / ε) ≤ J z := by
  have h1 := intervalIntegral.integral_Ioi_sub_Ioi' (f := g) (μ := MeasureTheory.volume)
    (g_int z hz) (g_int ε (lt_trans hz hzε))
  have h2 : Real.exp (-ε) * (1 / z - 1 / ε) ≤ ∫ r in z..ε, g r := by
    have hc : ∫ r in z..ε, Real.exp (-ε) / r ^ 2 = Real.exp (-ε) * (1 / z - 1 / ε) := by
      have : ∫ r in z..ε, Real.exp (-ε) / r ^ 2 = Real.exp (-ε) * ∫ r in z..ε, r ^ (-2 : ℤ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun r _ => ?_)
        simp [div_eq_mul_inv]
      rw [this, integral_zpow (Or.inr ⟨by norm_num, by
        rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith⟩)]
      norm_num
      field_simp
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on hzε.le ?_ ?_ (fun r hr => ?_)
    · apply ContinuousOn.intervalIntegrable
      exact (continuousOn_const.div (continuousOn_pow 2) (fun r hr => pow_ne_zero 2 (by
        rw [Set.mem_uIcc] at hr; rcases hr with ⟨h, _⟩ | ⟨h, _⟩ <;> [skip; skip] <;> intro h0 <;> subst h0 <;> linarith)))
    · apply ContinuousOn.intervalIntegrable
      exact g_cont.mono (fun r hr => by
        rw [Set.mem_uIcc] at hr; rcases hr with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact lt_of_lt_of_le hz h; linarith])
    · have hr0 : 0 < r := lt_of_lt_of_le hz hr.1
      unfold g
      have : Real.exp (-ε) ≤ Real.exp (-r) := Real.exp_le_exp.2 (by linarith [hr.2])
      exact div_le_div_of_nonneg_right this (by positivity)
  have := J_nonneg ε (lt_trans hz hzε)
  unfold J at *
  linarith


noncomputable def M (z : ℝ) : ℝ := if z ≤ 0 then 1 else z * J z

theorem M_nonneg (z : ℝ) : 0 ≤ M z := by
  unfold M; split_ifs with h
  · norm_num
  · exact mul_nonneg (not_le.1 h).le (J_nonneg z (not_le.1 h))

theorem M_le (z : ℝ) : M z ≤ 1 := by
  unfold M; split_ifs with h
  · exact le_rfl
  · have hz : 0 < z := not_le.1 h
    have := J_le z hz
    calc z * J z ≤ z * (1 / z) := mul_le_mul_of_nonneg_left this hz.le
      _ = 1 := by field_simp

theorem M_low (z a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1) (hz : |z| < (1 - a) / 2 * ((1 - a) / 2)) : a < M z := by
  unfold M; split_ifs with h
  · exact ha
  · have hz0 : 0 < z := not_le.1 h
    set ε := (1 - a) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hzε : z < ε := by
      have : z < ε * ε := lt_of_le_of_lt (le_abs_self z) hz
      have : ε ≤ 1 := by rw [hε]; linarith
      nlinarith
    have h1 := J_low z ε hz0 hzε
    have h2 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have h3 : z * (Real.exp (-ε) * (1 / z - 1 / ε)) ≤ z * J z := mul_le_mul_of_nonneg_left h1 hz0.le
    have h4 : z * (Real.exp (-ε) * (1 / z - 1 / ε)) = Real.exp (-ε) * (1 - z / ε) := by
      field_simp
    have h5 : z / ε < ε := by rw [div_lt_iff₀ hε0]; exact lt_of_le_of_lt (le_abs_self z) hz
    have h6 : 0 < 1 - z / ε := by
      have : z / ε < 1 := by
        have : ε ≤ 1 := by rw [hε]; linarith
        linarith
      linarith
    have h7 : (1 - ε) * (1 - z / ε) ≤ Real.exp (-ε) * (1 - z / ε) := mul_le_mul_of_nonneg_right h2 h6.le
    have h8 : a < (1 - ε) * (1 - z / ε) := by
      have : (1 - ε) * (1 - z / ε) = 1 - ε - z / ε + ε * (z / ε) := by ring
      have h9 : ε * (z / ε) = z := by field_simp
      have h10 : 0 < z := hz0
      have : ε + z / ε < 1 - a := by rw [hε] at h5 ⊢; linarith
      nlinarith
    linarith

theorem M_cont : Continuous M := by
  rw [continuous_iff_continuousAt]
  intro z0
  rcases lt_trichotomy z0 0 with h | h | h
  · have : M =ᶠ[nhds z0] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with z hz
      unfold M; rw [if_pos (le_of_lt hz)]
    exact continuousAt_const.congr this.symm
  · subst h
    have hM0 : M 0 = 1 := by unfold M; simp
    rw [ContinuousAt, hM0]
    rw [tendsto_order]
    constructor
    · intro a ha
      have ha1 := ha
      set a' := max a 0 with ha'
      have ha'1 : a' < 1 := max_lt ha1 one_pos
      have hδ : 0 < (1 - a') / 2 * ((1 - a') / 2) := by
        have : 0 < 1 - a' := by linarith
        positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with z hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      exact lt_of_le_of_lt (le_max_left a 0) (M_low z a' (le_max_right a 0) ha'1 hz)
    · intro b hb
      exact Filter.Eventually.of_forall (fun z => lt_of_le_of_lt (M_le z) hb)
  · have : M =ᶠ[nhds z0] fun z => z * J z := by
      filter_upwards [Ioi_mem_nhds h] with z hz
      unfold M; rw [if_neg (not_le.2 hz)]
    refine ContinuousAt.congr ?_ this.symm
    exact continuousAt_id.mul (J_hasDeriv z0 h).continuousAt


noncomputable def zf (x t : ℝ) : ℝ := 2 * (1 - x) / (x * t)

noncomputable def uu (p : ℝ × ℝ) : ℝ := p.1 + p.1 * p.2 * M (zf p.1 p.2)

noncomputable def ux (p : ℝ × ℝ) : ℝ :=
  1 - 2 * J (zf p.1 p.2) + p.2 * Real.exp (-zf p.1 p.2) / (1 - p.1)

noncomputable def uxx (p : ℝ × ℝ) : ℝ := 2 * Real.exp (-zf p.1 p.2) / (p.1 ^ 2 * (1 - p.1))

noncomputable def ut (p : ℝ × ℝ) : ℝ := p.1 * Real.exp (-zf p.1 p.2)

theorem zf_pos (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) : 0 < zf x t := by
  unfold zf; apply div_pos <;> nlinarith

theorem zf_dx (x t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x => zf x t) (-2 / (x ^ 2 * t)) x := by
  unfold zf
  have h1 : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ => x * t) t x := by simpa using (hasDerivAt_id x).mul_const t
  have := h1.div h2 (mul_ne_zero hx ht)
  refine this.congr_deriv ?_
  field_simp; ring

theorem zf_dt (x t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun t => zf x t) (-(2 * (1 - x)) / (x * t ^ 2)) t := by
  unfold zf
  have h2 : HasDerivAt (fun t : ℝ => x * t) x t := by simpa using (hasDerivAt_id t).const_mul x
  have := (hasDerivAt_const t (2 * (1 - x))).div h2 (mul_ne_zero hx ht)
  refine this.congr_deriv ?_
  field_simp; ring

theorem uu_eq (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    uu (x, t) = x + 2 * (1 - x) * J (zf x t) := by
  have hz := zf_pos x t hx hx1 ht
  unfold uu M
  simp only
  rw [if_neg (not_le.2 hz)]
  have : x * t * (zf x t * J (zf x t)) = 2 * (1 - x) * J (zf x t) := by
    unfold zf; field_simp
  linarith


theorem d_u_x (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun x' => uu (x', t)) (ux (x, t)) x := by
  have hz := zf_pos x t hx hx1 ht
  have heq : (fun x' => uu (x', t)) =ᶠ[nhds x] fun x' => x' + 2 * (1 - x') * J (zf x' t) := by
    filter_upwards [Ioo_mem_nhds hx hx1] with y hy
    exact uu_eq y t hy.1 hy.2 ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hJ := (J_hasDeriv _ hz).comp x (zf_dx x t hx.ne' ht.ne')
  simp only [Function.comp_def] at hJ
  have h2 : HasDerivAt (fun x' : ℝ => 2 * (1 - x')) (-2) x := by
    simpa using ((hasDerivAt_id x).const_sub 1).const_mul 2
  have := (hasDerivAt_id x).add (h2.mul hJ)
  refine this.congr_deriv ?_
  have hz0 : zf x t ≠ 0 := hz.ne'
  have hx1' : 1 - x ≠ 0 := by linarith
  simp only [ux, g, id]
  unfold zf at *
  field_simp
  ring

theorem d_ux_x (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun x' => ux (x', t)) (uxx (x, t)) x := by
  have hz := zf_pos x t hx hx1 ht
  have hz' := zf_dx x t hx.ne' ht.ne'
  have hJ := (J_hasDeriv _ hz).comp x hz'
  simp only [Function.comp_def] at hJ
  have hE : HasDerivAt (fun x' => Real.exp (-zf x' t)) (Real.exp (-zf x t) * (-(-2 / (x ^ 2 * t)))) x :=
    hz'.neg.exp
  have hx1' : 1 - x ≠ 0 := by linarith
  have h3 : HasDerivAt (fun x' : ℝ => 1 - x') (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hq := (hE.const_mul t).div h3 hx1'
  have := ((hasDerivAt_const x (1 : ℝ)).sub (hJ.const_mul 2)).add hq
  refine this.congr_deriv ?_
  have hz0 : zf x t ≠ 0 := hz.ne'
  simp only [uxx, g]
  unfold zf at *
  field_simp
  ring

theorem d_u_t (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) :
    HasDerivAt (fun t' => uu (x, t')) (ut (x, t)) t := by
  have hz := zf_pos x t hx hx1 ht
  have heq : (fun t' => uu (x, t')) =ᶠ[nhds t] fun t' => x + 2 * (1 - x) * J (zf x t') := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact uu_eq x s hx hx1 hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hJ := (J_hasDeriv _ hz).comp t (zf_dt x t hx.ne' ht.ne')
  simp only [Function.comp_def] at hJ
  have := (hasDerivAt_const t x).add (hJ.const_mul (2 * (1 - x)))
  refine this.congr_deriv ?_
  have hz0 : zf x t ≠ 0 := hz.ne'
  have hx1' : 1 - x ≠ 0 := by linarith
  simp only [ut, g]
  unfold zf at *
  field_simp
  ring

theorem pde (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    ut (x, t) = (1 / 2 : ℝ) * x ^ 3 * (1 - x) * uxx (x, t) := by
  have hx1' : 1 - x ≠ 0 := by linarith
  simp only [ut, uxx]
  field_simp


theorem J_pos (z : ℝ) (hz : 0 < z) : 0 < J z := by
  have h := J_low z (z + 1) hz (by linarith)
  have h2 : 0 < 1 / z - 1 / (z + 1) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hz (by linarith)
  have h3 : 0 < Real.exp (-(z + 1)) * (1 / z - 1 / (z + 1)) := mul_pos (Real.exp_pos _) h2
  linarith

theorem uu_cont : Continuous uu := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, t0⟩
  have hid : ContinuousAt (fun p : ℝ × ℝ => p.1) (x0, t0) := continuous_fst.continuousAt
  have hid2 : ContinuousAt (fun p : ℝ × ℝ => p.2) (x0, t0) := continuous_snd.continuousAt
  have hprod : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) (x0, t0) := hid.mul hid2
  unfold uu
  refine hid.add ?_
  by_cases h : x0 * t0 = 0
  · have hz : ∀ p : ℝ × ℝ, p.1 * p.2 * M (zf p.1 p.2) = p.1 * p.2 * M (zf p.1 p.2) := fun _ => rfl
    have h0 : (x0, t0).1 * (x0, t0).2 * M (zf (x0, t0).1 (x0, t0).2) = 0 := by simp [h]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun p => ?_) (a := fun p : ℝ × ℝ => |p.1 * p.2|) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      calc |p.1 * p.2| * |M (zf p.1 p.2)| ≤ |p.1 * p.2| * 1 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_of_nonneg (M_nonneg _)]; exact M_le _
        _ = |p.1 * p.2| := mul_one _
    · have := (continuous_abs.continuousAt.comp hprod)
      have h1 : (abs ∘ fun p : ℝ × ℝ => p.1 * p.2) (x0, t0) = 0 := by simp [h]
      rw [ContinuousAt, h1] at this
      exact this
  · have hx : x0 ≠ 0 := left_ne_zero_of_mul h
    have ht : t0 ≠ 0 := right_ne_zero_of_mul h
    have hzf : ContinuousAt (fun p : ℝ × ℝ => zf p.1 p.2) (x0, t0) := by
      unfold zf
      exact (continuousAt_const.mul (continuousAt_const.sub hid)).div hprod (by simpa using h)
    exact hprod.mul (M_cont.continuousAt.comp hzf)

theorem uu_pos (x t : ℝ) (hx : 0 < x) (hx1 : x < 1) (ht : 0 < t) : x < uu (x, t) := by
  have hz := zf_pos x t hx hx1 ht
  have h1 : 0 < M (zf x t) := by
    unfold M; rw [if_neg (not_le.2 hz)]; exact mul_pos hz (J_pos _ hz)
  unfold uu; simp only
  have := mul_pos (mul_pos hx ht) h1
  linarith

theorem solution_aux :
    let Ω : Set (ℝ × ℝ) := (Set.Ioo 0 1).prod (Set.Ioo 0 1)
    ∃ u ux uxx ut : ℝ × ℝ → ℝ,
      ContinuousOn u ((Set.Icc 0 1).prod (Set.Icc 0 1)) ∧
      ContinuousOn ux Ω ∧ ContinuousOn uxx Ω ∧ ContinuousOn ut Ω ∧
      (∀ p ∈ Ω,
        HasDerivAt (fun x => u (x, p.2)) (ux p) p.1 ∧
        HasDerivAt (fun x => ux (x, p.2)) (uxx p) p.1 ∧
        HasDerivAt (fun t => u (p.1, t)) (ut p) p.2 ∧
        ut p = (1 / 2 : ℝ) * p.1 ^ 3 * (1 - p.1) * uxx p) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, u (x, 0) = x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, u (0, t) = 0) ∧
      ∃ p ∈ Ω, u p ≠ p.1 := by
  intro Ω
  have hmem : ∀ p ∈ Ω, 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
    rintro ⟨x, t⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨h1, h2, h3, h4⟩
  have hzc : ∀ p ∈ Ω, ContinuousAt (fun q : ℝ × ℝ => zf q.1 q.2) p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
    unfold zf
    exact (continuousAt_const.mul (continuousAt_const.sub continuous_fst.continuousAt)).div
      (continuous_fst.continuousAt.mul continuous_snd.continuousAt) (mul_ne_zero h1.ne' h3.ne')
  have hJc : ∀ p ∈ Ω, ContinuousAt (fun q : ℝ × ℝ => J (zf q.1 q.2)) p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
    have hz := zf_pos p.1 p.2 h1 h2 h3
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => zf q.1 q.2) (J_hasDeriv _ hz).continuousAt (hzc p hp)
  have hEc : ∀ p ∈ Ω, ContinuousAt (fun q : ℝ × ℝ => Real.exp (-zf q.1 q.2)) p := fun p hp =>
    ContinuousAt.comp (f := fun q : ℝ × ℝ => -zf q.1 q.2) (Real.continuous_exp.continuousAt) (hzc p hp).neg
  refine ⟨uu, ux, uxx, ut, uu_cont.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
    have hx1 : 1 - p.1 ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold ux
    refine ((continuousAt_const.sub (continuousAt_const.mul (hJc p hp))).add ?_)
    exact ((continuous_snd.continuousAt.mul (hEc p hp)).div
      (continuousAt_const.sub continuous_fst.continuousAt) hx1)
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
    have hx1 : 1 - p.1 ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold uxx
    exact ((continuousAt_const.mul (hEc p hp)).div
      ((continuous_fst.continuousAt.pow 2).mul (continuousAt_const.sub continuous_fst.continuousAt))
      (mul_ne_zero (pow_ne_zero 2 h1.ne') hx1))
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem p hp
    refine ContinuousAt.continuousWithinAt ?_
    unfold ut
    exact continuous_fst.continuousAt.mul (hEc p hp)
  · rintro ⟨x, t⟩ hp
    obtain ⟨h1, h2, h3, h4⟩ := hmem (x, t) hp
    simp only at h1 h2 h3 h4
    exact ⟨d_u_x x t h1 h2 h3, d_ux_x x t h1 h2 h3, d_u_t x t h1 h2 h3, pde x t h1 h2⟩
  · intro x hx
    unfold uu zf; simp [M]
  · intro t ht
    unfold uu zf; simp
  · refine ⟨(1 / 2, 1 / 2), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    have := uu_pos (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact ne_of_gt this



end OMA.G132076

theorem OMA.solution : type_of% @OMA.S_mo_132076.main := OMA.G132076.solution_aux
