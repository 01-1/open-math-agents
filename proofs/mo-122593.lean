import OMAStatements.S_mo_122593

open MeasureTheory Complex OMA.S_mo_122593

namespace OMA.P122593

/-- Mixture of two centered uniform densities on `[-1, 1]` and `[-100, 100]`. -/
noncomputable def gEx (t : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) t +
    (Set.Icc (-100 : ℝ) 100).indicator (fun _ => (1 / 400 : ℝ)) t

lemma gEx_nonneg (t : ℝ) : 0 ≤ gEx t := by
  dsimp only [gEx]
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) t)
    (Set.indicator_nonneg (fun _ _ => by norm_num) t)

lemma gEx_even (t : ℝ) : gEx (-t) = gEx t := by
  dsimp only [gEx]
  have h1 : ∀ a : ℝ, -t ∈ Set.Icc (-a) a ↔ t ∈ Set.Icc (-a) a := fun a => by
    simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [Set.indicator_apply, h1]

lemma gEx_antitoneOn : AntitoneOn gEx (Set.Ici 0) := by
  intro s hs t ht hst
  dsimp only [gEx]
  have hstep : ∀ a c : ℝ, 0 ≤ c →
      (Set.Icc (-a) a).indicator (fun _ => c) t ≤ (Set.Icc (-a) a).indicator (fun _ => c) s := by
    intro a c hc
    by_cases hta : t ∈ Set.Icc (-a) a
    · have hsa : s ∈ Set.Icc (-a) a := by
        simp only [Set.mem_Icc] at hta ⊢
        simp only [Set.mem_Ici] at hs ht
        constructor <;> linarith
      simp [hta, hsa]
    · simp only [Set.indicator_of_notMem hta]
      exact Set.indicator_nonneg (fun _ _ => hc) s
  exact add_le_add (hstep 1 (1 / 4) (by norm_num)) (hstep 100 (1 / 400) (by norm_num))

lemma integrable_ind_Icc (a c : ℝ) :
    Integrable ((Set.Icc (-a) a).indicator (fun _ => c)) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (hs := measure_Icc_lt_top.ne)

lemma gEx_integrable : Integrable gEx :=
  (integrable_ind_Icc 1 (1 / 4)).add (integrable_ind_Icc 100 (1 / 400))

lemma integral_ind_Icc {a c : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, (Set.Icc (-a) a).indicator (fun _ => c) t = (2 * a) * c := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc]
  have h1 : a - -a = 2 * a := by ring
  rw [h1, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

lemma gEx_integral : ∫ t : ℝ, gEx t = 1 := by
  dsimp only [gEx]
  rw [integral_add (integrable_ind_Icc 1 (1 / 4)) (integrable_ind_Icc 100 (1 / 400)),
    integral_ind_Icc (by norm_num), integral_ind_Icc (by norm_num)]
  norm_num

lemma complex_div_re_im (r y t : ℝ) :
    let w : ℂ := (r : ℂ) / ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I)
    w.re = r / (1 + (y - t) ^ 2) ∧ w.im = r * (t - y) / (1 + (y - t) ^ 2) := by
  intro w
  have hd : ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I) = ⟨1, y - t⟩ := by
    apply Complex.ext <;> simp
  have hns : Complex.normSq ⟨1, y - t⟩ = 1 + (y - t) ^ 2 := by
    rw [Complex.normSq_apply]; ring
  dsimp only [w]
  rw [hd, div_eq_mul_inv]
  constructor
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re, hns]
    simp [div_eq_mul_inv]
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.inv_im, hns]
    simp only [neg_div]
    ring

lemma integrable_disp (y : ℝ) :
    Integrable (fun t : ℝ => (gEx t : ℂ) / ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (gEx t : ℂ) / ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I)) volume := by
    have h1 : AEStronglyMeasurable (fun t : ℝ => (gEx t : ℂ)) volume :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable gEx_integrable.aestronglyMeasurable)
    have h2 : Continuous (fun t : ℝ => ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun t => ?_
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    convert h1.mul h2.aestronglyMeasurable using 1
    funext t
    exact div_eq_mul_inv _ _
  refine gEx_integrable.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gEx_nonneg t)]
  have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I‖ := by
    have hre : ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I).re = 1 := by simp
    have habs := Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I - (t : ℂ) * I)
    rw [hre, abs_one] at habs
    exact habs
  exact div_le_self (gEx_nonneg t) hden

lemma dispersion_re_im (y : ℝ) :
    (dispersion gEx (1 + (y : ℂ) * I)).re = ∫ t : ℝ, gEx t / (1 + (y - t) ^ 2) ∧
    (dispersion gEx (1 + (y : ℂ) * I)).im = ∫ t : ℝ, gEx t * (t - y) / (1 + (y - t) ^ 2) := by
  constructor
  · change Complex.reCLM (dispersion gEx (1 + (y : ℂ) * I)) = _
    rw [dispersion, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (integrable_disp y)]
    congr 1; funext t
    exact (complex_div_re_im (gEx t) y t).1
  · change Complex.imCLM (dispersion gEx (1 + (y : ℂ) * I)) = _
    rw [dispersion, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (integrable_disp y)]
    congr 1; funext t
    exact (complex_div_re_im (gEx t) y t).2

lemma integrable_re_part (y : ℝ) : Integrable (fun t : ℝ => gEx t / (1 + (y - t) ^ 2)) := by
  have h := Complex.reCLM.integrable_comp (integrable_disp y)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (complex_div_re_im (gEx t) y t).1

lemma integrable_ind_re (a c y : ℝ) :
    Integrable (fun t : ℝ => (Set.Icc (-a) a).indicator (fun _ => c) t / (1 + (y - t) ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => c / (1 + (y - t) ^ 2)) :=
    continuous_const.div (by fun_prop) fun t => by positivity
  have heq : (fun t : ℝ => (Set.Icc (-a) a).indicator (fun _ => c) t / (1 + (y - t) ^ 2)) =
      (Set.Icc (-a) a).indicator (fun t => c / (1 + (y - t) ^ 2)) := by
    funext t; by_cases h : t ∈ Set.Icc (-a) a <;> simp [h]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

lemma integrable_ind_im (a c y : ℝ) :
    Integrable (fun t : ℝ =>
      (Set.Icc (-a) a).indicator (fun _ => c) t * (t - y) / (1 + (y - t) ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => c * (t - y) / (1 + (y - t) ^ 2)) :=
    (by fun_prop : Continuous (fun t : ℝ => c * (t - y))).div (by fun_prop) fun t => by positivity
  have heq : (fun t : ℝ =>
        (Set.Icc (-a) a).indicator (fun _ => c) t * (t - y) / (1 + (y - t) ^ 2)) =
      (Set.Icc (-a) a).indicator (fun t => c * (t - y) / (1 + (y - t) ^ 2)) := by
    funext t; by_cases h : t ∈ Set.Icc (-a) a <;> simp [h]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

lemma disp_one_re_ge : (1 / 4 : ℝ) ≤ (dispersion gEx 1).re := by
  have h1 : (1 : ℂ) = 1 + ((0 : ℝ) : ℂ) * I := by simp
  rw [h1, (dispersion_re_im 0).1]
  have hlow : ∀ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 8 : ℝ)) t ≤
      gEx t / (1 + (0 - t) ^ 2) := by
    intro t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
      have hg : (1 / 4 : ℝ) ≤ gEx t := by
        dsimp only [gEx]
        rw [Set.indicator_of_mem ht]
        linarith [Set.indicator_nonneg (s := Set.Icc (-100 : ℝ) 100)
          (f := fun _ => (1 / 400 : ℝ)) (fun _ _ => by norm_num) t]
      have ht2 : 1 + (0 - t) ^ 2 ≤ 2 := by
        simp only [Set.mem_Icc] at ht
        nlinarith
      have hpos : 0 < 1 + (0 - t) ^ 2 := by positivity
      rw [le_div_iff₀ hpos]
      linarith
    · simp only [Set.indicator_of_notMem ht]
      exact div_nonneg (gEx_nonneg t) (by positivity)
  have hint := integral_mono (integrable_ind_Icc 1 (1 / 8)) (integrable_re_part 0) hlow
  rw [integral_ind_Icc (by norm_num)] at hint
  linarith

lemma disp_50_re_ge : (1 / 400 : ℝ) ≤ (dispersion gEx (1 + (50 : ℂ) * I)).re := by
  have h50 : (50 : ℂ) = ((50 : ℝ) : ℂ) := by norm_num
  rw [h50, (dispersion_re_im 50).1]
  have hlow : ∀ t : ℝ, (Set.Icc (49 : ℝ) 51).indicator (fun _ => (1 / 800 : ℝ)) t ≤
      gEx t / (1 + (50 - t) ^ 2) := by
    intro t
    by_cases ht : t ∈ Set.Icc (49 : ℝ) 51
    · simp only [Set.indicator_of_mem ht]
      have ht100 : t ∈ Set.Icc (-100 : ℝ) 100 := by
        simp only [Set.mem_Icc] at ht ⊢; constructor <;> linarith
      have hg : (1 / 400 : ℝ) ≤ gEx t := by
        dsimp only [gEx]
        rw [Set.indicator_of_mem ht100]
        linarith [Set.indicator_nonneg (s := Set.Icc (-1 : ℝ) 1)
          (f := fun _ => (1 / 4 : ℝ)) (fun _ _ => by norm_num) t]
      have ht2 : 1 + (50 - t) ^ 2 ≤ 2 := by
        simp only [Set.mem_Icc] at ht; nlinarith
      have hpos : 0 < 1 + (50 - t) ^ 2 := by positivity
      rw [le_div_iff₀ hpos]
      linarith
    · simp only [Set.indicator_of_notMem ht]
      exact div_nonneg (gEx_nonneg t) (by positivity)
  have hint_ind : Integrable ((Set.Icc (49 : ℝ) 51).indicator (fun _ => (1 / 800 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint := integral_mono hint_ind (integrable_re_part 50) hlow
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc] at hint
  have hvol : (51 : ℝ) - 49 = 2 := by norm_num
  rw [hvol, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hint
  linarith

lemma disp_50_re_le : (dispersion gEx (1 + (50 : ℂ) * I)).re ≤ 1 / 4802 + 1 / 100 := by
  have h50 : (50 : ℂ) = ((50 : ℝ) : ℂ) := by norm_num
  rw [h50, (dispersion_re_im 50).1]
  have hsplit : (fun t : ℝ => gEx t / (1 + (50 - t) ^ 2)) =
      (fun t => (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) t / (1 + (50 - t) ^ 2) +
        (Set.Icc (-100 : ℝ) 100).indicator (fun _ => (1 / 400 : ℝ)) t / (1 + (50 - t) ^ 2)) := by
    funext t; dsimp only [gEx]; ring
  rw [hsplit, integral_add (integrable_ind_re 1 (1 / 4) 50) (integrable_ind_re 100 (1 / 400) 50)]
  have hpart1 : ∫ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) t / (1 + (50 - t) ^ 2)
      ≤ 1 / 4802 := by
    have hle : ∀ t : ℝ,
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) t / (1 + (50 - t) ^ 2) ≤
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 9604 : ℝ)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem ht]
        have hd : (2401 : ℝ) ≤ 1 + (50 - t) ^ 2 := by
          simp only [Set.mem_Icc] at ht; nlinarith
        have hpos : 0 < 1 + (50 - t) ^ 2 := by positivity
        rw [div_le_iff₀ hpos]
        linarith
      · simp [Set.indicator_of_notMem ht]
    have hm := integral_mono (integrable_ind_re 1 (1 / 4) 50) (integrable_ind_Icc 1 (1 / 9604)) hle
    rw [integral_ind_Icc (by norm_num)] at hm
    linarith
  have hpart2 : ∫ t : ℝ, (Set.Icc (-100 : ℝ) 100).indicator (fun _ => (1 / 400 : ℝ)) t /
      (1 + (50 - t) ^ 2) ≤ 1 / 100 := by
    have heq : (fun t : ℝ =>
        (Set.Icc (-100 : ℝ) 100).indicator (fun _ => (1 / 400 : ℝ)) t / (1 + (50 - t) ^ 2)) =
        (Set.Icc (-100 : ℝ) 100).indicator (fun t => (1 / 400 : ℝ) * (1 + (50 - t) ^ 2)⁻¹) := by
      funext t; by_cases h : t ∈ Set.Icc (-100 : ℝ) 100 <;> simp [h, div_eq_mul_inv]
    rw [heq, integral_indicator measurableSet_Icc, integral_const_mul]
    have hint_shift : Integrable (fun t : ℝ => (1 + (50 - t) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_sub_left 50
    have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume] (fun t : ℝ => (1 + (50 - t) ^ 2)⁻¹) :=
      Filter.Eventually.of_forall fun t => by positivity
    have hle_univ := setIntegral_le_integral (s := Set.Icc (-100 : ℝ) 100) hint_shift hnonneg
    have heval : ∫ t : ℝ, (1 + (50 - t) ^ 2)⁻¹ = Real.pi := by
      rw [integral_sub_left_eq_self (fun u => (1 + u ^ 2)⁻¹) volume 50, integral_univ_inv_one_add_sq]
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    linarith
  linarith

lemma disp_50_im_abs_le : |(dispersion gEx (1 + (50 : ℂ) * I)).im| ≤ 1 / 98 + 1 / 200 := by
  have h50 : (50 : ℂ) = ((50 : ℝ) : ℂ) := by norm_num
  rw [h50, (dispersion_re_im 50).2]
  have hsplit : (fun t : ℝ => gEx t * (t - 50) / (1 + (50 - t) ^ 2)) =
      (fun t => (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) t * (t - 50) /
          (1 + (50 - t) ^ 2) +
        (Set.Icc (-100 : ℝ) 100).indicator (fun _ => (1 / 400 : ℝ)) t * (t - 50) /
          (1 + (50 - t) ^ 2)) := by
    funext t; dsimp only [gEx]; ring
  rw [hsplit, integral_add (integrable_ind_im 1 (1 / 4) 50) (integrable_ind_im 100 (1 / 400) 50)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_integral_le_integral_abs).trans ?_
    have hle : ∀ t : ℝ,
        |(Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) t * (t - 50) / (1 + (50 - t) ^ 2)| ≤
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 196 : ℝ)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem ht]
        simp only [Set.mem_Icc] at ht
        have hpos : 0 < 1 + (50 - t) ^ 2 := by positivity
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        have habs : |(1 / 4 : ℝ) * (t - 50)| = (1 / 4 : ℝ) * (50 - t) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_neg (by linarith)]
          ring
        rw [habs]
        nlinarith
      · simp [Set.indicator_of_notMem ht]
    have hm := integral_mono (integrable_ind_im 1 (1 / 4) 50).abs (integrable_ind_Icc 1 (1 / 196)) hle
    rw [integral_ind_Icc (by norm_num)] at hm
    linarith
  · have heq : (fun t : ℝ =>
        (Set.Icc (-100 : ℝ) 100).indicator (fun _ => (1 / 400 : ℝ)) t * (t - 50) /
          (1 + (50 - t) ^ 2)) =
        (Set.Icc (-100 : ℝ) 100).indicator
          (fun t => (1 / 400 : ℝ) * ((t - 50) / (1 + (50 - t) ^ 2))) := by
      funext t; by_cases h : t ∈ Set.Icc (-100 : ℝ) 100 <;> simp [h, mul_div_assoc]
    rw [heq, integral_indicator measurableSet_Icc, integral_const_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 400)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcont : Continuous (fun t : ℝ => (t - 50) / (1 + (50 - t) ^ 2)) :=
      (by fun_prop : Continuous (fun t : ℝ => t - 50)).div (by fun_prop) fun t => by positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-100) 0) (hcont.intervalIntegrable 0 100)]
    have hzero : ∫ t in (0 : ℝ)..100, (t - 50) / (1 + (50 - t) ^ 2) = 0 := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (u - 50) / (1 + (50 - u) ^ 2)) (100 : ℝ) (a := (0 : ℝ)) (b := (100 : ℝ))
      have hneg : ∫ t in (0 : ℝ)..100, (100 - t - 50) / (1 + (50 - (100 - t)) ^ 2) =
          -(∫ t in (0 : ℝ)..100, (t - 50) / (1 + (50 - t) ^ 2)) := by
        rw [← intervalIntegral.integral_neg]
        congr 1; funext t; ring
      have hb1 : (100 : ℝ) - 100 = 0 := by norm_num
      have hb2 : (100 : ℝ) - 0 = 100 := by norm_num
      rw [hb1, hb2] at hsub
      linarith
    rw [hzero, add_zero]
    have hbound : |∫ t in (-100 : ℝ)..0, (t - 50) / (1 + (50 - t) ^ 2)| ≤ 2 := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (a := (-100 : ℝ)) (b := 0) (f := fun t => (t - 50) / (1 + (50 - t) ^ 2)) (by norm_num)
      refine habs.trans ?_
      have hmono : ∫ t in (-100 : ℝ)..0, |(t - 50) / (1 + (50 - t) ^ 2)| ≤
          ∫ _ in (-100 : ℝ)..0, (1 / 50 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hcont.abs.intervalIntegrable (-100) 0) intervalIntegrable_const fun t ht => ?_
        have hpos : 0 < 1 + (50 - t) ^ 2 := by positivity
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_of_neg (by linarith [ht.2])]
        nlinarith [ht.2]
      refine hmono.trans ?_
      rw [intervalIntegral.integral_const]
      norm_num
    linarith

end OMA.P122593

open OMA.P122593 in
theorem OMA.solution : type_of% @OMA.S_mo_122593.main := by
  intro hall
  have hineq := hall gEx gEx_nonneg gEx_integrable gEx_integral gEx_even gEx_antitoneOn 50
  have h1_re : (1 / 4 : ℝ) ≤ (dispersion gEx 1).re := disp_one_re_ge
  have h1_inv : ((dispersion gEx 1)⁻¹).re ≤ 4 := by
    rw [Complex.inv_re, Complex.normSq_apply]
    have hpos_re : 0 < (dispersion gEx 1).re := by linarith
    have hsq : (dispersion gEx 1).re * (dispersion gEx 1).re ≤
        (dispersion gEx 1).re * (dispersion gEx 1).re +
          (dispersion gEx 1).im * (dispersion gEx 1).im := by nlinarith
    have hden_pos : 0 < (dispersion gEx 1).re * (dispersion gEx 1).re +
        (dispersion gEx 1).im * (dispersion gEx 1).im := by nlinarith
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have h50_ge : (1 / 400 : ℝ) ≤ (dispersion gEx (1 + (50 : ℂ) * I)).re := disp_50_re_ge
  have h50_le : (dispersion gEx (1 + (50 : ℂ) * I)).re ≤ 1 / 4802 + 1 / 100 := disp_50_re_le
  have h50_im : |(dispersion gEx (1 + (50 : ℂ) * I)).im| ≤ 1 / 98 + 1 / 200 := disp_50_im_abs_le
  have h50_inv : 4 < ((dispersion gEx (1 + (50 : ℂ) * I))⁻¹).re := by
    rw [Complex.inv_re, Complex.normSq_apply]
    set a := (dispersion gEx (1 + (50 : ℂ) * I)).re
    set b := (dispersion gEx (1 + (50 : ℂ) * I)).im
    have hden_pos : 0 < a * a + b * b := by nlinarith
    rw [lt_div_iff₀ hden_pos]
    have hb_sq : b * b ≤ (1 / 98 + 1 / 200 : ℝ) ^ 2 := by
      nlinarith [abs_le.mp h50_im]
    have ha_sq : a * a ≤ (1 / 4802 + 1 / 100 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hcast : ((50 : ℝ) : ℂ) = (50 : ℂ) := by norm_num
  rw [hcast] at hineq
  linarith
