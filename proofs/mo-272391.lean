import OMAStatements.S_mo_272391
import Mathlib

namespace OMA.P_mo_272391

open Set OMA.S_mo_272391

private noncomputable def g0 (t : ℝ) : ℝ :=
  t ^ 3 * Real.sin (Real.pi / t)

private noncomputable def g (t : ℝ) : ℝ :=
  if t = 0 then 0 else g0 t

private lemma g_zero : g 0 = 0 := by
  simp [g]

private lemma g_one : g 1 = 0 := by
  simp [g, g0, Real.sin_pi]

private lemma abs_g_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |g t| ≤ 1 := by
  by_cases h0 : t = 0
  · simp [g, h0]
  · simp only [g, g0, h0, ↓reduceIte, abs_mul, abs_pow]
    have h1 : |t| ^ 3 ≤ 1 := by
      rw [abs_of_nonneg ht0]
      exact pow_le_one₀ ht0 ht1
    have h2 : |Real.sin (Real.pi / t)| ≤ 1 := Real.abs_sin_le_one _
    nlinarith [abs_nonneg (Real.sin (Real.pi / t)), pow_nonneg (abs_nonneg t) 3]

private lemma hasDerivAt_g0 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt g0
      (3 * t ^ 2 * Real.sin (Real.pi / t) - Real.pi * t * Real.cos (Real.pi / t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have h2 : HasDerivAt (fun x : ℝ => Real.pi / x) (-Real.pi / t ^ 2) t := by
    have hinv := hasDerivAt_inv ht
    have hmul := hinv.const_mul Real.pi
    have hfn : (fun y : ℝ => Real.pi * y⁻¹) = fun x : ℝ => Real.pi / x := by
      ext x; rw [div_eq_mul_inv]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have h3 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi / x))
      (Real.cos (Real.pi / t) * (-Real.pi / t ^ 2)) t :=
    (Real.hasDerivAt_sin (Real.pi / t)).comp t h2
  have hprod := h1.mul h3
  refine hprod.congr_deriv ?_
  field_simp [ht]
  ring

private lemma g_lipschitz_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    |g y - g x| ≤ 7 * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  by_cases hx : x = 0
  · subst hx
    have hy0 : y ≠ 0 := ne_of_gt hlt
    simp only [g, g0, ↓reduceIte, hy0, sub_zero, abs_mul, abs_pow]
    rw [abs_of_pos hlt]
    have hsin : |Real.sin (Real.pi / y)| ≤ 1 := Real.abs_sin_le_one _
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have hpow : y ^ 3 ≤ y := by nlinarith
    nlinarith [abs_nonneg (Real.sin (Real.pi / y))]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hcont : ContinuousOn g0 (Icc x y) := by
      intro t ht
      exact (hasDerivAt_g0 (ne_of_gt (lt_of_lt_of_le hxpos ht.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo x y, HasDerivAt g0
        (3 * t ^ 2 * Real.sin (Real.pi / t) - Real.pi * t * Real.cos (Real.pi / t)) t := by
      intro t ht
      exact hasDerivAt_g0 (ne_of_gt (hxpos.trans ht.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g0 _ hlt hcont hderiv
    have hc0 : 0 < c := hxpos.trans hc.1
    have hc1 : c ≤ 1 := hc.2.le.trans hy1
    have hbound : |3 * c ^ 2 * Real.sin (Real.pi / c) -
        Real.pi * c * Real.cos (Real.pi / c)| ≤ 7 := by
      have htri := abs_sub (3 * c ^ 2 * Real.sin (Real.pi / c))
        (Real.pi * c * Real.cos (Real.pi / c))
      have hsin : |Real.sin (Real.pi / c)| ≤ 1 := Real.abs_sin_le_one _
      have hcos : |Real.cos (Real.pi / c)| ≤ 1 := Real.abs_cos_le_one _
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have ht1 : |3 * c ^ 2 * Real.sin (Real.pi / c)| ≤ 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [abs_nonneg (Real.sin (Real.pi / c))]
      have ht2 : |Real.pi * c * Real.cos (Real.pi / c)| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hpc : Real.pi * c ≤ 4 := by nlinarith
        nlinarith [abs_nonneg (Real.cos (Real.pi / c))]
      linarith
    have hy0 : y ≠ 0 := ne_of_gt (hxpos.trans hlt)
    simp only [g, hx, hy0, ↓reduceIte]
    have hdiff : g0 y - g0 x =
        (3 * c ^ 2 * Real.sin (Real.pi / c) - Real.pi * c * Real.cos (Real.pi / c)) * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      rw [hslope]
      field_simp [hne]
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    nlinarith

private noncomputable def curve (t : ℝ) : ℂ :=
  if t ≤ 1 then ⟨t, g t⟩
  else if t ≤ 2 then ⟨1, -2 * (t - 1)⟩
  else if t ≤ 3 then ⟨3 - t, -2⟩
  else ⟨0, -2 + 2 * (t - 3)⟩

private lemma curve_zero : curve 0 = 0 := by
  simp [curve, g_zero, Complex.ext_iff]

private lemma curve_one : curve 1 = ⟨1, 0⟩ := by
  simp [curve, g_one]

private lemma curve_two : curve 2 = ⟨1, -2⟩ := by
  have h1 : ¬ (2 : ℝ) ≤ 1 := by norm_num
  simp [curve, h1]
  norm_num

private lemma curve_three : curve 3 = ⟨0, -2⟩ := by
  have h1 : ¬ (3 : ℝ) ≤ 1 := by norm_num
  have h2 : ¬ (3 : ℝ) ≤ 2 := by norm_num
  simp [curve, h1, h2]

private lemma curve_four : curve 4 = 0 := by
  have h1 : ¬ (4 : ℝ) ≤ 1 := by norm_num
  have h2 : ¬ (4 : ℝ) ≤ 2 := by norm_num
  have h3 : ¬ (4 : ℝ) ≤ 3 := by norm_num
  simp [curve, h1, h2, h3, Complex.ext_iff]
  norm_num

private lemma complex_dist_le_re_add_im (z w : ℂ) :
    dist z w ≤ |z.re - w.re| + |z.im - w.im| := by
  rw [Complex.dist_eq]
  have h : z - w = ((z.re - w.re : ℝ) : ℂ) + ((z.im - w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h]
  calc
    ‖((z.re - w.re : ℝ) : ℂ) + ((z.im - w.im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((z.re - w.re : ℝ) : ℂ)‖ + ‖((z.im - w.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re - w.re| + |z.im - w.im| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]

private lemma glue_lip {f : ℝ → ℂ} {a b c K : ℝ}
    (h1 : ∀ x y, a ≤ x → x ≤ y → y ≤ b → dist (f x) (f y) ≤ K * (y - x))
    (h2 : ∀ x y, b ≤ x → x ≤ y → y ≤ c → dist (f x) (f y) ≤ K * (y - x)) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ c → dist (f x) (f y) ≤ K * (y - x) := by
  intro x y hax hxy hyc
  by_cases hyb : y ≤ b
  · exact h1 x y hax hxy hyb
  · by_cases hbx : b ≤ x
    · exact h2 x y hbx hxy hyc
    · have hxb : x ≤ b := le_of_not_ge hbx
      have hby : b ≤ y := le_of_not_ge hyb
      calc
        dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
        _ ≤ K * (b - x) + K * (y - b) := add_le_add (h1 x b hax hxb le_rfl) (h2 b y le_rfl hby hyc)
        _ = K * (y - x) := by ring

private lemma curve_piece1 {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    dist (curve x) (curve y) ≤ 8 * (y - x) := by
  have hx1 : x ≤ 1 := hxy.trans hy1
  simp only [curve, hx1, hy1, ↓reduceIte]
  have h := complex_dist_le_re_add_im ⟨x, g x⟩ ⟨y, g y⟩
  simp only at h
  have h1 : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have h2 : |g x - g y| ≤ 7 * (y - x) := by
    rw [abs_sub_comm]
    exact g_lipschitz_le hx0 hxy hy1
  linarith

private lemma curve_piece2 {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) (hy2 : y ≤ 2) :
    dist (curve x) (curve y) ≤ 8 * (y - x) := by
  have hval : ∀ t, 1 ≤ t → t ≤ 2 → curve t = ⟨1, -2 * (t - 1)⟩ := by
    intro t ht1 ht2
    rcases ht1.eq_or_lt with rfl | hlt
    · rw [curve_one]; apply Complex.ext <;> norm_num
    · have hnot : ¬ t ≤ 1 := not_le.mpr hlt
      simp [curve, hnot, ht2]
  rw [hval x hx1 (hxy.trans hy2), hval y (hx1.trans hxy) hy2]
  have h := complex_dist_le_re_add_im ⟨1, -2 * (x - 1)⟩ ⟨1, -2 * (y - 1)⟩
  simp only at h
  have h1 : |(1 : ℝ) - 1| = 0 := by norm_num
  have h2 : |-2 * (x - 1) - -2 * (y - 1)| = 2 * (y - x) := by
    have : -2 * (x - 1) - -2 * (y - 1) = 2 * (y - x) := by ring
    rw [this, abs_of_nonneg (by linarith)]
  linarith

private lemma curve_piece3 {x y : ℝ} (hx2 : 2 ≤ x) (hxy : x ≤ y) (hy3 : y ≤ 3) :
    dist (curve x) (curve y) ≤ 8 * (y - x) := by
  have hval : ∀ t, 2 ≤ t → t ≤ 3 → curve t = ⟨3 - t, -2⟩ := by
    intro t ht2 ht3
    rcases ht2.eq_or_lt with rfl | hlt
    · rw [curve_two]; apply Complex.ext <;> norm_num
    · have hnot1 : ¬ t ≤ 1 := by linarith
      have hnot2 : ¬ t ≤ 2 := not_le.mpr hlt
      simp [curve, hnot1, hnot2, ht3]
  rw [hval x hx2 (hxy.trans hy3), hval y (hx2.trans hxy) hy3]
  have h := complex_dist_le_re_add_im ⟨3 - x, -2⟩ ⟨3 - y, -2⟩
  simp only at h
  have h1 : |3 - x - (3 - y)| = y - x := by
    have : 3 - x - (3 - y) = y - x := by ring
    rw [this, abs_of_nonneg (by linarith)]
  have h2 : |(-2 : ℝ) - -2| = 0 := by norm_num
  linarith

private lemma curve_piece4 {x y : ℝ} (hx3 : 3 ≤ x) (hxy : x ≤ y) (hy4 : y ≤ 4) :
    dist (curve x) (curve y) ≤ 8 * (y - x) := by
  have hval : ∀ t, 3 ≤ t → t ≤ 4 → curve t = ⟨0, -2 + 2 * (t - 3)⟩ := by
    intro t ht3 _
    rcases ht3.eq_or_lt with rfl | hlt
    · rw [curve_three]; apply Complex.ext <;> norm_num
    · have hnot1 : ¬ t ≤ 1 := by linarith
      have hnot2 : ¬ t ≤ 2 := by linarith
      have hnot3 : ¬ t ≤ 3 := not_le.mpr hlt
      simp [curve, hnot1, hnot2, hnot3]
  rw [hval x hx3 (hxy.trans hy4), hval y (hx3.trans hxy) hy4]
  have h := complex_dist_le_re_add_im ⟨0, -2 + 2 * (x - 3)⟩ ⟨0, -2 + 2 * (y - 3)⟩
  simp only at h
  have h1 : |(0 : ℝ) - 0| = 0 := by norm_num
  have h2 : |-2 + 2 * (x - 3) - (-2 + 2 * (y - 3))| = 2 * (y - x) := by
    have : -2 + 2 * (x - 3) - (-2 + 2 * (y - 3)) = -(2 * (y - x)) := by ring
    rw [this, abs_neg, abs_of_nonneg (by linarith)]
  linarith

private lemma curve_lipschitzOnWith : LipschitzOnWith 8 curve (Icc 0 4) := by
  have h02 := glue_lip (fun _ _ => curve_piece1) (fun _ _ => curve_piece2)
  have h03 := glue_lip h02 (fun _ _ => curve_piece3)
  have h04 := glue_lip h03 (fun _ _ => curve_piece4)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_ofNat]
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h04 x y hx.1 hxy hy.2
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h04 y x hy.1 hyx hx.2

private lemma curve_injOn : Set.InjOn curve (Ico 0 4) := by
  intro x hx y hy heq
  have hre : (curve x).re = (curve y).re := congrArg Complex.re heq
  have him : (curve x).im = (curve y).im := congrArg Complex.im heq
  by_cases hx1 : x ≤ 1
  · have hgx : |g x| ≤ 1 := abs_g_le_one hx.1 hx1
    have hgx_ge : -1 ≤ g x := (abs_le.mp hgx).1
    by_cases hy1 : y ≤ 1
    · simp only [curve, hx1, hy1, ↓reduceIte] at hre
      exact hre
    · by_cases hy2 : y ≤ 2
      · simp only [curve, hx1, hy1, hy2, ↓reduceIte] at hre him
        have : x = 1 := hre
        subst this
        rw [g_one] at him
        linarith
      · by_cases hy3 : y ≤ 3
        · simp only [curve, hx1, hy1, hy2, hy3, ↓reduceIte] at him
          linarith
        · simp only [curve, hx1, hy1, hy2, hy3, ↓reduceIte] at hre him
          have : x = 0 := hre
          subst this
          rw [g_zero] at him
          have : y < 4 := hy.2
          linarith
  · by_cases hx2 : x ≤ 2
    · by_cases hy1 : y ≤ 1
      · simp only [curve, hx1, hx2, hy1, ↓reduceIte] at hre him
        have : y = 1 := hre.symm
        subst this
        rw [g_one] at him
        linarith
      · by_cases hy2 : y ≤ 2
        · simp only [curve, hx1, hx2, hy1, hy2, ↓reduceIte] at him
          linarith
        · by_cases hy3 : y ≤ 3
          · simp only [curve, hx1, hx2, hy1, hy2, hy3, ↓reduceIte] at hre
            linarith
          · simp only [curve, hx1, hx2, hy1, hy2, hy3, ↓reduceIte] at hre
            linarith
    · by_cases hx3 : x ≤ 3
      · by_cases hy1 : y ≤ 1
        · have hgy : |g y| ≤ 1 := abs_g_le_one hy.1 hy1
          have hgy_ge : -1 ≤ g y := (abs_le.mp hgy).1
          simp only [curve, hx1, hx2, hx3, hy1, ↓reduceIte] at him
          linarith
        · by_cases hy2 : y ≤ 2
          · simp only [curve, hx1, hx2, hx3, hy1, hy2, ↓reduceIte] at hre
            linarith
          · by_cases hy3 : y ≤ 3
            · simp only [curve, hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte] at hre
              linarith
            · simp only [curve, hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte] at him
              linarith
      · by_cases hy1 : y ≤ 1
        · simp only [curve, hx1, hx2, hx3, hy1, ↓reduceIte] at hre him
          have : y = 0 := hre.symm
          subst this
          rw [g_zero] at him
          have : x < 4 := hx.2
          linarith
        · by_cases hy2 : y ≤ 2
          · simp only [curve, hx1, hx2, hx3, hy1, hy2, ↓reduceIte] at hre
            linarith
          · by_cases hy3 : y ≤ 3
            · simp only [curve, hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte] at him
              linarith
            · simp only [curve, hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte] at him
              linarith

private lemma curve_re_nonneg {t : ℝ} (ht : t ∈ Icc 0 4) : 0 ≤ (curve t).re := by
  by_cases h1 : t ≤ 1
  · simp [curve, h1, ht.1]
  · by_cases h2 : t ≤ 2
    · simp [curve, h1, h2]
    · by_cases h3 : t ≤ 3
      · simp only [curve, h1, h2, h3, ↓reduceIte]; linarith
      · simp [curve, h1, h2, h3]

private lemma mem_inter_props {z : ℂ}
    (hz : z ∈ (curve '' Icc 0 4) ∩ ray (-1) 1) :
    z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 ∧ (0 < z.re → Real.sin (Real.pi / z.re) = 0) := by
  rcases hz with ⟨⟨t, ht, rfl⟩, ⟨s, _, hs⟩⟩
  have him : (curve t).im = 0 := by
    have := congrArg Complex.im hs
    simpa using this
  refine ⟨him, ?_, ?_, ?_⟩
  · exact curve_re_nonneg ht
  · by_cases h1 : t ≤ 1
    · simp [curve, h1]
    · by_cases h2 : t ≤ 2
      · simp [curve, h1, h2] at him
        linarith
      · by_cases h3 : t ≤ 3
        · simp [curve, h1, h2, h3] at him
        · simp [curve, h1, h2, h3]
  · intro hpos
    by_cases h1 : t ≤ 1
    · simp only [curve, h1, ↓reduceIte] at him hpos ⊢
      have ht0 : t ≠ 0 := ne_of_gt hpos
      simp only [g, g0, ht0, ↓reduceIte] at him
      rcases mul_eq_zero.mp him with hpow | hsin
      · exact absurd hpow (pow_ne_zero 3 ht0)
      · exact hsin
    · by_cases h2 : t ≤ 2
      · simp [curve, h1, h2] at him; linarith
      · by_cases h3 : t ≤ 3
        · simp [curve, h1, h2, h3] at him
        · simp [curve, h1, h2, h3] at hpos

private lemma no_nondeg_segment {x y : ℂ} (hxy : x ≠ y)
    (hseg : segment ℝ x y ⊆ (curve '' Icc 0 4) ∩ ray (-1) 1) : False := by
  have hx := mem_inter_props (hseg (left_mem_segment ℝ x y))
  have hy := mem_inter_props (hseg (right_mem_segment ℝ x y))
  have hne_re : x.re ≠ y.re := by
    intro h
    exact hxy (Complex.ext h (hx.1.trans hy.1.symm))
  wlog hlt : x.re < y.re generalizing x y
  · exact this hxy.symm (by rwa [segment_symm]) hy hx hne_re.symm
      (lt_of_le_of_ne (le_of_not_gt hlt) hne_re.symm)
  have hypos : 0 < y.re := lt_of_le_of_lt hx.2.1 hlt
  set a' : ℝ := max x.re (y.re / 2)
  have ha'_pos : 0 < a' := lt_of_lt_of_le (half_pos hypos) (le_max_right _ _)
  have ha'_lt : a' < y.re := max_lt hlt (half_lt_self hypos)
  have hx_le_a' : x.re ≤ a' := le_max_left _ _
  have hinv_lt : 1 / y.re < 1 / a' := one_div_lt_one_div_of_lt ha'_pos ha'_lt
  set m : ℤ := ⌊1 / y.re⌋ + 1
  have hm_sub : ((m - 1 : ℤ) : ℝ) ≤ 1 / y.re := by
    have : (m - 1 : ℤ) = ⌊1 / y.re⌋ := by omega
    rw [this]
    exact Int.floor_le _
  have hlt_m : 1 / y.re < (m : ℝ) := by
    push_cast [m]
    exact Int.lt_floor_add_one _
  have hlt_min : 1 / y.re < min (1 / a') (m : ℝ) := lt_min hinv_lt hlt_m
  let q : ℝ := (1 / y.re + min (1 / a') (m : ℝ)) / 2
  have hq_gt : 1 / y.re < q := by dsimp only [q]; linarith
  have hq_lt_min : q < min (1 / a') (m : ℝ) := by dsimp only [q]; linarith
  have hq_lt_inv : q < 1 / a' := lt_of_lt_of_le hq_lt_min (min_le_left _ _)
  have hq_lt_m : q < (m : ℝ) := lt_of_lt_of_le hq_lt_min (min_le_right _ _)
  have hq_pos : 0 < q := lt_trans (one_div_pos.mpr hypos) hq_gt
  set r : ℝ := 1 / q
  have hr_pos : 0 < r := one_div_pos.mpr hq_pos
  have hr_gt_a' : a' < r := by
    have h1 : 1 / (1 / a') < 1 / q := one_div_lt_one_div_of_lt hq_pos hq_lt_inv
    simpa [r] using h1
  have hr_lt_y : r < y.re := by
    have h1 : 1 / q < 1 / (1 / y.re) := one_div_lt_one_div_of_lt (one_div_pos.mpr hypos) hq_gt
    simpa [r] using h1
  have hr_gt_x : x.re < r := lt_of_le_of_lt hx_le_a' hr_gt_a'
  have hr_mem_seg : (r : ℂ) ∈ segment ℝ x y := by
    refine ⟨(y.re - r) / (y.re - x.re), (r - x.re) / (y.re - x.re), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
    · have hne : y.re - x.re ≠ 0 := by linarith
      field_simp [hne]
      ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, hx.1, hy.1, mul_zero, sub_zero]
        have hne : y.re - x.re ≠ 0 := by linarith
        field_simp [hne]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hx.1, hy.1, mul_zero]
        ring
  have hr_props := mem_inter_props (hseg hr_mem_seg)
  have hsin : Real.sin (Real.pi / r) = 0 := by
    simpa using hr_props.2.2.2 (by simpa using hr_pos)
  have hpi_div : Real.pi / r = q * Real.pi := by
    simp only [r]
    field_simp [ne_of_gt hq_pos]
  rw [hpi_div, Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hkq : (k : ℝ) = q := mul_right_cancel₀ Real.pi_ne_zero hk
  have h1 : ((m - 1 : ℤ) : ℝ) < (k : ℝ) := by linarith
  have h2 : (k : ℝ) < (m : ℝ) := by linarith
  have h1' : m - 1 < k := Int.cast_lt.mp h1
  have h2' : k < m := Int.cast_lt.mp h2
  omega

private lemma hits_infinite :
    (isolatedHits (curve '' Icc 0 4) (ray (-1) 1)).Infinite := by
  let f : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hinj : Function.Injective f := by
    intro a b hab
    have hre : (1 : ℝ) / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) := Complex.ofReal_injective hab
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (a : ℝ) + 1 = (b : ℝ) + 1 := by
      field_simp [ha, hb] at hre
      linarith
    have hcast : (a : ℝ) = (b : ℝ) := by linarith
    exact Nat.cast_injective hcast
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  set t : ℝ := 1 / ((n : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_one_of_le₀ h1 (by positivity)
  have hgt : g t = 0 := by
    have ht0 : t ≠ 0 := ne_of_gt ht_pos
    simp only [g, g0, ht0, ↓reduceIte]
    have hdiv : Real.pi / t = ((n + 1 : ℕ) : ℝ) * Real.pi := by
      simp only [t]
      push_cast
      field_simp
    rw [hdiv, Real.sin_nat_mul_pi, mul_zero]
  have hmemC : f n ∈ curve '' Icc 0 4 := by
    refine ⟨t, ⟨ht_pos.le, by linarith⟩, ?_⟩
    simp only [curve, ht_le1, ↓reduceIte, hgt, f]
    change (⟨t, 0⟩ : ℂ) = (t : ℂ)
    apply Complex.ext <;> simp
  have hmemR : f n ∈ ray (-1) 1 := by
    refine ⟨1 + t, by linarith, ?_⟩
    change (t : ℂ) = (-1 : ℂ) + ((1 + t : ℝ) : ℂ) * 1
    apply Complex.ext <;> simp
  refine ⟨⟨hmemC, hmemR⟩, ?_⟩
  rintro ⟨x, y, hxy, _, hseg⟩
  exact no_nondeg_segment hxy hseg

end OMA.P_mo_272391

open Set OMA.S_mo_272391 OMA.P_mo_272391 in
theorem OMA.solution : type_of% @OMA.S_mo_272391.main := by
  refine ⟨curve, 0, 4, by norm_num, curve_lipschitzOnWith.continuousOn, ?_, curve_injOn, ?_,
    -1, ?_, 1, one_ne_zero, hits_infinite⟩
  · rw [curve_zero, curve_four]
  · exact curve_lipschitzOnWith.comp_boundedVariationOn (mapsTo_id (Icc 0 4))
      (BoundedVariationOn.id_Icc 0 4)
  · rintro ⟨t, ht, heq⟩
    have hre := congrArg Complex.re heq
    have hge := curve_re_nonneg ht
    simp at hre
    linarith
