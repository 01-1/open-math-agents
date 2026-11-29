import OMAStatements.S_oeis_a003881

namespace OMA.S_oeis_a003881

open PowerSeries Filter Topology Metric Complex
open scoped NNReal

private noncomputable def f (z : ℂ) : ℂ := Complex.cos z - Complex.sin z

private noncomputable def p0 : ℂ := (Real.pi : ℂ) / 4

private lemma p0_eq_ofReal : p0 = ((Real.pi / 4 : ℝ) : ℂ) := by
  unfold p0; push_cast; rfl

private lemma norm_p0 : ‖p0‖ = Real.pi / 4 := by
  rw [p0_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma cos_p0 : Complex.cos p0 = Real.sqrt 2 / 2 := by
  rw [p0_eq_ofReal, ← Complex.ofReal_cos, Real.cos_pi_div_four]
  push_cast; rfl

private lemma sin_p0 : Complex.sin p0 = Real.sqrt 2 / 2 := by
  rw [p0_eq_ofReal, ← Complex.ofReal_sin, Real.sin_pi_div_four]
  push_cast; rfl

private lemma f_eq_sqrt_two_mul_cos (z : ℂ) :
    f z = Real.sqrt 2 * Complex.cos (z + p0) := by
  unfold f
  rw [Complex.cos_add, cos_p0, sin_p0]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination (Complex.cos z - Complex.sin z) / 2 * hsq.symm

private lemma f_p0 : f p0 = 0 := by
  rw [f_eq_sqrt_two_mul_cos]
  have : p0 + p0 = (Real.pi : ℂ) / 2 := by unfold p0; ring
  rw [this, Complex.cos_pi_div_two, mul_zero]

private lemma deriv_f_p0 : deriv f p0 = -(Real.sqrt 2 : ℂ) := by
  have hd : HasDerivAt f (-Complex.sin p0 - Complex.cos p0) p0 :=
    (Complex.hasDerivAt_cos p0).sub (Complex.hasDerivAt_sin p0)
  rw [hd.deriv, cos_p0, sin_p0]
  ring

private lemma f_ne_zero_on_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 2) (hne : z ≠ p0) : f z ≠ 0 := by
  rw [f_eq_sqrt_two_mul_cos]
  intro h0
  have hrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hcos0 : Complex.cos (z + p0) = 0 := (mul_eq_zero.mp h0).resolve_left hrt
  rw [Complex.cos_eq_zero_iff] at hcos0
  rcases hcos0 with ⟨k, hk⟩
  have hzk : z = ((4 * (k : ℝ) + 1) * (Real.pi / 4) : ℝ) := by
    have : z = (2 * (k : ℂ) + 1) * Real.pi / 2 - p0 := eq_sub_of_add_eq hk
    rw [this]
    unfold p0
    push_cast
    ring
  rw [mem_ball_zero_iff, hzk, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)] at hz
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk0 : k = 0 := by
    by_contra hk_ne
    have habs : (3 : ℝ) ≤ |4 * (k : ℝ) + 1| := by
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith
  subst hk0
  apply hne
  rw [hzk]
  unfold p0
  push_cast
  ring

private lemma hasSum_f (z : ℂ) :
    HasSum (fun n : ℕ => ((coeff n (cos ℚ - sin ℚ) : ℚ) : ℂ) * z ^ n) (f z) := by
  have h1 : HasSum (fun n : ℕ => (I * z) ^ n / (n.factorial : ℂ)) (Complex.exp (I * z)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (I * z)
    simpa [smul_eq_mul, div_eq_inv_mul, Complex.exp_eq_exp_ℂ] using this
  have h2 : HasSum (fun n : ℕ => (-(I * z)) ^ n / (n.factorial : ℂ)) (Complex.exp (-(I * z))) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-(I * z))
    simpa [smul_eq_mul, div_eq_inv_mul, Complex.exp_eq_exp_ℂ] using this
  have hcos : HasSum (fun n : ℕ => ((I * z) ^ n + (-(I * z)) ^ n) / (2 * (n.factorial : ℂ)))
      (Complex.cos z) := by
    rw [Complex.cos]
    have hsum := (h1.add h2).div_const 2
    have hval : (Complex.exp (I * z) + Complex.exp (-(I * z))) / 2 =
        (Complex.exp (z * I) + Complex.exp (-z * I)) / 2 := by
      rw [show I * z = z * I by ring, show -(z * I) = -z * I by ring]
    rw [hval] at hsum
    refine hsum.congr_fun fun n => ?_
    ring
  have hsin : HasSum (fun n : ℕ => ((I * z) ^ n - (-(I * z)) ^ n) / (2 * I * (n.factorial : ℂ)))
      (Complex.sin z) := by
    rw [Complex.sin]
    have hsum := (h2.sub h1).mul_right (I / 2)
    have hval : (Complex.exp (-(I * z)) - Complex.exp (I * z)) * (I / 2) =
        (Complex.exp (-z * I) - Complex.exp (z * I)) * I / 2 := by
      rw [show I * z = z * I by ring, show -(z * I) = -z * I by ring]
      ring
    rw [hval] at hsum
    refine hsum.congr_fun fun n => ?_
    have hI2 : I * I = -1 := Complex.I_mul_I
    field_simp [Complex.I_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    linear_combination ((I * z) ^ n - (-(I * z)) ^ n) * hI2
  have hdiff := hcos.sub hsin
  refine hdiff.congr_fun fun n => ?_
  simp only [map_sub, PowerSeries.cos, PowerSeries.sin, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hdiv : (k + k) / 2 = k := by omega
    simp only [hev, ↓reduceIte, sub_zero, hdiv, Rat.cast_div, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast]
    have hneg : (-(I * z)) ^ (k + k) = (I * z) ^ (k + k) := by
      rw [neg_pow, show (-1 : ℂ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul]
    rw [hneg, sub_self, zero_div, sub_zero]
    have hIk : I ^ (k + k) = (-1 : ℂ) ^ k := by
      rw [← two_mul, pow_mul, Complex.I_sq]
    rw [mul_pow, hIk]
    field_simp [hfact]
    ring
  · have hnev : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [hnev, ↓reduceIte, zero_sub, hdiv, Rat.cast_neg, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_natCast]
    have hneg : (-(I * z)) ^ (2 * k + 1) = -((I * z) ^ (2 * k + 1)) := by
      rw [neg_pow, pow_succ, pow_mul]
      norm_num
    rw [hneg, add_neg_cancel, zero_div, zero_sub, sub_neg_eq_add]
    have hIk : I ^ (2 * k + 1) = (-1 : ℂ) ^ k * I := by
      rw [pow_succ, pow_mul, Complex.I_sq]
    rw [mul_pow, hIk]
    field_simp [hfact, Complex.I_ne_zero]
    ring

private lemma hasFPowerSeriesOnBall_g :
    ∃ b : ℕ → ℂ, Tendsto b atTop (𝓝 0) ∧
      ∀ z ∈ ball (0 : ℂ) (Real.pi / 4),
        HasSum (fun n : ℕ => b n * z ^ n)
          ((f z)⁻¹ - ((1 / Real.sqrt 2 : ℝ) : ℂ) / (p0 - z)) := by
  let q : ℂ → ℂ := dslope f p0
  have hf_diff : Differentiable ℂ f := Complex.differentiable_cos.sub Complex.differentiable_sin
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 2) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, norm_p0]; linarith [Real.pi_lt_four]))).mpr hf_diff.differentiableOn
  have hq_ne : ∀ z ∈ ball (0 : ℂ) 2, q z ≠ 0 := by
    intro z hz
    by_cases hzp : z = p0
    · subst hzp
      simp only [q, dslope_same, deriv_f_p0]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
    · simp only [q, dslope_of_ne _ hzp, slope_def_field, f_p0, sub_zero]
      exact div_ne_zero (f_ne_zero_on_ball hz hzp) (sub_ne_zero.mpr hzp)
  let r : ℂ → ℂ := fun z => (q z)⁻¹
  have hr_diff : DifferentiableOn ℂ r (ball (0 : ℂ) 2) :=
    fun z hz => (hq_diff z hz).inv (hq_ne z hz)
  have hp0_mem : p0 ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_p0]; linarith [Real.pi_lt_four]
  let g : ℂ → ℂ := dslope r p0
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 2) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hp0_mem)).mpr hr_diff
  have hsub : closedBall (0 : ℂ) ((3 / 2 : ℝ≥0) : ℝ) ⊆ ball (0 : ℂ) 2 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    norm_num at hz
    linarith
  have hfps := (hg_diff.mono hsub).hasFPowerSeriesOnBall (show (0 : ℝ≥0) < 3 / 2 by norm_num)
  let P := cauchyPowerSeries g 0 (3 / 2 : ℝ≥0)
  refine ⟨fun n => P n (fun _ => 1), ?_, ?_⟩
  · have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) ((3 / 2 : ℝ≥0) : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_one]
      exact_mod_cast (by norm_num : (1 : ℝ≥0) < 3 / 2)
    have hsum1 := hfps.hasSum h1_mem
    exact hsum1.summable.tendsto_atTop_zero
  · intro z hz
    have hz_lt : ‖z‖ < Real.pi / 4 := by simpa [mem_ball_zero_iff] using hz
    have hz_eball : z ∈ Metric.eball (0 : ℂ) ((3 / 2 : ℝ≥0) : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]
      have hlt : ‖z‖ < (3 / 2 : ℝ) := by linarith [Real.pi_lt_four]
      exact_mod_cast hlt
    have hsum := hfps.hasSum hz_eball
    have hgz : g z = (f z)⁻¹ - ((1 / Real.sqrt 2 : ℝ) : ℂ) / (p0 - z) := by
      have hne : z ≠ p0 := by
        intro heq
        subst heq
        rw [norm_p0] at hz_lt
        linarith
      have hfz : f z ≠ 0 := f_ne_zero_on_ball (by
        rw [mem_ball_zero_iff]; linarith [Real.pi_lt_four]) hne
      have hqp0 : q p0 = -(Real.sqrt 2 : ℂ) := by
        simp only [q, dslope_same, deriv_f_p0]
      have hrp0 : r p0 = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        simp only [r, hqp0, inv_neg, one_div, Complex.ofReal_inv]
      have hqz : q z = f z / (z - p0) := by
        simp only [q, dslope_of_ne _ hne, slope_def_field, f_p0, sub_zero]
      have hrz : r z = (z - p0) / f z := by
        simp only [r, hqz, inv_div]
      simp only [g, dslope_of_ne _ hne, slope_def_field, hrz, hrp0]
      have hsub_ne : z - p0 ≠ 0 := sub_ne_zero.mpr hne
      have hsub_ne' : p0 - z ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp [hfz, hsub_ne, hsub_ne']
      ring
    rw [zero_add, hgz] at hsum
    refine hsum.congr_fun fun n => ?_
    have := (P n).map_smul_univ (fun _ : Fin n => z) (fun _ : Fin n => (1 : ℂ))
    simpa [P, smul_eq_mul, Finset.prod_const, Finset.card_fin, mul_comm] using this

private lemma coeff_eq_asymptotic :
    ∃ b : ℕ → ℂ, Tendsto b atTop (𝓝 0) ∧
      ∀ n : ℕ, ((coeff n ((cos ℚ - sin ℚ)⁻¹) : ℚ) : ℂ) =
        b n + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ (n + 1) := by
  obtain ⟨b, hb0, hbg⟩ := hasFPowerSeriesOnBall_g
  refine ⟨b, hb0, ?_⟩
  let d : ℕ → ℂ := fun n => b n + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ (n + 1)
  have hsum_d : ∀ z ∈ ball (0 : ℂ) (Real.pi / 4), HasSum (fun n => d n * z ^ n) (f z)⁻¹ := by
    intro z hz
    have hnorm : ‖z / p0‖ < 1 := by
      rw [norm_div, norm_p0, div_lt_one (by positivity)]
      simpa [mem_ball_zero_iff] using hz
    have hgeom : HasSum (fun n : ℕ => (z / p0) ^ n) (1 - z / p0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hnorm
    have hgeom2 : HasSum (fun n : ℕ => (((1 / Real.sqrt 2 : ℝ) : ℂ) * p0⁻¹) * (z / p0) ^ n)
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) * p0⁻¹) * (1 - z / p0)⁻¹) :=
      hgeom.mul_left _
    have hp0_ne : p0 ≠ 0 := by
      unfold p0
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) (by norm_num)
    have hval : (((1 / Real.sqrt 2 : ℝ) : ℂ) * p0⁻¹) * (1 - z / p0)⁻¹ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) / (p0 - z) := by
      have : p0 * (1 - z / p0) = p0 - z := by field_simp [hp0_ne]
      rw [mul_assoc, ← mul_inv, this, ← div_eq_mul_inv]
    rw [hval] at hgeom2
    have hadd := (hbg z hz).add hgeom2
    have hsum_val : (f z)⁻¹ - ((1 / Real.sqrt 2 : ℝ) : ℂ) / (p0 - z) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) / (p0 - z) = (f z)⁻¹ := sub_add_cancel _ _
    rw [hsum_val] at hadd
    convert hadd using 1
    ext n
    have hp0_inv : p0⁻¹ = ((4 / Real.pi : ℝ) : ℂ) := by
      unfold p0
      push_cast
      rw [inv_div]
    simp only [d, add_mul, div_eq_mul_inv, mul_pow, hp0_inv]
    ring
  -- Now compare power series of f(z) * (f z)⁻¹ = 1 on ball 0 (1/2)
  let u : PowerSeries ℂ := map (algebraMap ℚ ℂ) (cos ℚ - sin ℚ)
  let D : PowerSeries ℂ := PowerSeries.mk d
  have hprod_one : u * D = 1 := by
    have hu_norm_le : ∀ n : ℕ, ‖coeff n u‖ ≤ 1 := by
      intro n
      have hcu : coeff n u = ((coeff n (cos ℚ - sin ℚ) : ℚ) : ℂ) := by
        simp only [u, PowerSeries.coeff_map, eq_ratCast]
      rw [hcu]
      simp only [map_sub, PowerSeries.cos, PowerSeries.sin, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
      have hfact : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      split_ifs
      · simp only [sub_zero, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_natCast, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
        exact div_le_one_of_le₀ hfact (by positivity)
      · simp only [zero_sub, norm_neg, Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
          Rat.cast_natCast, norm_div, norm_pow, norm_one, one_pow, Complex.norm_natCast]
        exact div_le_one_of_le₀ hfact (by positivity)
    have hb_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖b n‖ ≤ C := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb0 1 zero_lt_one
      let C := 1 + ∑ k ∈ Finset.range N, ‖b k‖
      refine ⟨C, by positivity, fun n => ?_⟩
      by_cases hn : n < N
      · have hle : ‖b n‖ ≤ ∑ k ∈ Finset.range N, ‖b k‖ :=
          Finset.single_le_sum (fun k _ => norm_nonneg (b k)) (Finset.mem_range.mpr hn)
        linarith
      · have h1 := hN n (not_lt.mp hn)
        rw [dist_zero_right] at h1
        have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, ‖b k‖ :=
          Finset.sum_nonneg (fun k _ => norm_nonneg (b k))
        linarith
    obtain ⟨Cb, hCb0, hCb⟩ := hb_bd
    have hsum_u_norm : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → Summable (fun n : ℕ => ‖coeff n u * z ^ n‖) := by
      intro z hz
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      rw [norm_mul, norm_pow]
      calc ‖coeff n u‖ * ‖z‖ ^ n ≤ 1 * (1 / 2 : ℝ) ^ n := by
            gcongr
            exact hu_norm_le n
        _ = (1 / 2 : ℝ) ^ n := one_mul _
    have hsum_d_norm : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → Summable (fun n : ℕ => ‖d n * z ^ n‖) := by
      intro z hz
      have h1 : Summable (fun n : ℕ => Cb * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left Cb
      have h2pi_lt : (2 : ℝ) / Real.pi < 1 := by
        rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
      have h2 : Summable (fun n : ℕ => ((1 / Real.sqrt 2) * (4 / Real.pi)) * (2 / Real.pi) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) h2pi_lt).mul_left _
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h1.add h2)
      rw [norm_mul, norm_pow]
      have hd_le : ‖d n‖ ≤ Cb + (1 / Real.sqrt 2) * (4 / Real.pi) ^ (n + 1) := by
        dsimp only [d]
        calc ‖b n + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ (n + 1)‖
            ≤ ‖b n‖ + ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * ((4 / Real.pi : ℝ) : ℂ) ^ (n + 1)‖ := norm_add_le _ _
          _ ≤ Cb + (1 / Real.sqrt 2) * (4 / Real.pi) ^ (n + 1) := by
              gcongr
              · exact hCb n
              · rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc ‖d n‖ * ‖z‖ ^ n
          ≤ (Cb + (1 / Real.sqrt 2) * (4 / Real.pi) ^ (n + 1)) * (1 / 2 : ℝ) ^ n := by
            gcongr
        _ = Cb * (1 / 2 : ℝ) ^ n + ((1 / Real.sqrt 2) * (4 / Real.pi)) * (2 / Real.pi) ^ n := by
            rw [add_mul, pow_succ', mul_assoc, mul_assoc, ← mul_pow]
            have : (4 / Real.pi) * (1 / 2 : ℝ) = 2 / Real.pi := by ring
            rw [this]; ring
    have hsum_prod : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
        HasSum (fun n : ℕ => coeff n (u * D) * z ^ n) 1 := by
      intro z hz
      have hzu := hsum_u_norm z hz
      have hzd := hsum_d_norm z hz
      have hball_pi : z ∈ ball (0 : ℂ) (Real.pi / 4) := by
        rw [mem_ball_zero_iff]
        linarith [Real.pi_gt_three]
      have hfu : ∑' n, coeff n u * z ^ n = f z := by
        have h := (hasSum_f z).tsum_eq
        have hce : ∀ n, coeff n u = ((coeff n (cos ℚ - sin ℚ) : ℚ) : ℂ) := fun n => by
          simp only [u, PowerSeries.coeff_map, eq_ratCast]
        simp only [hce]
        exact h
      have hfd : ∑' n, d n * z ^ n = (f z)⁻¹ := (hsum_d z hball_pi).tsum_eq
      have hfz_ne : f z ≠ 0 := f_ne_zero_on_ball (by rw [mem_ball_zero_iff]; linarith) (by
        intro heq
        subst heq
        rw [norm_p0] at hz
        linarith [Real.pi_gt_three])
      have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hzu hzd
      rw [hfu, hfd, mul_inv_cancel₀ hfz_ne] at hcauchy
      have hterm : ∀ n : ℕ, (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff kl.1 u * z ^ kl.1) * (d kl.2 * z ^ kl.2)) =
          coeff n (u * D) * z ^ n := by
        intro n
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl => ?_
        have hkl' : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
        simp only [D, coeff_mk]
        rw [← hkl', pow_add]
        ring
      have hsum_c : Summable (fun n : ℕ => coeff n (u * D) * z ^ n) := by
        have := summable_sum_mul_antidiagonal_of_summable_norm' hzu hzu.of_norm hzd hzd.of_norm
        simpa only [hterm] using this
      rw [hcauchy]
      have hhs := hsum_c.hasSum
      simpa only [hterm] using hhs
    have hfps1 : HasFPowerSeriesOnBall (fun _ : ℂ => (1 : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n (u * D))) 0 ((1 / 4 : ℝ≥0) : ENNReal) := by
      refine ⟨?_, by positivity, ?_⟩
      · refine FormalMultilinearSeries.le_radius_of_tendsto _ (r := (1 / 2 : ℝ≥0)) (l := 0) ?_ |>.trans' (by
          exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; norm_num))
        have h12 : ‖((1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have h0 : Tendsto (fun n : ℕ => coeff n (u * D) * ((1 / 2 : ℝ) : ℂ) ^ n) atTop (𝓝 0) :=
          (hsum_prod ((1 / 2 : ℝ) : ℂ) h12).summable.tendsto_atTop_zero
        have h0' : Tendsto (fun n : ℕ => ‖coeff n (u * D) * ((1 / 2 : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
          simpa using h0.norm
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) h0'
        rw [FormalMultilinearSeries.ofScalars, norm_smul, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ ≤ 1 :=
          ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => by
            simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul, List.prod_ofFn, norm_prod]
            exact le_refl _
        have hmul : ‖coeff n (u * D)‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ ≤ ‖coeff n (u * D)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hmk
        exact mul_le_mul_of_nonneg_right hmul (by positivity)
      · intro y hy
        rw [Metric.mem_eball, edist_zero_right] at hy
        have hyle : ‖y‖ ≤ 1 / 2 := by
          have hlt : ‖y‖ < (1 / 4 : ℝ) := by exact_mod_cast hy
          linarith
        have hhs := hsum_prod y hyle
        refine hhs.congr_fun fun n => ?_
        simp [FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiRing_apply,
          Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm]
    have hfps2 : HasFPowerSeriesOnBall (fun _ : ℂ => (1 : ℂ))
        (constFormalMultilinearSeries ℂ ℂ (1 : ℂ)) 0 ⊤ :=
      hasFPowerSeriesOnBall_const
    have heq_fms := hfps1.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps2.hasFPowerSeriesAt
    ext n
    have hval := congrArg (fun (P : FormalMultilinearSeries ℂ ℂ ℂ) => P n (fun _ => 1)) heq_fms
    cases n with
    | zero =>
      simpa [FormalMultilinearSeries.ofScalars, constFormalMultilinearSeries] using hval
    | succ m =>
      simpa [FormalMultilinearSeries.ofScalars, constFormalMultilinearSeries] using hval
  -- Deduce D = map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹)
  have h0 : constantCoeff (cos ℚ - sin ℚ) = 1 := by
    rw [map_sub, ← coeff_zero_eq_constantCoeff]
    simp [PowerSeries.cos, PowerSeries.sin]
  have huv : (cos ℚ - sin ℚ) * (cos ℚ - sin ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [h0]; norm_num)
  have huv_c : u * map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹) = 1 := by
    change map (algebraMap ℚ ℂ) (cos ℚ - sin ℚ) * map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹) = 1
    rw [← map_mul, huv, map_one]
  have hDeq : D = map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹) := by
    have h1 : map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹) * (u * D) =
        map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹) * 1 := congrArg _ hprod_one
    rw [mul_one, ← mul_assoc, mul_comm (map (algebraMap ℚ ℂ) ((cos ℚ - sin ℚ)⁻¹)) u, huv_c, one_mul] at h1
    exact h1
  intro n
  have h1 := congrArg (coeff n) hDeq
  simp only [D, d, coeff_mk, PowerSeries.coeff_map, eq_ratCast] at h1
  exact h1.symm

lemma main_proof :
    Tendsto (fun n : ℕ => (n : ℝ) * (springer (n - 1) : ℝ) / (springer n : ℝ)) atTop
      (𝓝 (Real.pi / 4)) := by
  obtain ⟨b, hb0, hcoeff⟩ := coeff_eq_asymptotic
  let c : ℕ → ℝ := fun n => ((coeff n ((cos ℚ - sin ℚ)⁻¹) : ℚ) : ℝ)
  let w : ℕ → ℝ := fun n => c n * (Real.pi / 4) ^ (n + 1)
  have hw_eq : ∀ n : ℕ, w n = (b n).re * (Real.pi / 4) ^ (n + 1) + 1 / Real.sqrt 2 := by
    intro n
    have hre : c n = (b n).re + (1 / Real.sqrt 2) * (4 / Real.pi) ^ (n + 1) := by
      have h1 := congrArg Complex.re (hcoeff n)
      have hcast : ((coeff n ((cos ℚ - sin ℚ)⁻¹) : ℚ) : ℂ) = ((c n : ℝ) : ℂ) := by
        simp [c]
      rw [hcast, Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re] at h1
      exact h1
    simp only [w, hre, add_mul]
    congr 1
    rw [mul_assoc, ← mul_pow]
    have hpi : (4 / Real.pi) * (Real.pi / 4) = 1 := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hpi, one_pow, mul_one]
  have hpi4_lt : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have hpow_zero : Tendsto (fun n : ℕ => (Real.pi / 4) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpi4_lt).comp (tendsto_add_atTop_nat 1)
  have hbre_zero : Tendsto (fun n : ℕ => (b n).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp hb0
  have hw_lim : Tendsto w atTop (𝓝 (1 / Real.sqrt 2)) := by
    have h := (hbre_zero.mul hpow_zero).add (tendsto_const_nhds (x := 1 / Real.sqrt 2))
    simp only [mul_zero, zero_add] at h
    exact h.congr (fun n => (hw_eq n).symm)
  have hlim_ne : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hw_shift : Tendsto (fun n : ℕ => w (n - 1)) atTop (𝓝 (1 / Real.sqrt 2)) :=
    hw_lim.comp (tendsto_sub_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => (Real.pi / 4) * (w (n - 1) / w n)) atTop (𝓝 (Real.pi / 4)) := by
    have h := tendsto_const_nhds (x := Real.pi / 4) |>.mul (hw_shift.div hw_lim hlim_ne)
    simpa [div_self hlim_ne] using h
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : (Real.pi / 4) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have hsub1 : n - 1 + 1 = n := by omega
  simp only [springer, Rat.cast_mul, Rat.cast_natCast, w, c, hsub1]
  rw [hfac, pow_succ]
  field_simp [hn0, hfac_ne, hpow_ne]

end OMA.S_oeis_a003881

theorem OMA.solution : type_of% @OMA.S_oeis_a003881.main :=
  OMA.S_oeis_a003881.main_proof
