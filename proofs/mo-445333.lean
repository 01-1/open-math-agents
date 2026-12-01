import OMAStatements.S_mo_445333

open OMA.S_mo_445333

private lemma coframe_im_identity (μ v w : ℂ) :
    (star (coframe μ v) * coframe μ w).im = (1 - Complex.normSq μ) * (star v * w).im := by
  simp only [coframe, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma coframe_ne_zero {μ v : ℂ} (hμ : Complex.normSq μ ≠ 1) (hv : v ≠ 0) :
    coframe μ v ≠ 0 := by
  intro hz
  have h1 : v = -(μ * star v) := eq_neg_of_add_eq_zero_left hz
  have h2 : Complex.normSq v = Complex.normSq μ * Complex.normSq v := by
    conv_lhs => rw [h1]
    simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  have hv0 : Complex.normSq v ≠ 0 := (Complex.normSq_pos.mpr hv).ne'
  have h3 : (1 - Complex.normSq μ) * Complex.normSq v = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact hμ (by linarith)
  · exact hv0 h

private lemma coframe_quarter_turn {z w : ℂ} (hz : z ≠ 0)
    (hre : (star z * w).re = 0) (hlen : Complex.normSq w = Complex.normSq z) :
    w = Complex.I * z ∨ w = -Complex.I * z := by
  have hsq : (star z * w).im ^ 2 = (Complex.normSq z) ^ 2 := by
    have hns : Complex.normSq (star z * w) = (star z * w).re ^ 2 + (star z * w).im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hre, zero_pow two_ne_zero, zero_add] at hns
    rw [← hns, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hlen, sq]
  have hstar : star z ≠ 0 := by simpa [Complex.star_def] using hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with him | him
  · left
    have h1 : star z * w = Complex.I * (Complex.normSq z : ℂ) :=
      Complex.ext (by simpa using hre) (by simpa using him)
    have h2 : star z * (Complex.I * z) = Complex.I * (Complex.normSq z : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    exact mul_left_cancel₀ hstar (h1.trans h2.symm)
  · right
    have h1 : star z * w = -Complex.I * (Complex.normSq z : ℂ) :=
      Complex.ext (by simpa using hre) (by simpa using him)
    have h2 : star z * (-Complex.I * z) = -Complex.I * (Complex.normSq z : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    exact mul_left_cancel₀ hstar (h1.trans h2.symm)

theorem OMA.solution : type_of% @OMA.S_mo_445333.main := by
  intro φ μ hμ j horth hlen hcw v
  by_cases hv : v = 0
  · subst hv
    simp [j.map_zero]
  have hexp : Real.exp (2 * φ) ≠ 0 := (Real.exp_pos (2 * φ)).ne'
  have hz : coframe μ v ≠ 0 := coframe_ne_zero hμ hv
  have hre : (star (coframe μ v) * coframe μ (j v)).re = 0 := by
    have h := horth v
    simp only [metricPair, mul_eq_zero] at h
    exact h.resolve_left hexp
  have hns : Complex.normSq (coframe μ (j v)) = Complex.normSq (coframe μ v) := by
    have h := hlen v
    simp only [metricPair] at h
    have h' := mul_left_cancel₀ hexp h
    have hid : ∀ x : ℂ, (star x * x).re = Complex.normSq x := fun x => by
      simp [Complex.normSq_apply]
    rw [← hid (coframe μ (j v)), ← hid (coframe μ v)]
    exact h'
  have hcw_v : (star v * j v).im < 0 := hcw v hv
  have him_prod : (star (coframe μ v) * coframe μ (j v)).im =
      (1 - Complex.normSq μ) * (star v * j v).im := coframe_im_identity μ v (j v)
  have hz_pos : 0 < Complex.normSq (coframe μ v) := Complex.normSq_pos.mpr hz
  have hcoframe_j : coframe μ (j v) =
      (-Complex.I * ((1 - Complex.normSq μ : ℝ) : ℂ) /
        ((abs (1 - Complex.normSq μ) : ℝ) : ℂ)) * coframe μ v := by
    have hd : (1 - Complex.normSq μ : ℝ) ≠ 0 := sub_ne_zero.mpr hμ.symm
    rcases coframe_quarter_turn hz hre hns with hplus | hminus
    · have him_val : (star (coframe μ v) * coframe μ (j v)).im = Complex.normSq (coframe μ v) := by
        rw [hplus, ← mul_assoc, mul_comm (star (coframe μ v)) Complex.I, mul_assoc]
        simp [Complex.normSq_apply]
      have hneg : 1 - Complex.normSq μ < 0 := by
        by_contra hnonneg
        push Not at hnonneg
        have hle : (star (coframe μ v) * coframe μ (j v)).im ≤ 0 := by
          rw [him_prod]
          exact mul_nonpos_of_nonneg_of_nonpos hnonneg hcw_v.le
        linarith
      rw [hplus, abs_of_neg hneg]
      have hdC : (1 - (Complex.normSq μ : ℂ)) ≠ 0 := by
        simpa using Complex.ofReal_ne_zero.mpr hd
      push_cast
      field_simp [hdC]
    · have him_val : (star (coframe μ v) * coframe μ (j v)).im = -Complex.normSq (coframe μ v) := by
        rw [hminus, ← mul_assoc, mul_comm (star (coframe μ v)) (-Complex.I), mul_assoc]
        simp [Complex.normSq_apply]
      have hpos : 0 < 1 - Complex.normSq μ := by
        by_contra hnonpos
        push Not at hnonpos
        have hge : 0 ≤ (star (coframe μ v) * coframe μ (j v)).im := by
          rw [him_prod]
          exact mul_nonneg_of_nonpos_of_nonpos hnonpos hcw_v.le
        linarith
      rw [hminus, abs_of_pos hpos]
      have hdC : (1 - (Complex.normSq μ : ℂ)) ≠ 0 := by
        simpa using Complex.ofReal_ne_zero.mpr hd
      push_cast
      field_simp [hdC]
  have hinv : ∀ u : ℂ, ((1 - Complex.normSq μ : ℝ) : ℂ) * u =
      coframe μ u - μ * star (coframe μ u) := fun u => by
    apply Complex.ext <;>
      simp [coframe, Complex.normSq_apply] <;> ring
  have hd : (1 - Complex.normSq μ : ℝ) ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hdC : ((1 - Complex.normSq μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have habsC : ((abs (1 - Complex.normSq μ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hd)
  let c : ℂ := -Complex.I * ((1 - Complex.normSq μ : ℝ) : ℂ) /
    ((abs (1 - Complex.normSq μ) : ℝ) : ℂ)
  have hc_star : star c = -c := by
    simp only [c, map_div₀, map_mul, map_neg, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have heq := hinv (j v)
  rw [hcoframe_j] at heq
  change ((1 - Complex.normSq μ : ℝ) : ℂ) * j v =
      c * coframe μ v - μ * star (c * coframe μ v) at heq
  rw [star_mul, hc_star] at heq
  have hmul_c : c * ((1 + (Complex.normSq μ : ℂ)) * v + 2 * μ * star v) =
      c * coframe μ v - μ * (star (coframe μ v) * (-c)) := by
    apply Complex.ext <;>
      simp [coframe, Complex.normSq_apply] <;> ring
  rw [← hmul_c] at heq
  apply mul_left_cancel₀ hdC
  rw [heq]
  simp only [c]
  field_simp [hdC, habsC]
