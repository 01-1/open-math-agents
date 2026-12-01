import OMAStatements.S_mo_463240

open OMA.S_mo_463240

private theorem branchCriterion (z w : ℂ) (hz : z ≠ 0) :
    IndependentOfLog z w ↔ ∃ n : ℤ, w = (n : ℂ) := by
  let p : ℂ := 2 * Real.pi * Complex.I
  have hp0 : p ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hp : Complex.exp p = 1 := Complex.exp_eq_one_iff.mpr ⟨1, by simp [p]⟩
  constructor
  · intro h
    let a := Complex.log z
    have ha : Complex.exp a = z := Complex.exp_log hz
    have hab : Complex.exp (a + p) = z := by rw [Complex.exp_add, ha, hp, mul_one]
    have he := h (a + p) a hab ha
    rw [mul_add, Complex.exp_add] at he
    have hcancel : Complex.exp (w * a) * Complex.exp (w * p) =
        Complex.exp (w * a) * 1 := by rwa [mul_one]
    have he' := mul_left_cancel₀ (Complex.exp_ne_zero (w * a)) hcancel
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he'
    exact ⟨n, mul_right_cancel₀ hp0 hn⟩
  · rintro ⟨n, rfl⟩ a b ha hb
    have he : Complex.exp (a - b) = 1 := by rw [Complex.exp_sub, ha, hb, div_self hz]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
    have hperiod : Complex.exp ((n : ℂ) * a - (n : ℂ) * b) = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨n * k, ?_⟩
      rw [← mul_sub, hk, Int.cast_mul]
      ring
    rw [Complex.exp_sub] at hperiod
    exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hperiod

theorem OMA.solution : type_of% @OMA.S_mo_463240.main := by
  refine ⟨branchCriterion, ?_⟩
  intro z hz h
  obtain ⟨n, hn⟩ := (branchCriterion z _ hz).mp h
  have hIm := congrArg Complex.im hn
  norm_num [Complex.add_im, Complex.mul_im] at hIm
