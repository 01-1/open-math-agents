import OMAStatements.S_mo_384150
import Mathlib

open OMA.S_mo_384150

private noncomputable def vel (t : ℝ) : ℂ := -(Real.sin t : ℂ) + (Real.cos t : ℂ) * Complex.I

private theorem dg : deriv g = vel := by
  funext t
  exact (((Real.hasDerivAt_cos t).ofReal_comp).add (((Real.hasDerivAt_sin t).ofReal_comp).mul_const Complex.I)).deriv.trans (by simp [vel])

private theorem dv (t : ℝ) : deriv vel t = -g t := by
  exact (((Real.hasDerivAt_sin t).ofReal_comp.neg).add (((Real.hasDerivAt_cos t).ofReal_comp).mul_const Complex.I)).deriv.trans (by simp [g]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_384150.main := by
  constructor
  · intro t
    rw [dg, dv]
    refine ⟨?_, ?_, rfl⟩
    · rw [Complex.norm_def, Complex.normSq_apply]
      simp only [g, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    · rw [Complex.norm_def, Complex.normSq_apply]
      simp only [vel, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, ← sq, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · intro C hC
    refine ⟨C/2, by positivity, by linarith, ?_⟩
    intro w _ hw
    rw [dg, dv] at hw
    have hh := congrArg Complex.im hw
    simp only [g, vel, Complex.add_im, Complex.smul_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, smul_eq_mul, Real.sin_zero, Real.cos_zero, neg_zero, zero_add, mul_zero, mul_one, add_zero] at hh
    linarith [Real.sin_lt (show 0 < C/2 by positivity)]
