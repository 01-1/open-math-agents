import OMAStatements.S_mo_253322
import Mathlib
open OMA.S_mo_253322

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  intro E _ _
  constructor
  · let A : ℂ → ℂ →L[ℂ] ℂ := fun _ => (2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ
    refine ⟨fun z => Real.exp z.re, A, ⟨Complex.reCLM.contDiff.contDiffOn.exp, fun _ _ => Real.exp_pos _⟩, ?_, ?_⟩
    · intro x _ v
      rw [show fderiv ℝ (fun z : ℂ => Real.exp z.re) x = Real.exp x.re • Complex.reCLM from (Complex.reCLM.hasFDerivAt.exp).fderiv]
      simp [A, Complex.mul_re, smul_eq_mul]
      <;> ring
    · intro h
      have := DFunLike.congr_fun h (1 : ℂ)
      norm_num [A] at this
  · intro U _ c hc A h x hx
    ext v
    have hz (t : E) : (A x t).re = 0 := by
      have ht := h x hx t
      simpa [hc.ne'] using ht
    apply Complex.ext
    · simpa using hz v
    · have ht := hz (Complex.I • v)
      simpa [map_smul, smul_eq_mul, Complex.mul_re] using ht
