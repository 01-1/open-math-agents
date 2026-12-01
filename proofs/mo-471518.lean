import OMAStatements.S_mo_471518
import Mathlib

open OMA.S_mo_471518 Filter Set MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_471518.main := by
  refine ⟨id, differentiable_id, rfl, fun s h => h, ?_, ?_, ?_⟩
  · intro a s hs
    change (s-a)/s = 1 + -a/s
    field_simp
    ring
  · intro a s hs
    have hn : s ≠ 0 := fun h => by simp [h] at hs
    have he : step (kernel s) = 1/s := by
      unfold step kernel
      rw [integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs)]
      simp
    simp only [he, kernel, Complex.ofReal_zero, mul_zero, Complex.exp_zero, id_eq]
    constructor
    · field_simp
    · intro h
      field_simp at h
      exact hn (by linear_combination -h)
  · intro φ _ _
    have h := (tendsto_id (x := 𝓝 (0 : ℂ))).mul_const (step φ)
    constructor
    · simpa using (tendsto_const_nhds (x := φ 0)).sub h
    · simpa using h.neg
