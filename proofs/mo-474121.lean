import OMAStatements.S_mo_474121
import Mathlib
open OMA.S_mo_474121
private def p : Path3 := fun k i => if i = 0 then (if k = 0 then 1 else if k = 1 then -1 else 0) else 0
private def q : Path3 := fun k i => if i = 1 then (if k = 1 then 1 else if k = 2 then -1 else 0) else 0
private theorem calcNorm (f : Path3 → ℝ) (hp : f p = 0) (hq : f q = 0) (hm : 0 < f ((1/2 : ℝ) • p + (1/2 : ℝ) • q)) : ¬ ConvexOn ℝ Set.univ f := by
  intro h
  have hh := h.2 (Set.mem_univ p) (Set.mem_univ q) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  simp only [hp,hq,smul_zero,add_zero] at hh
  exact (not_le.mpr hm) hh

theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    change ‖(a • x 1 + b • y 1) - (a • x 0 + b • y 0)‖ ≤ _
    have eqn : (a • x 1 + b • y 1) - (a • x 0 + b • y 0) = a • (x 1 - x 0) + b • (y 1 - y 0) := by rw [smul_sub, smul_sub]; abel
    rw [eqn]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using norm_add_le (a • (x 1 - x 0)) (b • (y 1 - y 0))
  · apply calcNorm <;> norm_num [one, second,p,q,Fin.sum_univ_two,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,h20,h21,Ne.symm h20,Ne.symm h21]
  · apply calcNorm <;> norm_num [two, second,p,q,Fin.sum_univ_two,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,h20,h21,Ne.symm h20,Ne.symm h21,Real.sqrt_pos]
