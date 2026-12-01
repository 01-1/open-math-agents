import OMAStatements.S_mo_92969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92969.main := by
  refine ⟨Real.sin, 2 * Real.pi, Real.contDiff_sin, by positivity, ?_, ?_⟩
  · intro k _ x
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]
    ring
  · intro h
    specialize h (Real.pi / 2)
    rw [Real.deriv_sin, Real.deriv_cos, Real.sin_pi_div_two] at h
    norm_num at h
