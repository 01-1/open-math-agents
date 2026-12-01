import OMAStatements.S_mo_172071

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hdeg : (OMA.S_mo_172071.P).degree = 2 := by
    unfold OMA.S_mo_172071.P; compute_degree!
  refine ⟨by simp [OMA.S_mo_172071.P], by simp [OMA.S_mo_172071.P], ?_, by simp [OMA.S_mo_172071.Q],
    by simp [OMA.S_mo_172071.Q], ?_⟩
  · unfold OMA.S_mo_172071.Q; simpa using monic_X_sub_C (1:ℚ)
  · rw [discr_of_degree_eq_two hdeg]
    simp [OMA.S_mo_172071.P, coeff_X]
