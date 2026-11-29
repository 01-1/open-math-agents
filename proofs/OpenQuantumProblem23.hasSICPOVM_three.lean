import FormalConjectures.OpenQuantumProblems.«23»

/-! Use the established overlap constant and normalization for the Hesse family.
The first proof is credited to @jlgmaarav. Later revisions: @MMexicann and @jacklarmer. -/

open OpenQuantumProblem23

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_three := by
  refine ⟨hesseFamily, hesseFamily_normalized, fun i j hij => ?_⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : hesseS ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [overlapSq, hesseFamily, vec3, Fin.sum_univ_three, Complex.normSq_apply,
      pow_two, ω, sicOverlapSq_three] <;> ring_nf <;> grind
