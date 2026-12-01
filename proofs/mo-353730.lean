import OMAStatements.S_mo_353730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  intro μ
  have hp : MeasureTheory.IsProbabilityMeasure μ := by
    show MeasureTheory.IsProbabilityMeasure ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4))
    infer_instance
  have hsw : OMA.S_mo_353730.Swap * (1 : OMA.S_mo_353730.Mat) ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_353730.Swap, Matrix.of_apply] at h2
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MeasureTheory.Measure.map_fst_prod.trans (by simp)
  · exact MeasureTheory.Measure.map_snd_prod.trans (by simp)
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_353730.X, OMA.S_mo_353730.Eigenvalues, Matrix.mul_apply, Matrix.diagonal, sq]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_353730.Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have e1 : {ω : ℝ × ℝ | (1 : OMA.S_mo_353730.Mat) = 1} = Set.univ := by ext; simp
    have e2 : {ω : ℝ × ℝ | OMA.S_mo_353730.Swap * (1 : OMA.S_mo_353730.Mat) = 1} = ∅ := by
      ext ω; simp only [mul_one, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; intro h; apply hsw; simpa using h
    show μ _ ≠ μ _
    rw [e1, e2]
    simp
