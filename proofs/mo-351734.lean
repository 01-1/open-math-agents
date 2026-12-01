import OMAStatements.S_mo_351734

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  exact ⟨minpoly.natDegree_le α, minpoly.degree_dvd (Algebra.IsIntegral.isIntegral α)⟩
