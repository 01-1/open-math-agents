import OMAStatements.S_mo_369965

theorem OMA.solution : type_of% @OMA.S_mo_369965.main := by
  intro D _ Ω _ μ n X v t hv ht
  refine ⟨?_, ?_⟩
  · intro Y _
    refine MeasureTheory.lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    exact Finset.sum_le_sum fun i _ => dist_triangle _ _ _
  · refine ⟨fun i ω => X (Fin.castSucc i) ω, ?_, ?_⟩
    · intro i ω
      rw [dist_self]
      exact mul_nonneg hv.le ht.le
    · congr 1
      ext ω
      simp [OMA.S_mo_369965.totalDetourDistance, OMA.S_mo_369965.totalDirectDistance]
