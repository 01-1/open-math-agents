import OMAStatements.S_mo_264812

theorem OMA.solution : type_of% @OMA.S_mo_264812.main := by
  refine ⟨?_, ℕ → ZMod 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · intro 𝕜 _ _ _ _ _ _ _ _ _ _
    exact FiniteDimensional.of_locallyCompactSpace 𝕜
  · intro hfin
    have : Finite (ℕ → ZMod 2) := Module.finite_of_finite (ZMod 2)
    exact not_finite (ℕ → ZMod 2)
