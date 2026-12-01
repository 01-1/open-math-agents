import OMAStatements.S_mo_337833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro k K _ _ _ Y _ _ Z₁ Z₂ X P _ _ _ _ df di dp square generates onto
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← generates]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  refine ⟨di u, ?_⟩
  simp only [LinearMap.comp_apply]
  change (Z₂.mkQ.baseChange K) ((df.comp di) u) = _
  rw [square]
  simp [LinearMap.baseChange_comp]
