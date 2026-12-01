import OMAStatements.S_mo_325451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325451.main := by
  intro E F _ _ _ _ _ _ A p q
  apply le_antisymm
  · apply le_iInf
    intro z
    apply iInf_le_of_le (A.adjoint z)
    apply iInf_le_of_le (-z)
    apply iInf_le_of_le (map_neg A.adjoint z)
    apply iInf_le_of_le (-z)
    apply iInf_le_of_le (show -z - -z ∈ (LinearMap.range A.toLinearMap)ᗮ by simp)
    exact le_rfl
  · refine le_iInf fun b => le_iInf fun u => le_iInf fun hu => le_iInf fun v => le_iInf fun hv => ?_
    have hzero : A.adjoint (u-v) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [A.adjoint_inner_left]
      exact (Submodule.mem_orthogonal' _ _).mp hv _ ⟨_, rfl⟩
    rw [map_sub, sub_eq_zero] at hzero
    apply iInf_le_of_le (-v)
    simp [map_neg, ← hzero, hu]
