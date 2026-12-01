import OMAStatements.S_mo_472679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro n hn G _ H
  constructor
  · intro hi
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian H.toIntSubmodule
    refine ⟨S, le_antisymm ?_ ?_⟩
    · rw [← hS]
      apply Submodule.span_mono
      intro v hv
      exact ⟨1, v, hv, by simp⟩
    · apply Submodule.span_le.mpr
      rintro w ⟨g, v, hv, rfl⟩
      apply hi
      change v ∈ H.toIntSubmodule
      rw [← hS]
      exact Submodule.subset_span hv
  · rintro ⟨S, hS⟩ g v hv
    let f := g.val.val.mulVecLin
    change f v ∈ H.toIntSubmodule
    change v ∈ H.toIntSubmodule at hv
    suffices hh : H.toIntSubmodule ≤ H.toIntSubmodule.comap f from hh hv
    rw [hS]
    apply Submodule.span_le.mpr
    rintro w ⟨k, u, hu, rfl⟩
    apply Submodule.subset_span
    exact ⟨g * k, u, hu, by
      simpa [f] using (Matrix.mulVec_mulVec u g.val.val k.val.val)⟩
