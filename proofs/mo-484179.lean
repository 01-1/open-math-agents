import OMAStatements.S_mo_484179
import Mathlib
open Set OMA.S_mo_484179

theorem OMA.solution : type_of% @OMA.S_mo_484179.main := by
  intro M N _ _ f hf
  constructor
  · apply continuous_generateFrom_iff.mpr
    intro s hs
    rcases hs with ⟨U, hU, rfl | rfl⟩
    · apply TopologicalSpace.GenerateOpen.basic
      refine ⟨f ⁻¹' U, hf.isOpen_preimage U hU, Or.inl ?_⟩
      ext A
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, hx, hy⟩
      · rintro ⟨x, hx, hfx⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, hfx⟩
    · apply TopologicalSpace.GenerateOpen.basic
      refine ⟨f ⁻¹' U, hf.isOpen_preimage U hU, Or.inr ?_⟩
      ext A
      exact image_subset_iff
  · apply continuous_generateFrom_iff.mpr
    intro s hs
    rcases hs with ⟨U, hU, rfl | rfl⟩
    · simpa [hit, preimage_setOf_eq] using hU
    · simpa [inside, preimage_setOf_eq] using hU
