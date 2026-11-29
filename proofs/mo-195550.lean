import OMAStatements.S_mo_195550
import Mathlib

open Matrix
open OMA.S_mo_195550

private theorem block {R : Type*} [CommRing R] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D) :
    (IsUnit (fromBlocks A B C D) ↔ IsUnit (A - B * D⁻¹ * C)) ∧
      (IsUnit (fromBlocks A B C D) → (fromBlocks A B C D)⁻¹ =
        assembleInverse B C D (A - B * D⁻¹ * C)⁻¹) := by
  letI : Invertible D := hD.invertible
  have hi : IsUnit (fromBlocks A B C D) ↔ IsUnit (A - B * D⁻¹ * C) := by
    simpa only [invOf_eq_nonsing_inv] using
      (isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := D))
  refine ⟨hi, fun h => ?_⟩
  letI : Invertible (fromBlocks A B C D) := h.invertible
  letI : Invertible (A - B * ⅟D * C) := by
    simpa only [invOf_eq_nonsing_inv] using (hi.mp h).invertible
  simpa only [invOf_eq_nonsing_inv, assembleInverse] using invOf_fromBlocks₂₂_eq A B C D

theorem OMA.solution : type_of% @OMA.S_mo_195550.main := by
  intro R _ a b c P B C D
  dsimp only
  intro hD hW
  let S := P - B * D⁻¹ * C
  let T := S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁
  have h₁ := block P B C D hD
  have h₂ := block S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ hW
  rw [fromBlocks_toBlocks] at h₂
  change (IsUnit (fromBlocks P B C D) ↔ IsUnit T) ∧ _
  refine ⟨h₁.1.trans h₂.1, fun h => ?_⟩
  rw [h₁.2 h, h₂.2 (h₁.1.mp h)]