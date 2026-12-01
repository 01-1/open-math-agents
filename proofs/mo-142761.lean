import OMAStatements.S_mo_142761
import Mathlib

open OMA.S_mo_142761

theorem OMA.solution : type_of% @OMA.S_mo_142761.main := by
  intro A z s add hz hs ind₁ ind₂
  have left (a b : A) : add (s a) b = s (add a b) := by
    apply ind₁ a _ _ b
    · rw [hz, hz]
    · intro t h
      rw [hs, hs, h]
  apply ind₂
  · exact Or.inl ⟨z, hz z⟩
  · intro x hx
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
    · exact Or.inl ⟨s y, by rw [hs, left]⟩
