import Mathlib
/-! # Is parquetability decidable?
https://mathoverflow.net/questions/435674 -/
namespace OMA.S_mo_435674
abbrev L := ℤ × ℤ
def Copy (T P : Finset L) : Prop := ∃ (e : L ≃ₗ[ℤ] L) (c : L), P = T.image (fun x => e x + c)
def Tiles (T : Finset L) : Prop := ∃ S : Set (Finset L), (∀ P ∈ S, Copy T P) ∧ ∀ x : L, ∃! P, P ∈ S ∧ x ∈ P
theorem main : ∃ f : Finset L → Bool, Computable f ∧ ∀ T, T.Nonempty → (f T = true ↔ Tiles T) := by sorry
end OMA.S_mo_435674
