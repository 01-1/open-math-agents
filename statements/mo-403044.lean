import Mathlib
/-! # Decomposition of augmentation ideal in a group ring
https://mathoverflow.net/questions/403044

For finite G use coefficient functions for RG. A submodule of its underlying R-module is an RG-submodule exactly when closed under left translations. We ask whether an internal decomposition with the prescribed property can be chosen with this extra closure. -/
namespace OMA.S_mo_403044

def aug (R G : Type) [Ring R] [Fintype G] : Submodule R (G → R) where
  carrier := {f | ∑ g, f g = 0}
  add_mem' := by intro a b ha hb; change ∑ g, (a g + b g) = 0; rw [Finset.sum_add_distrib, show ∑ g, a g = 0 from ha, show ∑ g, b g = 0 from hb, add_zero]
  zero_mem' := by change ∑ _ : G, (0:R) = 0; simp
  smul_mem' := by intro r f hf; change ∑ g, r * f g = 0; rw [← Finset.mul_sum, show ∑ g, f g = 0 from hf, mul_zero]

def stable {R G : Type} [Ring R] [Group G] (M : Submodule R (G → R)) := ∀ g : G, ∀ f ∈ M, (fun h => f (g⁻¹ * h)) ∈ M

theorem main : ∀ (R G : Type) [Ring R] [Group G] [Fintype G], IsUnit (Fintype.card G : R) → ∀ (k : ℕ) (P : Submodule R (G → R) → Prop), (∀ A B : Submodule R (G → R), Nonempty (A ≃ₗ[R] B) → (P A ↔ P B)) → (∃ M : Fin k → Submodule R (G → R), iSupIndep M ∧ iSup M = aug R G ∧ ∀ i, P (M i)) → ∃ N : Fin k → Submodule R (G → R), iSupIndep N ∧ iSup N = aug R G ∧ ∀ i, P (N i) ∧ stable (N i) := by sorry
end OMA.S_mo_403044
