import Mathlib
/-! # Isoartinian and isosimple modules
https://mathoverflow.net/questions/335885 -/
namespace OMA.S_mo_335885
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
def IsoSimple (P : Submodule R M) := P ≠ ⊥ ∧ ∀ Q : Submodule R M, Q ≤ P → Q ≠ ⊥ → Nonempty (Q ≃ₗ[R] P)
theorem main : (∀ c : ℕ → Submodule R M, Antitone c → ∃ n, ∀ i ≥ n, Nonempty (c n ≃ₗ[R] c i)) → ∃ S : Set (Submodule R M), (∀ P ∈ S, IsoSimple P) ∧ sSupIndep S ∧ ∀ Q : Submodule R M, Disjoint Q (sSup S) → Q = ⊥ := by sorry
end OMA.S_mo_335885
