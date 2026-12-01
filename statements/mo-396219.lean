import Mathlib
/-! # Finite-dimensional irreducible representations of the two-loop quiver
https://mathoverflow.net/questions/396219

In vertex-space coordinates a representation is a pair of endomorphisms. We give a bounded word-span test selecting the simple pairs, and a linear intertwiner test identifying duplicates among them. -/
namespace OMA.S_mo_396219
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
abbrev Endo (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] V
def SimplePair (A B : Endo K V) := ∀ S : Submodule K V, S.map A ≤ S → S.map B ≤ S → S = ⊥ ∨ S = ⊤
def words (A B : Endo K V) (v : V) : ℕ → Submodule K V
| 0 => Submodule.span K {v}
| n+1 => let S := words A B v n; S ⊔ S.map A ⊔ S.map B

theorem main : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (A B C D : Endo K V),
  (SimplePair A B ↔ ∀ v ≠ (0 : V), words A B v (Module.finrank K V - 1) = ⊤) ∧
  (SimplePair A B → SimplePair C D →
    ((∃ e : V ≃ₗ[K] V, e.toLinearMap.comp A = C.comp e.toLinearMap ∧
        e.toLinearMap.comp B = D.comp e.toLinearMap) ↔
      ∃ f : Endo K V, f ≠ 0 ∧ f.comp A = C.comp f ∧ f.comp B = D.comp f)) := by sorry
end OMA.S_mo_396219
