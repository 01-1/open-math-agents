import Mathlib
/-! # Identification of ultrafilters with measures
https://mathoverflow.net/questions/306911

On a power set, consider finitely additive zero-one probabilities. The ultrafilter representation of these probabilities also represents the Stone–Čech compactification, compatibly with the original points, exactly in the discrete case.
-/
namespace OMA.S_mo_306911

def Probability (X : Type*) := {m : Set X → ℕ // m ∅ = 0 ∧ m Set.univ = 1 ∧ (∀ s, m s ≤ 1) ∧ ∀ s t, Disjoint s t → m (s ∪ t) = m s + m t}

theorem main : ∀ (X : Type*) [TopologicalSpace X],
    (∃ e : Ultrafilter X ≃ Probability X, ∀ p s, (e p).1 s = 1 ↔ s ∈ p) ∧
    (DiscreteTopology X ↔ ∃ h : StoneCech X ≃ₜ Ultrafilter X,
      ∀ x, h (stoneCechUnit x) = pure x) := by sorry
end OMA.S_mo_306911
