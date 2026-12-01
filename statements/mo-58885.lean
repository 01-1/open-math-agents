import Mathlib
/-! # Extremal curves with a should-pass-through constraint
https://mathoverflow.net/questions/58885

For fixed endpoints and an ordered finite list of prescribed intermediate points,
cut an admissible curve at those visits.  The theorem states that the straight
legs are admissible and minimize the total metric length, with the length of a
cut curve represented by the sum of the variations of its legs.
-/
namespace OMA.S_mo_58885
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev I := Set.Icc (0 : ℝ) 1
def leg (a b : Plane) (t : I) := a + (t : ℝ) • (b - a)
noncomputable def len (f : I → Plane) := eVariationOn f Set.univ

theorem main : ∀ (A B : Plane) (n : ℕ), 1 ≤ n → ∀ p : ℕ → Plane,
 p 0 = A → p n = B →
 (∀ i < n, Continuous (leg (p i) (p (i+1))) ∧
   leg (p i) (p (i+1)) 0 = p i ∧ leg (p i) (p (i+1)) 1 = p (i+1)) ∧
 (∑ i ∈ Finset.range n, len (leg (p i) (p (i+1)))) =
   ∑ i ∈ Finset.range n, edist (p i) (p (i+1)) ∧
 ∀ f : ℕ → I → Plane,
 (∀ i < n, Continuous (f i) ∧ f i 0 = p i ∧ f i 1 = p (i+1)) →
 (∑ i ∈ Finset.range n, edist (p i) (p (i+1))) ≤
   ∑ i ∈ Finset.range n, len (f i) := by sorry
end OMA.S_mo_58885
