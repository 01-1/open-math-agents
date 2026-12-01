import Mathlib
/-! # Bound of solution of PDE with a distance function
https://mathoverflow.net/questions/231663 -/
namespace OMA.S_mo_231663
open Metric Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def lap {n : ℕ} (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1))) 0
 theorem main : ∀ (n : ℕ) (_ : 0 < n) (Ω : Set (E n)), IsOpen Ω → Bornology.IsBounded Ω → IsConnected Ω → ∀ (K : ℝ), 0 < K → ∀ (u : E n → ℝ), ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) → (∀ x ∈ Ω, lap u x = -K) → (∀ x ∈ frontier Ω, u x = 0) → ∀ x ∈ Ω, Metric.infDist x (frontier Ω) ≤ u x := by sorry
end OMA.S_mo_231663
