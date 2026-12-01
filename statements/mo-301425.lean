import Mathlib

/-! # Bound on change in relative length from 'well-behaved' Jacobian?
Source: https://mathoverflow.net/questions/301425

A sufficient condition is uniform two-sided metric distortion on M. Length is
metric total variation on the parameter interval, not endpoint displacement.
-/
namespace OMA.S_mo_301425

open scoped NNReal ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def len {X : Type*} [MetricSpace X] (p : unitInterval → X) : ℝ :=
  (eVariationOn p Set.univ).toReal

theorem main : ∀ {n : ℕ} (M : Set (E 2)) (f : E 2 → E n),
    IsPathConnected M → DifferentiableOn ℝ f M →
    ∀ (c C : ℝ≥0), 0 < c → c ≤ C →
    (∀ x ∈ M, ∀ y ∈ M, c * edist x y ≤ edist (f x) (f y) ∧
      edist (f x) (f y) ≤ C * edist x y) →
    ∀ (p q : unitInterval → E 2), Continuous p → Continuous q →
    (∀ t, p t ∈ M) → (∀ t, q t ∈ M) →
    eVariationOn p Set.univ ≠ ⊤ → eVariationOn q Set.univ ≠ ⊤ → 0 < len q →
    eVariationOn (f ∘ p) Set.univ ≠ ⊤ ∧ eVariationOn (f ∘ q) Set.univ ≠ ⊤ ∧
    0 < len (f ∘ q) ∧
    (c : ℝ) / C * (len p / len q) ≤ len (f ∘ p) / len (f ∘ q) ∧
    len (f ∘ p) / len (f ∘ q) ≤ (C : ℝ) / c * (len p / len q) := by sorry
end OMA.S_mo_301425
