import Mathlib

/-!
# Volume radius of an inscribed polytope with polynomially many facets

Source: https://mathoverflow.net/questions/484890, posed by Tomer Milo.
Credit: @lozeio

The author asks whether the normalized volume radius stays bounded away from one for
polynomially many facets and explicitly conjectures this in the comments. The gap may
depend on the polynomial degree. The final, more general question asks what happens for
subexponentially many facets without proposing a particular bound.
-/

namespace OMA.S_mo_484890

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A bounded intersection of `m` closed halfspaces is a polytope with at most `m` facets.
Conversely, every full-dimensional polytope is the intersection of its facet halfspaces. -/
def region {n m : ℕ} (u : Fin m → Space n) (b : Fin m → ℝ) : Set (Space n) :=
  {x | ∀ i, inner ℝ (u i) x ≤ b i}

noncomputable def volumeRadius {n : ℕ} (P : Set (Space n)) : ℝ :=
  (volume.real P / volume.real (Metric.closedBall (0 : Space n) 1)) ^ (1 / (n : ℝ))

/-- For each fixed polynomial degree, is there a dimension-independent gap below one? -/
theorem main :
    ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ m : ℕ, m ≤ n ^ k → ∀ (u : Fin m → Space n) (b : Fin m → ℝ),
        region u b ⊆ Metric.closedBall 0 1 → volumeRadius (region u b) ≤ c := by
  sorry

end OMA.S_mo_484890
