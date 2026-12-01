import Mathlib

namespace OMA.S_mo_324975

/-- Semistandard tableaux with entries in `Fin d`: rows are weakly increasing
and columns are strictly increasing. -/
noncomputable def tableaux (μ : YoungDiagram) (d : ℕ) :
    Finset (↥μ.cells → Fin d) := by
  classical
  exact Finset.univ.filter (fun T =>
    (∀ a b : ↥μ.cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a ≤ T b) ∧
    (∀ a b : ↥μ.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b))

/-- The tableau formula for the Schur polynomial. This is the polynomial
extension of the alternant quotient, and is defined also at coincident variables. -/
noncomputable def schur (μ : YoungDiagram) (d : ℕ) (t : Fin d → ℂ) : ℂ :=
  ∑ T ∈ tableaux μ d, ∏ c : ↥μ.cells, t (T c)

/--
# Schur function on unit circles
Source: https://mathoverflow.net/questions/324975

For a partition of `n = μ.cells.card`, let `D` be its number of semistandard
tableaux on `d` letters (equivalently its Schur value at all ones).
Pairwise distance less than `u` gives `D * max 0 (1 - n*u) ≤ |s| ≤ D`.
In the separated-variable regime the always-valid bounds are `0 ≤ |s| ≤ D`.
These estimates require no distinctness assumption on the variables.
-/
theorem main :
  ∀ (μ : YoungDiagram) (d : ℕ), 0 < d →
  ∀ (u : ℝ) (t : Fin d → ℂ), (∀ i, ‖t i‖ = 1) →
    ((∀ i j, ‖t i - t j‖ < u) →
      (tableaux μ d).card * max 0 (1 - (μ.cells.card : ℝ) * u) ≤ ‖schur μ d t‖ ∧
      ‖schur μ d t‖ ≤ ((tableaux μ d).card : ℝ)) ∧
    ((∃ i j, u < ‖t i - t j‖) →
      0 ≤ ‖schur μ d t‖ ∧ ‖schur μ d t‖ ≤ ((tableaux μ d).card : ℝ)) := by sorry

end OMA.S_mo_324975
