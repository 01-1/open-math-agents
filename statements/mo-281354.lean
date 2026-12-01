import Mathlib

/-! # Can we get rid of this test function?
Source: https://mathoverflow.net/questions/281354
-/
namespace OMA.S_mo_281354
open scoped ContDiff

abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Sum of the unmixed second partial derivatives in the standard orthonormal basis. -/
noncomputable def lap {N : ℕ} (φ : Space N → ℝ) (x : Space N) : ℝ :=
  ∑ i : Fin N, (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)

theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ (c : Space N) (b : ℝ), 0 < b →
    ∀ (f : Space N → ℝ) (M : ℝ), 0 < M →
    (∀ x ∈ Metric.ball c b, ∀ r R : ℝ, 0 < r → r < R →
      Metric.closedBall x R ⊆ Metric.ball c b →
      ∀ φ : Space N → ℝ, ContDiff ℝ ∞ φ → (∀ z, 0 ≤ φ z) →
      tsupport φ ⊆ Metric.ball x R → Set.EqOn φ (fun _ => 1) (Metric.closedBall x r) →
      |f x| ≤ M * sSup ((fun z => |lap φ z|) '' Metric.ball c b)) →
    ∀ x ∈ Metric.ball c b, ∃ δ > 0, ∃ C : ℝ, ∀ y ∈ Metric.ball x δ, y ∈ Metric.ball c b → |f y| ≤ C := by sorry

end OMA.S_mo_281354
