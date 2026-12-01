import Mathlib
/-! # Error bound on matrix vector multiplication
https://mathoverflow.net/questions/130670

A deterministic Euclidean relative-error bound, hence valid for every realization of uniformly located errors. M bounds the magnitudes of the known entrywise products. -/
namespace OMA.S_mo_130670
open Matrix
 theorem main : ∀ (n : ℕ) [NeZero n] (A D : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (S : Finset (Fin n × Fin n)) (β : ℕ) (M : ℝ), A.PosDef → p ≠ 0 → S.card ≤ β → 0 ≤ M → (∀ i j, |A i j * p j| ≤ M) → (∀ i j, (i,j) ∉ S → D i j = 0) → (∀ i j, (i,j) ∈ S → D i j = -A i j ∨ D i j = -2 * A i j ∨ D i j = A i j) → ‖(WithLp.toLp 2 (D.mulVec p) : EuclideanSpace ℝ (Fin n))‖ / ‖(WithLp.toLp 2 (A.mulVec p) : EuclideanSpace ℝ (Fin n))‖ ≤ (β * (2*M)) / ‖(WithLp.toLp 2 (A.mulVec p) : EuclideanSpace ℝ (Fin n))‖ := by sorry
end OMA.S_mo_130670
