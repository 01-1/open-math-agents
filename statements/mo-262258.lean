import Mathlib
/-! # A variance computation
https://mathoverflow.net/questions/262258

Expand the (real) Hermitian trace in real parts of closed-walk monomials.
Pairwise independence of entries does not assert independence of walks.
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OMA.S_mo_262258
noncomputable def walk {Ω : Type*} {n k : ℕ} (X : Fin n → Fin n → Ω → ℂ) (a : Fin k → Fin n) (ω : Ω) : ℝ :=
  (∏ t, X (a t) (a (finRotate k t)) ω).re

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k : ℕ) (_ : 0 < n) (_ : 0 < k) (_ : Even k)
    (X : Fin n → Fin n → Ω → ℂ),
    (∀ i j, Measurable (X i j)) →
    (∀ i j ω, X i j ω = star (X j i ω)) →
    (∀ i j l m, (i,j) ≠ (l,m) → (i,j) ≠ (m,l) → IndepFun (X i j) (X l m) μ) →
    (∀ a : Fin k → Fin n, MemLp (walk X a) 2 μ) →
    variance (fun ω => (∑ a : Fin k → Fin n, ∏ t, X (a t) (a (finRotate k t)) ω).re) μ =
      ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, covariance (walk X a) (walk X b) μ := by sorry
end OMA.S_mo_262258
