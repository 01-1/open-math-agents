import Mathlib

/-!
# Random sets of points and hyperplanes in high dimensions

Source: https://mathoverflow.net/questions/383289

Given `n ≥ 1` points `X_1, ..., X_n` chosen independently and uniformly at random from the unit
Euclidean ball `B^d ⊂ ℝ^d` (`d ≥ 1`), and independently a random hyperplane
`H_b = {z ∈ ℝ^d : z_1 = b}` with `b ~ Uniform[-1, 1]`, we reject `H_b` when `H_b` is disjoint
from the convex hull `conv(X_1, ..., X_n)`.

We prove:
1. The expected rejection probability equals `∫ b in [-1, 1], P(x_1 < b)^n db`.
2. For all `d ≥ 1`, `n ≥ 1`, and `t ∈ [0, 1]`, the expected rejection probability satisfies
   `expectedRejectionProb d hd n ≥ (1 - t) (1 - (1/2) (1 - t²)^(d/2))^n`.
3. Consequently, for the expected rejection probability to be at most `p`:
   - for any `p ∈ (0, 1)`, necessarily
     `n ≥ (2(1 - p)/(1 + p)) (1 - (1 - p)²/4)^(-d/2) ≥ (2(1 - p)/(1 + p)) exp(d(1 - p)²/8)`;
   - for any `p ∈ (0, 1/2)`, necessarily
     `n ≥ (4p(1 - p))^(-d/2) ≥ (4p)^(-d/2)`.
4. For the question's specific target `p(n) = 1/n`, for every `d ≥ 1` and every `n ≥ 2`,
   `expectedRejectionProb d hd n ≥ 2 / (n + 1) > 1 / n`, so expected rejection probability `≤ 1/n`
   is unattainable for all `n ≥ 2`.
-/

namespace OMA.S_mo_383289

open MeasureTheory Set
open scoped ENNReal

/-- The closed unit ball in `ℝ^d`. -/
def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 1

/-- The uniform probability measure on the closed unit ball `B^d ⊂ ℝ^d`. -/
noncomputable def uniformBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (unitBall d))⁻¹ • volume.restrict (unitBall d)

/-- The uniform probability measure on `[-1, 1]`. -/
noncomputable def uniformIntervalMeasure : Measure ℝ :=
  (volume (Icc (-1 : ℝ) 1))⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

/-- The coordinate hyperplane `{z ∈ ℝ^d : z_0 = b}`. -/
def hyperplane (d : ℕ) (hd : 0 < d) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | z.ofLp ⟨0, hd⟩ = b}

/-- For a fixed sample `X` of `n` points in `ℝ^d`, the probability over `b ~ Uniform[-1, 1]` that
the hyperplane `H_b` misses the convex hull of `X`. -/
noncomputable def rejectionProb (d : ℕ) (hd : 0 < d) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (uniformIntervalMeasure
    {b : ℝ | Disjoint (hyperplane d hd b) (convexHull ℝ (Set.range X))}).toReal

/-- The expected rejection probability over `n` i.i.d. uniform points in `B^d`. -/
noncomputable def expectedRejectionProb (d : ℕ) (hd : 0 < d) (n : ℕ) : ℝ :=
  ∫ X, rejectionProb d hd X ∂(Measure.pi fun _ : Fin n ↦ uniformBallMeasure d)

/-- Exact integral formula, non-asymptotic exponential lower bounds on `n` in terms of `d` and `p`,
and impossibility of achieving expected rejection probability `≤ 1/n` for all `n ≥ 2`. -/
theorem main :
    ∀ (d : ℕ) (hd : 0 < d) (n : ℕ), 1 ≤ n →
      (expectedRejectionProb d hd n =
        ∫ b in Icc (-1 : ℝ) 1,
          ((uniformBallMeasure d {x | x.ofLp ⟨0, hd⟩ < b}).toReal) ^ n) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (1 - t) * (1 - (1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) ^ n ≤
          expectedRejectionProb d hd n) ∧
      (∀ p : ℝ, 0 < p → p < 1 → expectedRejectionProb d hd n ≤ p →
        (2 * (1 - p) / (1 + p)) * (1 - (1 - p) ^ 2 / 4) ^ (-(d : ℝ) / 2) ≤ (n : ℝ) ∧
        (2 * (1 - p) / (1 + p)) * Real.exp ((d : ℝ) * (1 - p) ^ 2 / 8) ≤ (n : ℝ)) ∧
      (∀ p : ℝ, 0 < p → p < 1 / 2 → expectedRejectionProb d hd n ≤ p →
        (4 * p * (1 - p)) ^ (-(d : ℝ) / 2) ≤ (n : ℝ) ∧
        (4 * p) ^ (-(d : ℝ) / 2) ≤ (n : ℝ)) ∧
      (2 ≤ n →
        2 / ((n : ℝ) + 1) ≤ expectedRejectionProb d hd n ∧
        (1 : ℝ) / (n : ℝ) < expectedRejectionProb d hd n) := by
  sorry

end OMA.S_mo_383289
