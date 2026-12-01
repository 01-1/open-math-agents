import Mathlib

namespace OMA.S_mo_160593

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal

/-- Standard complex normal distribution `𝒩(0, 1/2) + i 𝒩(0, 1/2)` on `ℂ`. -/
noncomputable def complexStdNormal : Measure ℂ :=
  ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
    fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)

/-- Product distribution of `n` i.i.d. standard complex normal entries on `ℂⁿ`. -/
noncomputable def complexStdNormalVec (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ : Fin n => complexStdNormal

/-- The random matrix `A(a) = |a₀|² a a*` associated with a vector `a ∈ ℂⁿ`. -/
noncomputable def sampleMatrix (n : ℕ) [NeZero n] (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((‖a 0‖ ^ 2 : ℝ) : ℂ) * (a i * star (a j))

/-- The claim from MathOverflow #160593: for small `δ > 0`, `m ≥ c(δ) n` i.i.d. samples
from `A = |a₁|² a a*` suffice for the empirical mean to concentrate within `δ` of `𝔼[A]`
in spectral norm with high probability as `n → ∞`. -/
theorem main :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ c : ℝ, 0 < c ∧
          ∃ N : ℕ, 1 ≤ N ∧
            ∀ n : ℕ, ∀ [NeZero n], N ≤ n →
              ∀ m : ℕ, 1 ≤ m → c * (n : ℝ) ≤ (m : ℝ) →
                (Measure.pi fun _ : Fin m => complexStdNormalVec n)
                  {ω : Fin m → Fin n → ℂ |
                    ‖((m : ℂ)⁻¹ • ∑ r : Fin m, sampleMatrix n (ω r)) -
                      (∫ a : Fin n → ℂ, sampleMatrix n a ∂(complexStdNormalVec n))‖ ≤ δ} ≥
                  ENNReal.ofReal (1 - ε) := by
  sorry

end OMA.S_mo_160593
