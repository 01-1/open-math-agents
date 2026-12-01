import Mathlib
/-! # The inter-request time distribution after aggregating arrivals
https://mathoverflow.net/questions/210671
-/
namespace OMA.S_mo_210671
open MeasureTheory ProbabilityTheory Set
/-- Coordinate zero is the window, the remaining coordinates are successive gaps from a retained arrival. -/
def epoch (n : ℕ) (z : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, z (i+1)
/-- Window-law and common gap-law as coordinate marginals. -/
def laws (ν μ : Measure ℝ) : ℕ → Measure ℝ
| 0 => ν
| _+1 => μ
/-- CDF of the next retained gap: some arrival after the window occurs by x.
The series uses only the input laws (cylinder integrals of the product law).
For a fixed window take ν = dirac T; otherwise the window is drawn independently. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν μ : Measure ℝ) (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hl : ∀ i, P.map (Z i) = laws ν μ i)
    (hw : ∀ ω, 0 ≤ Z 0 ω) (hp : ∀ i ω, 0 < Z (i+1) ω) (x : ℝ),
    P {ω | ∃ n, Z 0 ω < epoch n (fun i => Z i ω) ∧ epoch n (fun i => Z i ω) ≤ x} =
    ∑' n, (Measure.infinitePi (laws ν μ)) {z | epoch n z ≤ z 0 ∧ z 0 < epoch (n+1) z ∧ epoch (n+1) z ≤ x} := by sorry
end OMA.S_mo_210671
