import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Convergence in law of random signed Radon measures

Source: yada, https://mathoverflow.net/questions/196090 (CC BY-SA 3.0).
A locally finite signed Radon measure on the line is represented by its integrals against compactly supported continuous tests. Differences of two locally finite positive measures give exactly these integration functionals. The product topology on test coordinates induces the vague topology.
-/

namespace OMA.S_mo_196090

open MeasureTheory
open scoped CompactlySupported

abbrev Test := ℝ →C_c ℝ

def isSignedRadon (m : Test → ℝ) : Prop :=
  ∃ μ ν : Measure ℝ, IsLocallyFiniteMeasure μ ∧ IsLocallyFiniteMeasure ν ∧
    ∀ f : Test, m f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν

abbrev M := {m : Test → ℝ // isSignedRadon m}
local instance : MeasurableSpace M := borel M

def weakLaw {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : ℕ → Measure X) (Q : Measure X) : Prop :=
  ∀ h : X → ℝ, Continuous h → (∃ b : ℝ, ∀ x, |h x| ≤ b) →
    Filter.Tendsto (fun n => ∫ x, h x ∂(P n)) Filter.atTop (nhds (∫ x, h x ∂Q))

theorem main : ∀ P : ℕ → Measure M, ∀ Q : Measure M,
    (∀ n, IsProbabilityMeasure (P n)) → IsProbabilityMeasure Q →
    (weakLaw P Q ↔ ∀ f : Test,
      weakLaw (fun n => (P n).map (fun m : M => m.val f))
        (Q.map (fun m : M => m.val f))) := by
  sorry

end OMA.S_mo_196090
