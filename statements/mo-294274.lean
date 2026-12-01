import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Group.Basic

/-!
# When are all the convolution roots of an infinitely divisible probability measure infinitely divisible?

Source: https://mathoverflow.net/questions/294274

On a topological group, use Borel probability measures and the setwise convolution formula
obtained by integrating the left translates of the second measure against the first.
The translate kernel is required to be measurable almost everywhere for this integral.
This formulation uses the Borel sigma algebra of the group without a separability assumption
on its topology or an identification of product Borel and product sigma algebras.
Convolution roots have positive integer order. A semigroup is indexed by the nonnegative
reals, and continuity in the follow-up question refers to the weak topology on probabilities.
The first conjunct is the question about arbitrary semigroups. The second is the conditional
follow-up about continuous semigroups.
-/

namespace OMA.S_mo_294274

open MeasureTheory
open scoped NNReal

/-- Setwise convolution of Borel probability measures. -/
def Convolves {G : Type*} [Group G] [MeasurableSpace G]
    (μ ν ρ : ProbabilityMeasure G) : Prop :=
  AEMeasurable (fun x : G ↦ (ν : Measure G).map (x * ·)) (μ : Measure G) ∧
    (μ : Measure G).bind (fun x : G ↦ (ν : Measure G).map (x * ·)) = (ρ : Measure G)

/-- The predicate that `μ` is the specified convolution power of `ν`. -/
def IsPower {G : Type*} [Group G] [MeasurableSpace G] (ν : ProbabilityMeasure G) :
    ℕ → ProbabilityMeasure G → Prop
  | 0, μ => (μ : Measure G) = Measure.dirac 1
  | n + 1, μ => ∃ ρ, IsPower ν n ρ ∧ Convolves ρ ν μ

/-- All positive integer convolution roots exist. -/
def InfinitelyDivisible {G : Type*} [Group G] [MeasurableSpace G]
    (μ : ProbabilityMeasure G) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ν, IsPower ν n μ

/-- The measure and all its positive integer convolution roots are infinitely divisible. -/
def SID {G : Type*} [Group G] [MeasurableSpace G] (μ : ProbabilityMeasure G) : Prop :=
  InfinitelyDivisible μ ∧
    ∀ n : ℕ, 0 < n → ∀ ν, IsPower ν n μ → InfinitelyDivisible ν

/-- An embedding into a real-time convolution semigroup, with optional weak continuity. -/
def Embeddable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (requireContinuous : Bool) (μ : ProbabilityMeasure G) : Prop :=
  ∃ F : ℝ≥0 → ProbabilityMeasure G,
    F 1 = μ ∧ (∀ s t, Convolves (F s) (F t) (F (s + t))) ∧
    (requireContinuous = true → Continuous F)

/-- The measure is infinitely divisible and every convolution root has an embedding. -/
def SSID {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (requireContinuous : Bool) (μ : ProbabilityMeasure G) : Prop :=
  InfinitelyDivisible μ ∧
    ∀ n : ℕ, 0 < n → ∀ ν, IsPower ν n μ → Embeddable requireContinuous ν

/-- The universal implication with the indicated continuity requirement. -/
def SIDImpliesSSID (requireContinuous : Bool) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G], ∀ μ : ProbabilityMeasure G,
      SID μ → SSID requireContinuous μ

theorem main :
    SIDImpliesSSID false ∧ (SIDImpliesSSID false → SIDImpliesSSID true) := by sorry

end OMA.S_mo_294274
