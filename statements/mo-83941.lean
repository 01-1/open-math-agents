import Mathlib
/-! # Green's formula for a Markov process
https://mathoverflow.net/questions/83941

The interior correction pairs an antisymmetric observable with the directed edge law.
-/
open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_83941
theorem main : ∀ {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
 (π : Measure X) [IsProbabilityMeasure π] (P : Kernel X X) [IsMarkovKernel P]
 (A : Set X) (_ : MeasurableSet A) (f g : X → ℝ) (_ : Measurable f) (_ : Measurable g),
 let μ := (π.restrict A).compProd P
 let D := {p : X × X | p.2 ∈ A}
 let d := fun p : X × X => f p.2 - f p.1
 let u := fun p : X × X => d p * g p.1
 let v := fun p : X × X => d p * g p.2
 Integrable u μ → IntegrableOn v D μ →
 (∫ x in A, (∫ y, (f y - f x) ∂P x) * g x ∂π) =
 -(1/2 : ℝ) * (∫ p in D, d p * (g p.2 - g p.1) ∂μ) +
 (1/2 : ℝ) * (∫ p in D, d p * (g p.1 + g p.2) ∂μ) + ∫ p in Dᶜ, u p ∂μ := by sorry
end OMA.S_mo_83941
