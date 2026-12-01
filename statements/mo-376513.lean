import Mathlib

/-! # Is this statement of the Lévy–Khintchine formula ill-posed?
https://mathoverflow.net/questions/376513

The logical issue about the distinguished logarithm, independently of the
classification of infinitely divisible laws. For any condition P on the
continuous exponent (in particular, having the Lévy–Khintchine form), the
exponential formulation needs no pre-existing choice of logarithm. -/
namespace OMA.S_mo_376513
open MeasureTheory

def IsExponent (μ : Measure ℝ) (f : C(ℝ, ℂ)) : Prop :=
  f 0 = 0 ∧ ∀ t, Complex.exp (f t) = charFun μ t

theorem main :
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ((∀ t, charFun μ t ≠ 0) ↔ ∃! f, IsExponent μ f) ∧
      ∀ P : C(ℝ, ℂ) → Prop, (∃ f, IsExponent μ f ∧ P f) ↔
        (∀ t, charFun μ t ≠ 0) ∧ ∀ f, IsExponent μ f → P f) ∧
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ ∃ f, IsExponent μ f) := by sorry

end OMA.S_mo_376513
