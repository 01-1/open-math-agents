import Mathlib

/-! # Functional Taylor expansion for differential entropy
Source: https://mathoverflow.net/questions/297662 -/

open MeasureTheory
namespace OMA.S_mo_297662

def Density (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ f x) ∧ ∫ x, f x = 1

noncomputable def entropy (f : ℝ → ℝ) : ℝ := -∫ x, f x * Real.log (f x)

noncomputable def linear (f g : ℝ → ℝ) : ℝ :=
  ∫ x, (Real.log (g x) + 1) * (g x - f x)

noncomputable def remainder (a b : ℝ) : ℝ := a * (Real.log a - Real.log b) - a + b

/-- Gaussian smoothing at unit standard deviation. -/
noncomputable def smooth (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, p y * (Real.exp (-(x - y)^2 / 2) / Real.sqrt (2 * Real.pi))

/-- The one-observation kernel estimator with a uniform kernel and unit bandwidth. -/
noncomputable def boxKDE (s : ℝ) : ℝ → ℝ :=
  (Set.Icc (s - 1) (s + 1)).indicator (fun _ ↦ (1 / 2 : ℝ))

/-- The remainder is relative entropy; a lower bound on the comparison density wherever the
 densities differ gives a quadratic expansion. Gaussian smoothing alone does not even ensure
 that the displayed linear term exists for a kernel density estimator: the perturbation must
 vanish almost everywhere on the zero set of the comparison density to use its logarithm. -/
theorem main :
    (∀ f g : ℝ → ℝ, Density f → Density g →
      (∀ᵐ x ∂(volume : Measure ℝ), g x = 0 → f x = 0) →
      Integrable (fun x ↦ f x * Real.log (f x)) →
      Integrable (fun x ↦ g x * Real.log (g x)) →
      Integrable (fun x ↦ (Real.log (g x) + 1) * (g x - f x)) →
      Integrable (fun x ↦ remainder (f x) (g x)) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ remainder (f x) (g x)) ∧
      entropy g + linear f g - entropy f = ∫ x, remainder (f x) (g x)) ∧
    (∀ (f g : ℝ → ℝ) (m : ℝ), Density f → Density g → 0 < m →
      (∀ᵐ x ∂(volume : Measure ℝ), f x ≠ g x → m ≤ g x) →
      MemLp (fun x ↦ f x - g x) 2 →
      Integrable (fun x ↦ f x * Real.log (f x)) →
      Integrable (fun x ↦ g x * Real.log (g x)) →
      Integrable (fun x ↦ (Real.log (g x) + 1) * (g x - f x)) →
      |entropy f - entropy g - linear f g| ≤ (∫ x, (f x - g x)^2) / m) ∧
    (∀ (p : ℝ → ℝ) (R s : ℝ), Density p → (∀ x, x ∉ Set.Icc (-R) R → p x = 0) →
      Density (boxKDE s) ∧ (∀ x, 0 < smooth p x) ∧
      ¬ (∀ᵐ x ∂(volume : Measure ℝ), boxKDE s x = 0 → smooth p x = 0)) := by
  sorry

end OMA.S_mo_297662
