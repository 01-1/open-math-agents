import Mathlib

/-! # Banach Algebras and the peripheral spectrum
Source: https://mathoverflow.net/questions/105627
-/
namespace OMA.S_mo_105627

/-- The spectral idempotent for `s`, characterized by the spectral splitting on the two complementary corners. Invertibility of a corner element is tested by adding the unit of the opposite corner. -/
def IsSpectralProjection {A : Type*} [Ring A] [Algebra ℂ A] (a : A) (s : Set ℂ) (e : A) : Prop :=
  e * e = e ∧ Commute a e ∧
  (∀ z : ℂ, (¬ IsUnit (((algebraMap ℂ A z) - a) * e + (1 - e))) ↔ z ∈ spectrum ℂ a ∩ s) ∧
  (∀ z : ℂ, (¬ IsUnit (((algebraMap ℂ A z) - a) * (1 - e) + e)) ↔ z ∈ spectrum ℂ a \ s)

theorem main : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
    (a : A) (s : Finset ℂ), 0 < spectralRadius ℂ a →
    (s : Set ℂ) = {z ∈ spectrum ℂ a | (‖z‖₊ : ENNReal) = spectralRadius ℂ a} →
    ∀ (p : A) (q : ℂ → A), IsSpectralProjection a s p →
    (∀ z ∈ s, IsSpectralProjection a {z} (q z)) →
    a = a * (1 - p) + ∑ z ∈ s, z • q z := by sorry

end OMA.S_mo_105627
