import Mathlib

/-!
# Zeros of the binomially weighted product

Source: https://mathoverflow.net/questions/487465
Credit: @lozeio

The question asks for the zeros of a homogeneous polynomial in x, y₁, y₂.
For every real specialization of y₁ and y₂, all zeros in x are real.
Nonnegative parameters give nonpositive zeros. The statement concerns all
exponents, including zero, and makes no assertion about irreducibility over ℚ.
-/
namespace OMA.S_mo_487465

/-- The exact double sum in the source, evaluated at the indicated arguments. -/
def value {R : Type*} [CommSemiring R] (a b : ℕ) (x u v : R) : R :=
  ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    ((a + b).choose (i + j) : R) * (a.choose i : R) * (b.choose j : R) *
      x ^ (i + j) * u ^ (a - i) * v ^ (b - j)

theorem main : ∀ (a b : ℕ) (u v : ℝ) (z : ℂ),
    value a b z (u : ℂ) (v : ℂ) = 0 →
      z.im = 0 ∧ (0 ≤ u → 0 ≤ v → z.re ≤ 0) := by
  sorry

end OMA.S_mo_487465
