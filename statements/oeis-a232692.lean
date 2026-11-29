import Mathlib

/-!
# A232692: Hanna's positivity conjecture for G = exp(1/G^n * Integral G^k dx)

Source: https://oeis.org/A232692
OEIS name: E.g.f. satisfies: A(x) = exp( 1/A(x)^3 * Integral A(x)^8 dx ).

Conjecture (Paul D. Hanna, in the entry):
Given G(x,n,k) = G such that G = exp( 1/G^n * Integral G^k dx ) then G(x,n,k) consists
solely of positive coefficients when k >= A047399(n) where A047399 lists numbers that are
congruent to {0,3,6} mod 8.

Reading. G is a formal power series over the rationals with G(0) = 1; Integral is the
formal antiderivative vanishing at 0 (intformal in the entry's PARI program); exp( ) is
substitution into the exponential series; 1/G^n is the multiplicative inverse of G^n.
A047399 has its OEIS offset 1, so A047399(1), A047399(2), A047399(3), ... = 0, 3, 6, 8, 11,
14, 16, ... This is the indexing used by the refuting comment of Lien-Hung Su
(Nov 25 2026) that the catalogue quotes: it gives a(430) < 0 and says this refutes the
positivity conjecture since A(x) = G(x,3,8) and 8 >= A047399(3) = 6.
The claim is stated for every n >= 1, every k >= A047399(n) and every power series G
satisfying the equation (the equation determines the coefficients of G one by one).
Consisting solely of positive coefficients means: the coefficient of x^m in G is
positive for every m >= 0.

Status: refuted in the source (Su: coefficient 430 of G(x,3,8) is negative). With this
indexing the case n = 3, k = 6 already fails at x^4:
G(x,3,6) = 1 + x + x^2/2 + 5x^3/3 - 17x^4/24 + ...; the entry itself also remarks that
G(x,3,7) has negative coefficients.
-/

namespace OMA.S_oeis_a232692

open PowerSeries

/-- A047399(i), offset 1: the i-th natural number congruent to 0, 3 or 6 mod 8, so
A047399(1), A047399(2), A047399(3), ... = 0, 3, 6, 8, 11, 14, 16, ... -/
noncomputable def A047399 (i : ℕ) : ℕ :=
  Nat.nth (fun m => m % 8 = 0 ∨ m % 8 = 3 ∨ m % 8 = 6) (i - 1)

/-- Formal integral from 0 (Integral F dx): constant term 0, and the coefficient of
x^m is (coefficient of x^(m-1) in F)/m for m >= 1. -/
noncomputable def integral (F : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun m => if m = 0 then 0 else coeff (m - 1) F / m

/-- G(0) = 1 and G = exp( 1/G^n * Integral G^k dx ). -/
def SatisfiesEq (n k : ℕ) (G : PowerSeries ℚ) : Prop :=
  constantCoeff G = 1 ∧ G = (exp ℚ).subst ((G ^ n)⁻¹ * integral (G ^ k))

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, A047399 n ≤ k →
    ∀ G : PowerSeries ℚ, SatisfiesEq n k G → ∀ m : ℕ, 0 < coeff m G := by
  sorry

end OMA.S_oeis_a232692
