import Mathlib

/-!
# Combinations of generalized Euler and Bernoulli polynomials

MathOverflow question by Eleven-Eleven, CC BY-SA 4.0.
Source: https://mathoverflow.net/questions/231719
License: https://creativecommons.org/licenses/by-sa/4.0/

The root-of-unity sum in the original exponential generating function retains exactly the powers congruent to k modulo N. After cancelling the removable factor x^k, its constant-term-one denominator is the series below. H is the original exponential-generating-function coefficient, as a polynomial in the argument. We quantify the two alternatives separately for every positive degree shift. The complex scalar can be chosen independently at each degree.
-/
open Polynomial Finset
namespace AppellCombination
noncomputable section

/-- Constant-term-one denominator after the original root-of-unity filter is applied. -/
def denom (N k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun d => if N ∣ d then (k.factorial : ℂ) /
    (((k+d).factorial : ℂ) * (N:ℂ)^d) else 0)

/-- The polynomial whose exponential generating function is exp((z−1/N)t)/denom. -/
def H (N k n : ℕ) : ℂ[X] :=
  ∑ l ∈ range (n+1), C ((n.factorial : ℂ) / l.factorial *
    PowerSeries.coeff (n-l) (denom N k)⁻¹) * (X-C (1/(N:ℂ)))^l

end
end AppellCombination

namespace OMA.S_mo_231719

open Polynomial AppellCombination

/-- Fixed coefficients and translations must work for every degree n ≥ i. -/
def combination (N i : ℕ) (K : Fin (N-1) → ℕ) : Prop :=
  ∃ (a b : Fin (N-1) → ℂ) (f : ℕ → ℂ), ∀ n ≥ i,
    H N 0 (n-i) = C (f n) *
      ∑ j, (H N (K j) n).comp (C (a j) * X + C (b j))

/-- The two literal unweighted alternatives in the source, at any positive degree shift.
The displayed Euler–Bernoulli example has explicitly signed coefficients. -/
theorem main : ∀ N : ℕ, 2 ≤ N → ∀ i : ℕ, 0 < i →
    combination N i (fun j => j.val+1) ∨
      ∃ k : Fin N, combination N i (fun _ => k.val) := by
  sorry

end OMA.S_mo_231719

