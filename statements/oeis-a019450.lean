import Mathlib

/-!
# OEIS A019450

Source: https://oeis.org/A019450
Credit: @JensFred

The source gives the generating function
x * (1 + 2*x + 3*x^2 + 3*x^3 + 2*x^4) /
  ((1-x^2)^2 * (1-x^3)^2 * (1-x^5)).
The offset is 1, so a(n) is its coefficient of x^n for n ≥ 1.
-/

namespace OMA.S_oeis_a019450

def numeratorWeight (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 3 else if j = 3 then 3 else if j = 4 then 2 else 0

def A019450Term (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 5,
    ∑ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1),
        ∑ c ∈ Finset.range (n + 1),
          if j + 1 + 2 * a + 3 * b + 5 * c = n then
            numeratorWeight j * (a + 1) * (b + 1)
          else 0

def IsA019450 (a : {n : ℕ // 1 ≤ n} → ℕ) : Prop :=
  ∀ n : {n : ℕ // 1 ≤ n}, a n = A019450Term n.1

theorem main : ∃! a : {n : ℕ // 1 ≤ n} → ℕ, IsA019450 a := by
  sorry

end OMA.S_oeis_a019450
