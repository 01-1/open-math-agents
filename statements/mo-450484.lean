import Mathlib

/-!
# Property of 3-smooth numbers
Let a_1 < a_2 < ... be the 3-smooth numbers 2^i 3^j (OEIS A003586) and
[a_n]! = a_1 a_2 ... a_n. The question asks whether [a_(m+n)]! / ([a_m]! [a_n]!)
is again 3-smooth, and remarks that for 5-smooth numbers b_k the product
[b_2]! [b_15]! does not divide [b_17]!.
Formalized here: (1) the finite special case m, n >= 1, m + n <= 40 of the 3-smooth
claim (the quotient is an integer of the form 2^i 3^j), and (2) the stated 5-smooth
counterexample. The sequences are read off the smooth numbers up to 4096 (those have
exponents i <= 12 and j <= 7 (and k <= 5 for the prime 5)); the first 58 terms of the
3-smooth sequence lie in this range, so all terms used are correct.
This does not settle the general question.

Source: https://mathoverflow.net/questions/450484
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_450484

/-- 3-smooth numbers up to 4096, in increasing order (a_1 is the head, a_k = getD (k-1)). -/
def a (k : ℕ) : ℕ :=
  ((List.range 4097).filter (fun x => decide (∃ i ∈ Finset.range 13, ∃ j ∈ Finset.range 8,
      x = 2 ^ i * 3 ^ j))).getD (k - 1) 0

/-- 5-smooth numbers up to 4096, in increasing order. -/
def b (k : ℕ) : ℕ :=
  ((List.range 4097).filter (fun x => decide (∃ i ∈ Finset.range 13, ∃ j ∈ Finset.range 8,
      ∃ l ∈ Finset.range 6, x = 2 ^ i * 3 ^ j * 5 ^ l))).getD (k - 1) 0

/-- The "smooth factorial" [f n]! = f 1 * f 2 * ... * f n. -/
def sfac (f : ℕ → ℕ) (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, f k

theorem main :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m + n ≤ 40 →
      sfac a m * sfac a n ∣ sfac a (m + n) ∧
      ∃ i j : ℕ, sfac a (m + n) / (sfac a m * sfac a n) = 2 ^ i * 3 ^ j) ∧
    ¬ (sfac b 2 * sfac b 15 ∣ sfac b 17) := by sorry

end OMA.S_mo_450484
