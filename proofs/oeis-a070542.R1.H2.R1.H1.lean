import OMAReductions.R_oeis_a070542_R1_H2_R1

-- Step oeis-a070542.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a070542.R1.H2.R1
-- Credit: @luciusacarr
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 49 →     (∀ p ∈ Finset.range (2 * n + 1), ∀ q ∈ Finset.range (2 * n + 1),       ¬ (p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.choose (2 * n) n ∧         q ∣ Nat.choose (2 * n) n ∧ p + q = 2 * n)) →     n ∈ ({1, 2, 3, 4, 6, 10, 15, 26, 28, 64} : Set ℕ)

/-! Finite check: for each `n ≤ 49` outside the exceptional list, an explicit pair of distinct
primes `p + q = 2n` dividing `C(2n, n)` contradicts the hypothesis. Divisibility of the
central binomial coefficient is checked through `C(2n,n) = (2n)! / (n! n!)`. -/

namespace OMA.S70542H1

theorem cd (n p : ℕ) (h : p ∣ (2 * n).factorial / (n.factorial * n.factorial)) :
    p ∣ Nat.choose (2 * n) n := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * n - n = n by omega]
  exact h

end OMA.S70542H1

open OMA.S70542H1 in
theorem OMA.solution : OMA.R_oeis_a070542_R1_H2_R1.H1 := by
  intro n h1 h49 h
  interval_cases n
  · simp
  · simp
  · simp
  · simp
  · exact absurd (by decide +kernel) (h 3 (by simp) 7 (by simp))
  · simp
  · exact absurd (by decide +kernel) (h 3 (by simp) 11 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 13 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 13 (by simp))
  · simp
  · exact absurd (by decide +kernel) (h 3 (by simp) 19 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 17 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 19 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 23 (by simp))
  · simp
  · exact absurd (by decide +kernel) (h 3 (by simp) 29 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 31 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 31 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 31 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 37 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 37 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 41 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 43 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 43 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 47 (by simp))
  · simp
  · exact absurd (by decide +kernel) (h 7 (by simp) 47 (by simp))
  · simp
  · exact absurd (by decide +kernel) (h 5 (by simp) 53 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 53 (by simp))
  · exact absurd (by decide +kernel) (h 19 (by simp) 43 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 61 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 61 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 61 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 67 (by simp))
  · exact absurd (by decide +kernel) (h 13 (by simp) 59 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 67 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 73 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 73 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 73 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 79 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 79 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 83 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 83 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 83 (by simp))
  · exact absurd (by decide +kernel) (h 3 (by simp) 89 (by simp))
  · exact absurd (by decide +kernel) (h 5 (by simp) 89 (by simp))
  · exact absurd (by decide +kernel) (h 7 (by simp) 89 (by simp))
  · exact absurd (by decide +kernel) (h 19 (by simp) 79 (by simp))
