import OMAStatements.S_oeis_a136162

-- Problem: A136162: List of prime quadruplets {p, p+2, p+6, p+8}.
-- Upstream: formal-conjectures statements/oeis-a136162.lean:0 (declaration OMA.S_oeis_a136162.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: a prime divisible by 3 is 3. For twin primes q, q+2 with q > 3 we have q = 3t+2, so
-- Q-2 = q*(q+2)-2 = 3*(3t^2+6t+2) > 3 is not prime. For Q = q*r with q < r primes and 3 not
-- dividing Q we have Q >= 10, and one of Q-4, Q-2 is a multiple of 3 larger than 3. If 3 divides
-- Q then q = 3, or r = 3 and q = 2, where Q-2 = 4. For q = 3 the next prime is 5, Q = 15.

open OMA.S_oeis_a136162 in
theorem OMA.solution : type_of% @OMA.S_oeis_a136162.main := by
  have h3 : ∀ n, n.Prime → 3 ∣ n → n = 3 := fun n hn h =>
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hn).1 h).symm
  have p2 : ∀ q r : ℕ, q.Prime → r.Prime → q < r → (∀ m : ℕ, q < m → m < r → ¬ m.Prime) →
      (IsPrimeQuad (q * r - 4) ↔ q = 3) := by
    intro q r hq hr hqr hgap
    have hq2 := hq.two_le
    constructor
    · rintro ⟨h1, h2, -, -⟩
      by_contra hne
      by_cases h : 3 ∣ q * r
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
        · exact hne (h3 q hq h)
        · obtain rfl := h3 r hr h
          obtain rfl : q = 2 := by omega
          norm_num at h2
      · have : r ≠ 4 := by rintro rfl; norm_num at hr
        have : r ≠ 3 := by rintro rfl; exact h (dvd_mul_left 3 q)
        have : 2 * 5 ≤ q * r := Nat.mul_le_mul hq2 (by omega)
        rcases (show 3 ∣ q * r - 4 ∨ 3 ∣ q * r - 4 + 2 by omega) with k | k
        · have := h3 _ h1 k; omega
        · have := h3 _ h2 k; omega
    · rintro rfl
      obtain rfl : r = 5 := by
        by_contra hne
        have : r ≠ 4 := by rintro rfl; norm_num at hr
        exact hgap 5 (by norm_num) (by omega) (by norm_num)
      norm_num [IsPrimeQuad]
  refine ⟨fun q hq hq2 => p2 q _ hq hq2 (by omega) fun m h1 h2 hm => ?_, p2⟩
  obtain rfl : m = q + 1 := by omega
  rcases hq.eq_two_or_odd' with rfl | ho
  · norm_num at hq2
  · have := (Nat.Prime.even_iff hm).1 ho.add_one; have := hq.two_le; omega
