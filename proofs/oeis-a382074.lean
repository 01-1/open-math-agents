import OMAStatements.S_oeis_a382074

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Disproof idea: the conjecture a(2*A065381(n)) = 0 for n > 1 fails. 3697 is a prime, and
-- 3697 - 2^k is composite for k = 0, ..., 11 (2^12 > 3697), so 3697 is a term of A065381; its
-- index is count + 1 > 1, where count (the number of terms below 3697) is positive since 2 is a
-- term. But a(2*3697) > 0: x = 959 is a solution, phi(959) + phi(6435) = 816 + 2880 = 3696 =
-- phi(7394), with 959 = 7*137, 6435 = 9*5*11*13 and 7394 = 2*3697.

open OMA.S_oeis_a382074 Nat

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382074.main) := by
  classical
  intro h
  have m : IsA065381 3697 := ⟨by norm_num, fun q k hq e => by
    have : k < 12 := by
      by_contra
      have : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain rfl : q = 3697 - 2 ^ k := by omega
    interval_cases k <;> norm_num at hq⟩
  have := h.2.2.1 (count IsA065381 3697 + 1) (by
    have := count_strict_mono (p := IsA065381) ⟨prime_two, fun q k hq e => by
      have := hq.two_le
      have : 0 < 2 ^ k := by positivity
      omega⟩ (show 2 < 3697 by norm_num)
    omega)
  rw [A065381, Nat.add_sub_cancel, nth_count m, a, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at this
  apply @this 959 (by norm_num)
  rw [show 2 * 3697 - 959 = 9 * (5 * (11 * 13)) by norm_num, show 959 = 7 * 137 by norm_num,
    totient_mul, totient_mul, totient_mul, totient_mul, totient_mul]
  all_goals norm_num [totient_prime, show φ 9 = 6 by decide]
