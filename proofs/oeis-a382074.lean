import OMAStatements.S_oeis_a382074

open OMA.S_oeis_a382074 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382074.main) := by
  intro h
  classical
  have m2 : IsA065381 2 := ⟨Nat.prime_two, fun q k hq e => by
    have := hq.two_le; have := Nat.one_le_two_pow (n := k); omega⟩
  have m : IsA065381 3697 := ⟨by norm_num, fun q k hq e => by
    have : k < 12 := by
      by_contra
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 12 ≤ k by omega); omega
    obtain rfl : q = 3697 - 2 ^ k := by omega
    interval_cases k <;> norm_num at hq⟩
  have := h.2.2.1 (Nat.count IsA065381 3697 + 1) (by have := Nat.count_strict_mono m2 (by norm_num : 2 < 3697); omega)
  rw [A065381, Nat.add_sub_cancel, Nat.nth_count m, a, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  refine this (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩ : 959 ∈ _) ?_
  rw [show 2 * 3697 - 959 = 3 ^ 2 * 5 * (11 * 13) from rfl, show 959 = 7 * 137 from rfl]
  simp (disch := norm_num) only [Nat.totient_mul, Nat.totient_prime, Nat.totient_prime_pow, -Nat.reduceMul]
  norm_num
