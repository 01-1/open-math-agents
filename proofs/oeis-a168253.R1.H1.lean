import OMAReductions.R_oeis_a168253_R1

-- Credit: @lozeio

theorem OMA.solution : OMA.R_oeis_a168253_R1.H1 := by
  change OMA.S_oeis_a168253.good 1 5
  refine ⟨Nat.prime_five, by decide, ?_⟩
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [hc]
  norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_three_eq_seven]
