import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3.H2 := by
  intro n hn hprod
  have h2n : 2 * n ≠ 0 := by omega
  have hdvd1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Finset.mem_erase] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp.2
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp.1)
    have hpow : p ^ n.factorization p % 2 = 1 := by
      rw [Nat.pow_mod, hodd, one_pow]
      all_goals norm_num
    omega
  have hdvd2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp (dvd_trans hdvd1 hdvd2)
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  omega
