import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2
-- Credit: @Lexovian

private lemma pow_mod_three_of_one (x k : ℕ) (hx : x % 3 = 1) : x ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

private lemma three_dvd_of_odd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, hk⟩ := he
  have hsq : (p ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  have hpe : p ^ e % 3 = 2 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, pow_mod_three_of_one _ _ hsq, hp]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2.H2 := by
  intro P e
  have hne : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hdvd1 : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Finset.mem_filter] at hp
    exact three_dvd_of_odd p (e p) hp.2.1 hp.2.2
  have hdvd2 : ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) ∣
      ∏ p ∈ P, (1 + p ^ e p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp (dvd_trans hdvd1 hdvd2)
