import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1
-- Credit: @josephcsoti

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 := by
  intro n hn hsq
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨r, hr, hdvd⟩ := hsq
  have hdiv : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hrn : r * r ∣ n := hdvd.trans (Nat.div_dvd_of_dvd hdiv)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ n / 2 ^ padicValNat 2 n := (dvd_mul_right 2 2).trans hdvd
    have h3 : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      rw [pow_succ]
      exact Nat.mul_dvd_of_dvd_div hdiv h2
    exact pow_succ_padicValNat_not_dvd hn0 h3
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, (dvd_mul_right r r).trans hrn, hn0⟩, hr2, ?_⟩
  rw [← pow_two] at hrn
  exact (hr.pow_dvd_iff_le_factorization hn0).mp hrn
