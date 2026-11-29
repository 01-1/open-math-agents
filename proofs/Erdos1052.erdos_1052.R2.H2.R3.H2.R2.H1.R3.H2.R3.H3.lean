import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3
-- 1 + 2^a is a factor of prod (1 + p^(v_p n)) = 2n, odd and coprime to 2^a, so it divides n / 2^a.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H3 := by
  intro n ha heq
  set a := n.factorization 2 with hadef
  have hn : n ≠ 0 := by rintro rfl; simp [hadef] at ha
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hd : 1 + 2 ^ a ∣ 2 * n := heq ▸ Finset.dvd_prod_of_mem _ h2
  have hodd : Odd (1 + 2 ^ a) := by
    have : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
    exact this.one_add
  have hc2 : Nat.Coprime (1 + 2 ^ a) 2 := (Nat.coprime_two_right_iff_odd).mpr hodd
  have hdn : 1 + 2 ^ a ∣ n := hc2.dvd_of_dvd_mul_left hd
  have hsplit : n = 2 ^ a * (n / 2 ^ a) := (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm
  have hca : Nat.Coprime (1 + 2 ^ a) (2 ^ a) := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  rw [add_comm]
  rw [hsplit] at hdn
  exact hca.dvd_of_dvd_mul_left hdn
