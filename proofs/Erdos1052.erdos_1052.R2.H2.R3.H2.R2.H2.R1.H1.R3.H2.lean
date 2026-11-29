import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H2
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply, Finset.card_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · obtain ⟨h3, k, hk⟩ := h
    have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h3]
    have h1 : p ^ e p % 3 = 2 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, h3] <;> norm_num
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity)
      (Nat.dvd_of_mod_eq_zero (by omega))
  · exact Nat.zero_le _

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H2 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H2.leaf
