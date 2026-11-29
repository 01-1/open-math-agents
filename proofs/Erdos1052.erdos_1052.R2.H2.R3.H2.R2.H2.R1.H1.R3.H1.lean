import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H1
  intro p e
  constructor
  · rintro ⟨h, k, rfl⟩
    have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
    have h1 : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, h] <;> norm_num
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · rintro (h | ⟨h, k, rfl⟩)
    · have h1 : p ^ e % 3 = 1 := by rw [Nat.pow_mod, h, one_pow] <;> norm_num
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    · have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h]
      have h1 : p ^ (k + k) % 3 = 1 := by rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow] <;> norm_num
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H1.leaf
