import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R3.H4: v3(2^a+1) <= v3(a)+1: for even a the number is 2 mod 3; for odd a lifting the exponent gives v3(2^a+1) = v3(3) + v3(a).

namespace OMA.P_Erdos1052_lte3

theorem lte3 : ∀ a : ℕ, padicValNat 3 (2^a+1) ≤ padicValNat 3 a + 1 := by
  intro a
  rcases Nat.even_or_odd a with he | ho
  · have h : ¬ 3 ∣ 2^a+1 := by
      obtain ⟨k, rfl⟩ := he
      have h2 : (2^(k+k)+1) % 3 = 2 := by
        rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      omega
    rw [padicValNat.eq_zero_of_not_dvd h]
    omega
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide : Odd 3)
      (by norm_num : 3 ∣ 2 + 1) (by norm_num : ¬ 3 ∣ 2) ho
    rw [one_pow] at h
    rw [h]
    have h3 : padicValNat 3 (2 + 1) = 1 := by
      norm_num
    omega

end OMA.P_Erdos1052_lte3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H4 :=
  OMA.P_Erdos1052_lte3.lte3
