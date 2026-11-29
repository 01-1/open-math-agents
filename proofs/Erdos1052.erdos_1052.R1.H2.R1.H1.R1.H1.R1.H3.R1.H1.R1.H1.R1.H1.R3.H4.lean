import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3

namespace OMA.P_Erdos1052_lte3
theorem lte3 : ∀ a : ℕ, padicValNat 3 (2^a+1) ≤ padicValNat 3 a + 1 := by
  intro a
  rcases Nat.even_or_odd a with ⟨k,rfl⟩ | ho
  · have h : (2^(k+k)+1)%3=2 := by
      rw [← two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    rw [padicValNat.eq_zero_of_not_dvd (by omega)]
    omega
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide : Odd 3) (by norm_num) (by norm_num) ho
    norm_num at h
    omega
end OMA.P_Erdos1052_lte3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H4 :=
  OMA.P_Erdos1052_lte3.lte3
