import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1: a power 2 ^ j with j at most 2 is at most 4

namespace OMA.P_Erdos1052_smallpow

theorem step : ∀ a : ℕ, (∃ j : ℕ, j ≤ 2 ∧ a = 2 ^ j) → a ≤ 4 := by
  rintro a ⟨j, hj, rfl⟩
  interval_cases j <;> norm_num

end OMA.P_Erdos1052_smallpow

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H1_R1.H1 :=
  OMA.P_Erdos1052_smallpow.step
