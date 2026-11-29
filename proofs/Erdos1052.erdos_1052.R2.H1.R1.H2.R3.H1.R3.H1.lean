import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3.H1 := by
  intro p e
  first
  | exact (Nat.coprime_add_self_left).mpr (Nat.coprime_one_left _)
  | exact (Nat.coprime_self_add_left).mpr (Nat.coprime_one_left _)
  | simp [Nat.coprime_add_self_left]
  | simp [Nat.coprime_self_add_left]
  | (unfold Nat.Coprime; simp [Nat.gcd_comm])
