import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1
-- Credit: @ProprietorIvan
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1.H3 := by
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  by_contra h
  push_neg at h
  interval_cases n <;> revert hsum <;> decide

