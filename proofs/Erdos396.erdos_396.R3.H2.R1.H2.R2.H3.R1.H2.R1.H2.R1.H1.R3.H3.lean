import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R3
-- Credit: @ProprietorIvan
-- H3 := ∀ B k u : ℕ, 1 ≤ k → k + 1 ≤ B → k < B.factorial ^ (k + 1) * (u + 1) - 1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro B k u hk hB
  have h1 : 2 ≤ B.factorial := le_trans (by omega) (Nat.self_le_factorial B)
  have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 1) ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_left h1 _
  have h4 : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos u)
  omega

