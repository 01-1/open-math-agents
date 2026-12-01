import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R3
-- Credit: @ProprietorIvan
-- H1 := ∀ n p : ℕ, p ≤ Nat.sqrt (2 * n) → p ^ 2 ≤ 2 * n

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3.H1 := by
  intro n p h
  calc p ^ 2 ≤ Nat.sqrt (2 * n) ^ 2 := Nat.pow_le_pow_left h 2
    _ ≤ 2 * n := Nat.sqrt_le' (2 * n)

