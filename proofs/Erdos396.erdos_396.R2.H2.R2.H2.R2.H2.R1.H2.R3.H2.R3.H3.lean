import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R3
-- Credit: @ProprietorIvan
-- H3 := ∀ p m r : ℕ, p.Prime → p ≤ 2 * ((m / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 := by
  intro p m r _ h
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ r) h
  nlinarith [Nat.zero_le (m % p ^ r)]

