import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R2
-- Credit: @ProprietorIvan
-- H1 := ∀ k t p : ℕ, p.Prime → 0 < t → p ≤ k + 1 → p ^ (k + 1) ∣ t * (k + 1).factorial ^ (k + 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H1 := by
  intro k t p hp _ hle
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) (k + 1)) t

