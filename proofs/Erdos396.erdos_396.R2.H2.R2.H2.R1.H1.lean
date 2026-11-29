import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1
-- Credit: @weed1231
-- Induction on k: n.descFactorial (k + 1) = (n - k) * n.descFactorial k, and a prime dividing
-- a product divides one of the two factors.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H1 := by
  intro n k p hp
  induction k with
  | zero =>
    intro h
    refine ⟨0, le_refl 0, ?_⟩
    simpa using h
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · exact ⟨k + 1, le_refl _, h'⟩
    · obtain ⟨i, hi, hpi⟩ := ih h'
      exact ⟨i, Nat.le_succ_of_le hi, hpi⟩
