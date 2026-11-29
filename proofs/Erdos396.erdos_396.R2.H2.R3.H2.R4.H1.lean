import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4

/-! A quotient jump at scale two or higher requires the square of the base to fit. -/

-- Original proof by @jhkchan.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H1 := by
  intro n p j hp hj h
  exact (Nat.pow_le_pow_right hp hj).trans
    (Nat.le_of_not_gt fun hlarge => by simpa [Nat.div_eq_of_lt hlarge] using h)
