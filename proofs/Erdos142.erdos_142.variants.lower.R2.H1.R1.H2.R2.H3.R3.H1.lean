import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3

/-! Splitting the interval in half twice bounds the extremal number at four times the length. -/

open OMA.R_Erdos142_erdos_142_variants_lower_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3.H1 := by
  intro k _ N
  simpa only [← Nat.mul_assoc, show (2 : ℕ) * 2 = 4 by decide] using
    (maxCard_double_le k (2 * N)).trans (Nat.mul_le_mul_left 2 (maxCard_double_le k N))
