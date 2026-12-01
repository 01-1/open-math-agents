import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R3

/-!
# Bounding a number by its integer square root

If `p` is at most `Nat.sqrt x` then `p ^ 2 ≤ x`, the defining property of the integer
square root.
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R3.H1 := by
  intro p x h
  exact Nat.le_sqrt'.mp h
