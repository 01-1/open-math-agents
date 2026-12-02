import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3.H2 := by
  intro n p i hip hin hmod
  have hdm := Nat.div_add_mod n p
  refine ⟨n / p, ?_⟩
  omega
