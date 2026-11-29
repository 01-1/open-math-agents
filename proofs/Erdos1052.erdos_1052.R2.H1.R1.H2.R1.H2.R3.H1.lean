import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3.H1 := by
  intro p e
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left (1 + p ^ e) (p ^ e)
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right (1 + p ^ e) (p ^ e)
  refine ⟨a - b, ?_⟩
  rw [Nat.mul_sub]
  omega
