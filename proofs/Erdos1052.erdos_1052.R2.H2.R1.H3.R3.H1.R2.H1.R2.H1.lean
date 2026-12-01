import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H1_R2

/-!
# Successive powers are coprime

`1 + p ^ e` and `p ^ e` are coprime: the gcd divides their difference `1`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H1_R2.H1 := by
  intro p e
  exact ((Nat.coprime_add_self_right (m := p ^ e) (n := 1)).mpr
    (Nat.coprime_one_right (p ^ e))).symm
