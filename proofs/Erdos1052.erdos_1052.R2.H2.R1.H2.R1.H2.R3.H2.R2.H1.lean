import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R2

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R3.H2.R2.H1`

Proves `Nat.Coprime (1 + p ^ e) (p ^ e)` for all `p, e : ℕ`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro p e
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  have h1 : Nat.gcd (1 + p ^ e) (p ^ e) ∣ p ^ e + 1 := by
    rw [add_comm]
    exact Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (1 + p ^ e) (p ^ e) ∣ p ^ e := Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right h2).mp h1
