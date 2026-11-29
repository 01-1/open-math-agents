import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

-- Pascal's rule alternates the sign modulo each prime divisor of L!, since
-- for 1 ≤ k ≤ L, the identity k * choose (n+1) k = (n+1) * choose n (k-1)
-- makes choose (n+1) k divisible by that prime.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L _ h
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hd
  suffices ∀ k ≤ L, ¬ p ∣ n.choose k from this L le_rfl
  intro k
  induction k with
  | zero => simp [hp.not_dvd_one]
  | succ k ih =>
    intro hk hbad
    apply ih (by omega)
    have hprod : p * (k + 1) ∣ n + 1 :=
      (mul_dvd_mul hd (Nat.dvd_factorial (Nat.succ_pos k) hk)).trans (by simpa [pow_two] using h)
    have hm : p ∣ (n + 1).choose (k + 1) := by
      apply (Nat.mul_dvd_mul_iff_right (Nat.succ_pos k)).mp
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hprod _
    rw [Nat.choose_succ_succ'] at hm
    exact (Nat.dvd_add_iff_left hbad).mpr hm
