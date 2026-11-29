import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1
-- Credit: @Lexovian

private lemma pow_mod_four_of_one (x k : ℕ) (hx : x % 4 = 1) : x ^ k % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1.H2 := by
  intro p e hp hp2 hcase
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hmod1 : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, hk⟩ | h4
    · have hsq : (p ^ 2) % 4 = 1 := by
        have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h13 with h | h <;> rw [pow_two, Nat.mul_mod, h]
      rw [hk, ← two_mul, pow_mul]
      exact pow_mod_four_of_one _ _ hsq
    · exact pow_mod_four_of_one _ _ h4
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + p ^ e := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2dvd
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun hle =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr hle)
  omega
