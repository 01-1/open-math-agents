import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R3
-- Credit: @jaredwilder
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H2 := by
  intro p e hp hp2 h
  have hodd := hp.odd_of_ne_two hp2
  have hpow : p^e % 4 = 1 := by
    rcases h with ⟨k,rfl⟩ | h
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have hp' : p^2 % 4 = 1 := by
        rw [Nat.pow_mod]
        obtain ⟨j,hj⟩ := hodd
        have hh : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hh with hh | hh <;> rw [hh]
      rw [hp']; simp
    · rw [Nat.pow_mod,h]; simp
  have hmod : (1+p^e)%4=2 := by omega
  have h2 : 2 ∣ 1+p^e := by omega
  have h4 : ¬ 2^2 ∣ 1+p^e := by omega
  have hpos : 1+p^e ≠ 0 := by positivity
  have hlow := (Nat.prime_two.dvd_iff_one_le_factorization hpos).mp h2
  have hhigh := mt (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mpr h4
  omega
