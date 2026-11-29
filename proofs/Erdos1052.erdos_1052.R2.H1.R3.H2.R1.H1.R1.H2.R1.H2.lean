import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1

/- Either hypothesis gives p^e ≡ 1 (mod 4), so 1+p^e = 2·odd. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hm : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h
    · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hsq : p ^ 2 % 4 = 1 := by rcases h4 with h | h <;> simp [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]; simp
    · rw [Nat.pow_mod, h]; simp
  rw [show 1 + p ^ e = 2 * (2 * (p ^ e / 4) + 1) by omega,
    Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
