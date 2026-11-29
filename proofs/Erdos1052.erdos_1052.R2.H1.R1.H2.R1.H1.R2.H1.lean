import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2

/-!
Modulo-3 dichotomy for prime-power factors.
Original proof: @SulkBash. This version applies the three residue calculations
directly in their branches, removing single-use helper lemmas.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp,
      pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rintro (hp | ⟨hp, ⟨k, rfl⟩⟩)
    · simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp,
        ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
