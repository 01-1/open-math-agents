import OMAStatements.S_oeis_a158460

open OMA.S_oeis_a158460 in
theorem OMA.solution : type_of% @OMA.S_oeis_a158460.main := by
  intro k hk ⟨s, hs⟩ heq
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  simp only [prime, show i + 2 - 1 = i + 1 by omega,
    show i + 2 + 1 - 1 = i + 2 by omega, Nat.add_sub_cancel] at hs heq ⊢
  have P : ∀ j, (Nat.nth Nat.Prime j = 2 ∨ Nat.nth Nat.Prime j % 2 = 1) ∧
      (0 < Nat.nth Nat.Prime j % 5 ∨ Nat.nth Nat.Prime j = 5) ∧ 2 ≤ Nat.nth Nat.Prime j :=
    fun j => have p := Nat.prime_nth_prime j
      ⟨p.eq_two_or_odd, (Nat.eq_zero_or_pos _).elim (fun h => .inr ((p.eq_one_or_self_of_dvd 5
        (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm) .inl, p.two_le⟩
  have : s ^ 2 % 20 = 0 ∨ s ^ 2 % 20 = 1 ∨ s ^ 2 % 20 = 4 ∨ s ^ 2 % 20 = 5 ∨ s ^ 2 % 20 = 9 ∨
      s ^ 2 % 20 = 16 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt s (show 20 > 0 by norm_num)
    interval_cases s % 20 <;> simp
  have m := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) := m (by omega)
  have : Nat.nth Nat.Prime (i + 1) < Nat.nth Nat.Prime (i + 2) := m (by omega)
  have := P (i + 1)
  have := P (i + 2)
  have := P i
  have : Nat.nth Nat.Prime i % 20 = 11 := by omega
  have : Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 := by omega
  omega
