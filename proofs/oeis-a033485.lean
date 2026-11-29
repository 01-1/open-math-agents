import OMAStatements.S_oeis_a033485

open OMA.S_oeis_a033485

private theorem index_le_term (n : ℕ) : n ≤ a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [a]
    · simp [a]
    · have h₁ := ih (n + 1) (by omega)
      have h₂ := ih ((n + 2) / 2) (by omega)
      rw [a]
      omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033485.main) := by
  classical
  rintro ⟨_, B, hB⟩
  obtain ⟨j, hj⟩ := exists_nat_gt B
  have hp : j ≤ (2 : ℕ) ^ j := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpos : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  have h := hB (2 ^ j) hpos
  have hA : A (2 ^ j) = 1 := by
    unfold A
    exact if_pos ⟨j, rfl⟩
  rw [hA, div_one] at h
  have hle : (j : ℝ) ≤ (a (2 ^ j) : ℝ) :=
    by exact_mod_cast hp.trans (index_le_term (2 ^ j))
  exact (not_lt_of_ge (hle.trans h)) hj