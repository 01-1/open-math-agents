import OMAStatements.S_oeis_a135659

theorem OMA.solution : type_of% @OMA.S_oeis_a135659.main := by
  rintro m hm ⟨_ | _ | _ | n, rfl⟩ h <;> try omega
  have k (n : ℕ) : 2 ^ (n + 3) % 24 = 8 ∨ 2 ^ (n + 3) % 24 = 16 := by
    induction n <;> grind [Nat.pow_succ, Nat.mul_mod]
  have := hm.eq_one_or_self_of_dvd 3
  exact ⟨(2 ^ (n + 3) - 1) / 24, by grind [OMA.S_oeis_a135659.a]⟩
