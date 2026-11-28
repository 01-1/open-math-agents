import OMAStatements.S_oeis_a135659

theorem OMA.solution : type_of% @OMA.S_oeis_a135659.main := by
  rintro _ h ⟨_ | _ | _ | n, rfl⟩ g <;> try omega
  have := h.eq_one_or_self_of_dvd 3
  have : Nat.Prime 3 := by decide
  use 2 ^ (n+3) / 24
  grind [pow_add, Nat.Prime.dvd_of_dvd_pow, OMA.S_oeis_a135659.a]
