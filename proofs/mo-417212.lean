import OMAStatements.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩ h
    omega
  · intro h
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, 0, by omega⟩
    · have : 1 ≤ k := by omega
      exact ⟨k - 1, 1, by omega⟩
