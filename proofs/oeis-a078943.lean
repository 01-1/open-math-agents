import OMAStatements.S_oeis_a078943

theorem OMA.solution : type_of% @OMA.S_oeis_a078943.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [OMA.S_oeis_a078943.a, Nat.add_sub_cancel, OMA.S_oeis_a078943.L, List.headD_cons]
  split_ifs with h
  · right; omega
  · left; rfl
