import OMAStatements.S_mo_38211

theorem OMA.solution : type_of% @OMA.S_mo_38211.main := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hk : (2 * (B + 1) ^ 2) ^ 2 + (2 * (B + 1)) ^ 2 ∈
      {n : ℕ | OMA.S_mo_38211.IsSumTwoSquares n ∧ OMA.S_mo_38211.IsSumTwoSquares (n + 1) ∧
        OMA.S_mo_38211.IsSumTwoSquares (n + 2)} := by
    refine ⟨⟨2 * (B + 1) ^ 2, 2 * (B + 1), rfl⟩, ⟨2 * (B + 1) ^ 2 + 1, 0, by ring⟩,
      ⟨2 * (B + 1) ^ 2 + 1, 1, by ring⟩⟩
  have := hB hk
  nlinarith
