import OMAStatements.S_mo_242304

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M hrow hcol
  exact ⟨by simpa using Fintype.card_le_of_injective M hrow,
    by simpa using Fintype.card_le_of_injective (fun j i => M i j) hcol⟩
