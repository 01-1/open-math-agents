import OMAStatements.S_mo_513971

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  refine ⟨by decide +kernel, ?_⟩
  exact ⟨![![false, true, false], ![true, false, true], ![true, true, false]], by decide +kernel⟩
