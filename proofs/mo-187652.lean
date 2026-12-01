import OMAStatements.S_mo_187652

theorem OMA.solution : type_of% @OMA.S_mo_187652.main := by
  classical
  intro n m _ _ f _
  constructor
  · rintro ⟨g, _, hg⟩ x hx
    by_contra! h
    apply hg x hx
    simp [map_sum, map_mul, h]
  · intro h
    refine ⟨f, fun _ => le_rfl, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := h x hx
    rw [map_sum]
    apply ne_of_gt
    apply Finset.sum_pos'
    · intro j _
      rw [map_mul, ← sq]
      exact sq_nonneg _
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [map_mul, ← sq]
      exact sq_pos_of_ne_zero hi
