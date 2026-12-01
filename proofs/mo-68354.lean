import OMAStatements.S_mo_68354

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro u v w
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    exact ⟨sq_nonneg a, mul_nonneg ha hb, sq_nonneg b, by ring⟩
  · rintro ⟨hu, hv, hw, he⟩
    by_cases huz : u = 0
    · subst u
      have hvz : v = 0 := by nlinarith
      exact ⟨0, Real.sqrt w, le_rfl, Real.sqrt_nonneg _, by norm_num,
        by simp [hvz], Real.sq_sqrt hw⟩
    · have hp : 0 < Real.sqrt u := Real.sqrt_pos.2 (lt_of_le_of_ne hu (Ne.symm huz))
      refine ⟨Real.sqrt u, v / Real.sqrt u, hp.le, div_nonneg hv hp.le,
        Real.sq_sqrt hu, by field_simp, ?_⟩
      rw [div_pow, Real.sq_sqrt hu, div_eq_iff huz, he, mul_comm]
