import OMAStatements.S_mo_385098

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  constructor
  · intro z hz
    have hn : 1 + z ≠ 0 := by
      intro hh
      have hneg : z = -1 := by linear_combination hh
      simp [hneg] at hz
    exact pow_pos (norm_pos_iff.mpr hn) _
  · intro ε hε
    let δ := min (ε / 2) (1 / 2)
    have hpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hle : δ ≤ (1 : ℝ) / 2 := min_le_right _ _
    have hlt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨((δ - 1 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    · rw [show 1 + ((δ - 1 : ℝ) : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact (show δ^2 ≤ δ by nlinarith).trans_lt hlt
