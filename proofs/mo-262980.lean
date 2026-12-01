import OMAStatements.S_mo_262980

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  let lo : ℝ := if 0 ≤ a * (-1) + b then 1 else 0
  let hi : ℝ := if 0 ≤ a * 1 + b then 1 else 0
  refine ⟨(hi - lo) / 2, (hi + lo) / 2, ?_⟩
  rintro x (rfl | rfl)
  · change (hi - lo) / 2 * (-1) + (hi + lo) / 2 = lo
    ring
  · change (hi - lo) / 2 * 1 + (hi + lo) / 2 = hi
    ring
