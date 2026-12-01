import OMAStatements.S_mo_372353

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  apply Finset.sum_neg _ (show (Finset.range n).Nonempty from ⟨0, Finset.mem_range.mpr hn⟩)
  intro j _
  have hj : 0 ≤ (j : ℝ) := by positivity
  apply sub_neg.mpr
  apply Real.exp_lt_exp.mpr
  nlinarith
