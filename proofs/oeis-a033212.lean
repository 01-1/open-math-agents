import OMAStatements.S_oeis_a033212

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro hmain
  have h919 : Nat.Prime 919 := by norm_num
  obtain ⟨x, y, hxy⟩ := (hmain 919 h919).2.2.1.mp (Or.inr (by norm_num))
  have hy : y < 7 := by nlinarith
  interval_cases y
  · rcases le_or_gt x 30 with h | h <;> nlinarith
  · rcases le_or_gt x 29 with h | h <;> nlinarith
  · rcases le_or_gt x 28 with h | h <;> nlinarith
  · rcases le_or_gt x 25 with h | h <;> nlinarith
  · rcases le_or_gt x 22 with h | h <;> nlinarith
  · rcases le_or_gt x 18 with h | h <;> nlinarith
  · rcases le_or_gt x 12 with h | h <;> nlinarith
