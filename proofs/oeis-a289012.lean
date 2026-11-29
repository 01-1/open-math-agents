import OMAStatements.S_oeis_a289012

open OMA.S_oeis_a289012

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289012.main) := by
  intro h
  have hz : W 0 = 0 := by decide
  have hn : Nat.nth (fun i => W i = 0) 0 = 0 := by
    exact Nat.nth_zero_of_zero hz
  have h₁ : a 1 = 1 := by simp [a, hn]
  have bad := (h.2 1 (by decide)).2
  rw [h₁] at bad
  norm_num at bad