import OMAStatements.S_oeis_a289018

open OMA.S_oeis_a289018

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289018.main) := by
  rintro ⟨m, _, _, bounds⟩
  have hex : ∃ i : ℕ, W i = 1 := ⟨2, by decide⟩
  have hfirst : Nat.nth (fun i => W i = 1) 0 = 2 := by
    rw [Nat.nth_zero_of_exists hex]
    apply (Nat.find_eq_iff hex).mpr
    refine ⟨by decide, ?_⟩
    intro i hi
    interval_cases i <;> decide
  have ha : a 1 = 3 := by simp [a, hfirst]
  have bad := (bounds 1 (by decide)).2
  rw [ha] at bad
  norm_num at bad