import OMAStatements.S_oeis_a288930

open OMA.S_oeis_a288930

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288930.main) := by
  intro h
  have hp : W 2 = 0 := rfl
  have hc : Nat.count (fun i => W i = 0) 2 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  have hv := Nat.nth_count (p := fun i => W i = 0) hp
  rw [hc] at hv
  have ha : a 2 = 3 := by
    change Nat.nth (fun i => W i = 0) 1 + 1 = 3
    rw [hv]
  have H := (h.2 2 (by decide)).2
  rw [ha] at H
  norm_num at H