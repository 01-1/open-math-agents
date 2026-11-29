import OMAStatements.S_oeis_a288225

open OMA.S_oeis_a288225

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288225.main) := by
  intro h
  have hp : W 1 = 1 := rfl
  have hc : Nat.count (fun j => W j = 1) 1 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  have hv := Nat.nth_count (p := fun j => W j = 1) hp
  rw [hc] at hv
  have ha : a 1 = 2 := by
    change Nat.nth (fun j => W j = 1) 0 + 1 = 2
    rw [hv]
  obtain ⟨m, ⟨hlo, hhi⟩, _, hb⟩ := h
  have H := hb 1 (by decide)
  rw [ha] at H
  norm_num at H hlo hhi
  linarith [hlo, hhi, H.1, H.2]