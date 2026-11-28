import OMAStatements.S_oeis_a289175

open OMA.S_oeis_a289175

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289175.main) := by
  intro h
  have hp : W 0 = 0 := rfl
  have hc : Nat.count (fun j => W j = 0) 0 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  have hv := Nat.nth_count (p := fun j => W j = 0) hp
  rw [hc] at hv
  have ha : a 1 = 1 := by
    change Nat.nth (fun j => W j = 0) 0 + 1 = 1
    rw [hv]
  obtain ⟨m, ⟨hlo, hhi⟩, _, hb⟩ := h
  have H := hb 1 (by decide)
  rw [ha] at H
  norm_num at H <;> linarith [hlo, hhi, H.1, H.2]