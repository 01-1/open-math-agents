import OMAStatements.S_oeis_a286061

open OMA.S_oeis_a286061

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286061.main) := by
  intro h
  let P (i : ℕ) : Prop := W i = 1
  letI (i : ℕ) : Decidable (P i) := by
    unfold P
    infer_instance
  have hp : P 2 := rfl
  have hc : Nat.count P 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  have hv := Nat.nth_count hp
  rw [hc] at hv
  have ha : a 1 = 3 := by
    change Nat.nth P 0 + 1 = 3
    rw [hv]
  obtain ⟨m, ⟨hm1, hm2⟩, _, hb⟩ := h
  have H := hb 1 (by decide)
  rw [ha] at H
  norm_num at H hm1 hm2
  linarith [hm1, hm2, H.1, H.2]