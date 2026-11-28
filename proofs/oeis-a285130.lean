import OMAStatements.S_oeis_a285130

open OMA.S_oeis_a285130

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285130.main) := by
  intro h
  let P (i : ℕ) : Prop := 1 ≤ i ∧ A285128 i = 1
  letI (i : ℕ) : Decidable (P i) := by
    unfold P
    infer_instance
  have hp : P 3 := ⟨by decide, rfl⟩
  have hc : Nat.count P 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  have hv := Nat.nth_count hp
  rw [hc] at hv
  have ha : a 2 = 3 := by
    change Nat.nth P 1 = 3
    rw [hv]
  obtain ⟨m, hm1, hm2, hb⟩ := h
  have H := hb 2 (by decide)
  rw [ha] at H
  norm_num at H hm1 hm2
  linarith [hm1, hm2, H.1, H.2]