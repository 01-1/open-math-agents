import OMAStatements.S_oeis_a074976

open OMA.S_oeis_a074976 (a nthPrime)

private theorem a_four : a 4 = 1 := by
  have prime_four : nthPrime 4 = 7 := by
    change Nat.nth Nat.Prime 3 = 7
    have count_seven : Nat.count Nat.Prime 7 = 3 := by decide
    rw [← count_seven]
    exact Nat.nth_count (by decide : Nat.Prime 7)
  have prime_five : nthPrime 5 = 11 := by
    change Nat.nth Nat.Prime 4 = 11
    have count_eleven : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← count_eleven]
    exact Nat.nth_count (by decide : Nat.Prime 11)
  have lower_eleven : (3316 / 1000 : ℝ) < Real.sqrt 11 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have upper_seven : Real.sqrt 7 < (2646 / 1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have upper_eleven : Real.sqrt 11 < (4 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have lower_seven : (2 : ℝ) < Real.sqrt 7 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have gap_lower : (2 / 3 : ℝ) < Real.sqrt 11 - Real.sqrt 7 := by linarith
  have gap_upper : Real.sqrt 11 - Real.sqrt 7 < (2 : ℝ) := by linarith
  have gap_pos : 0 < Real.sqrt 11 - Real.sqrt 7 := by linarith
  unfold a
  rw [prime_four, show 4 + 1 = 5 by decide, prime_five]
  apply round_eq_iff.mpr
  norm_num only [Nat.cast_ofNat, Int.cast_one, Set.mem_Ico]
  constructor
  · apply (le_div_iff₀ gap_pos).2
    linarith
  · apply (div_lt_iff₀ gap_pos).2
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a074976.main) := by
  intro h
  have h4 := h.1 4 (by decide)
  rw [a_four] at h4
  omega
