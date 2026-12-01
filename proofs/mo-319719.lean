import OMAStatements.S_mo_319719

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  let f (n : ℕ) : ℚ := ((n : ℚ) + 1) * harmonic n
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hnon : 0 ≤ harmonic n := by
      by_cases h : n = 0
      · simp [h]
      · exact (harmonic_pos h).le
    have hinc : harmonic n < harmonic (n + 1) := by
      rw [harmonic_succ]
      exact lt_add_of_pos_right _ (by positivity)
    change ((n : ℚ) + 1) * harmonic n < (((n + 1 : ℕ) : ℚ) + 1) * harmonic (n + 1)
    exact (mul_le_mul_of_nonneg_right (by push_cast; linarith) hnon).trans_lt
      (mul_lt_mul_of_pos_left hinc (by positivity))
  refine ⟨hmono, fun c n m hn hm => hmono.injective ?_⟩
  have hc (k : ℕ) (h : harmonic k = c / ((k : ℚ) + 1)) : f k = c := by
    simpa only [f, mul_comm (harmonic k)] using (eq_div_iff (by positivity : (k : ℚ) + 1 ≠ 0)).mp h
  exact (hc n hn).trans (hc m hm).symm
