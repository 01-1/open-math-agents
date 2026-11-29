import OMAStatements.S_oeis_a077626

-- Proof idea: if 1 + 3^n = m*m then 3^n = (m-1)(m+1), so m-1 = 3^i and m+1 = 3^j. Both
-- cannot be divisible by 3 (they differ by 2), and m+1 >= 3, so m-1 = 1, m = 2 and 3^n = 3.

theorem OMA.solution : type_of% @OMA.S_oeis_a077626.main := by
  intro n hn
  constructor
  · rintro ⟨m, hm⟩
    have h3 : 3 ≤ 3 ^ n := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hm2 : 2 ≤ m := by nlinarith
    have hfac : 3 ^ n = (m - 1) * (m + 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show m - 1 ∣ 3 ^ n from ⟨m + 1, hfac⟩)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show m + 1 ∣ 3 ^ n from ⟨m - 1, by rw [hfac, Nat.mul_comm]⟩)
    rcases i with _ | i
    · rw [pow_zero] at hi
      have hm : m = 2 := by omega
      rw [hm] at hfac
      by_contra hne
      have h9 : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hfac h9
      omega
    · rcases j with _ | j
      · rw [pow_zero] at hj
        omega
      · have d1 : 3 ∣ m - 1 := by
          rw [hi, pow_succ]
          exact dvd_mul_left 3 _
        have d2 : 3 ∣ m + 1 := by
          rw [hj, pow_succ]
          exact dvd_mul_left 3 _
        omega
  · rintro rfl
    exact ⟨2, by norm_num⟩
