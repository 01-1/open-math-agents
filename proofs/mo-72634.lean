import OMAStatements.S_mo_72634

namespace OMA.X_mo_72634

theorem smooth_pow {n : ℕ} (h : OMA.S_mo_72634.IsSmooth 2 n) : ∃ j, n = 2 ^ j := by
  obtain ⟨hn, hs⟩ := h
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro d hd hdn
  have := hs d hd hdn
  have := hd.two_le
  omega

end OMA.X_mo_72634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  intro h
  obtain ⟨m, h1, h2, P, n, hm, hs, hP⟩ := h 2324 (by norm_num)
  have hc : Nat.clog 2 2324 ≤ 12 := Nat.clog_le_of_le_pow (by norm_num)
  obtain ⟨k, hn⟩ := OMA.X_mo_72634.smooth_pow hs
  rw [hn] at hm
  have hP0 : 0 < P := by
    rcases hP with rfl | ⟨hp, _⟩
    · norm_num
    · exact hp.pos
  have hk : k < 12 := by
    by_contra hk
    have : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ k ≤ P * 2 ^ k := Nat.le_mul_of_pos_left _ hP0
    omega
  have hPv : P = m / 2 ^ k := by
    rw [hm, Nat.mul_div_cancel _ (by positivity)]
  have hlo : 2312 ≤ m := by omega
  clear hn hs h1
  rcases hP with rfl | ⟨hp, hp2⟩
  · interval_cases k <;> omega
  · interval_cases k <;> interval_cases m <;> first | omega | norm_num [hPv] at hp
