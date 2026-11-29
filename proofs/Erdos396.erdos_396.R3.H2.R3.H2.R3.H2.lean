import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3.H2 := by
  intro p n L hp hn hdvd
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hpow_dvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hj.2) hdvd
    have hpow_le : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hpow_dvd
    have hp2 : 2 ≤ p := hp.two_le
    have hpow_ge2 : 2 ≤ p ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have hj_lt_pow : j < p ^ j :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 j)
    refine ⟨⟨hj.1, by omega⟩, ?_⟩
    rcases hpow_dvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
        rw [← mul_add_one, Nat.sub_add_cancel hq_pos]
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at hcard
  omega
