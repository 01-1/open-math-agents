import OMAStatements.S_oeis_a010051

open OMA.S_oeis_a010051

namespace OMA.P_oeis_a010051

private lemma H_mod_self (m : ℕ) : H (m + 1) % (m + 1) = m.factorial % (m + 1) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have htop : (m + 1).factorial / (m + 1) = m.factorial := by
    rw [Nat.factorial_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos m)]
  have hdvd : m + 1 ∣ ∑ k ∈ Finset.Icc 1 m, (m + 1).factorial / k := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkd : k ∣ m.factorial := Nat.dvd_factorial hk.1 hk.2
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ hkd]
    exact dvd_mul_right (m + 1) _
  rcases hdvd with ⟨q, hq⟩
  rw [htop, hq, Nat.mul_add_mod]

private lemma H_succ_mod_self (m : ℕ) : H (m + 2) % (m + 1) = m.factorial % (m + 1) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have htop2 : (m + 2).factorial / (m + 2) = (m + 1) * m.factorial := by
    rw [Nat.factorial_succ (m + 1), Nat.mul_div_cancel_left _ (Nat.succ_pos (m + 1)),
      Nat.factorial_succ]
  have htop1 : (m + 2).factorial / (m + 1) = (m + 2) * m.factorial := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      show (m + 2) * ((m + 1) * m.factorial) = (m + 1) * ((m + 2) * m.factorial) by ring,
      Nat.mul_div_cancel_left _ (Nat.succ_pos m)]
  have hdvd : m + 1 ∣ ∑ k ∈ Finset.Icc 1 m, (m + 2).factorial / k := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkd : k ∣ m.factorial := Nat.dvd_factorial hk.1 hk.2
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      show (m + 2) * ((m + 1) * m.factorial) = ((m + 2) * (m + 1)) * m.factorial by ring,
      Nat.mul_div_assoc _ hkd]
    exact dvd_mul_of_dvd_left (dvd_mul_left (m + 1) (m + 2)) _
  rcases hdvd with ⟨q, hq⟩
  rw [hq, htop1, htop2]
  have hrew : (m + 1) * q + (m + 2) * m.factorial + (m + 1) * m.factorial =
      (m + 1) * (q + m.factorial + m.factorial) + m.factorial := by ring
  rw [hrew, Nat.mul_add_mod]

end OMA.P_oeis_a010051

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.mul_mod, OMA.P_oeis_a010051.H_mod_self, OMA.P_oeis_a010051.H_succ_mod_self,
    ← Nat.mul_mod]
  unfold a
  by_cases hp : (m + 1).Prime
  · rw [if_pos hp]
    haveI : Fact (m + 1).Prime := ⟨hp⟩
    have hw : ((m.factorial : ℕ) : ZMod (m + 1)) = -1 := by
      simpa using ZMod.wilsons_lemma (m + 1)
    have hsq : (((m.factorial * m.factorial : ℕ) : ZMod (m + 1))) = ((1 : ℕ) : ZMod (m + 1)) := by
      push_cast
      rw [hw]
      ring
    have hmod : m.factorial * m.factorial ≡ 1 [MOD (m + 1)] :=
      (ZMod.natCast_eq_natCast_iff _ _ (m + 1)).mp hsq
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt hp.one_lt]
  · rw [if_neg hp]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hgt1 : 1 < m + 1 := by omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m + 1 ≠ 1)
      rcases hp_dvd with ⟨q, hq⟩
      have hp_lt : p < m + 1 := by
        have hle := Nat.le_of_dvd (Nat.succ_pos m) ⟨q, hq⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact absurd hp_prime hp
        · exact hlt
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hq
        · exact hpos
      have hq_lt : q < m + 1 := by
        have hp_ge2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hdp : p ∣ m.factorial := Nat.dvd_factorial hp_prime.pos (by omega)
      have hdq : q ∣ m.factorial := Nat.dvd_factorial hq_pos (by omega)
      have hdvd : m + 1 ∣ m.factorial * m.factorial := by
        rw [hq]
        exact mul_dvd_mul hdp hdq
      exact (Nat.mod_eq_zero_of_dvd hdvd).symm
