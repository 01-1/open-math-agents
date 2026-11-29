import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R2.H1: p ^ k divides 1 + q ^ r iff the order of q mod p ^ k divides 2 r but not r (square roots of 1 mod p ^ k are 1 and -1)

namespace OMA.P_Erdos1052_ordpk

theorem step : ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
    (p ^ k ∣ 1 + q ^ r ↔
      orderOf (q : ZMod (p ^ k)) ≠ 0 ∧
      orderOf (q : ZMod (p ^ k)) ∣ 2 * r ∧
      ¬ orderOf (q : ZMod (p ^ k)) ∣ r) := by
  intro p k q r hp hp2 hk
  have hp2' : 2 ≤ p := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hp4 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have h2 : ¬ p ^ k ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hne : (-1 : ZMod (p ^ k)) ≠ 1 := by
    intro h
    apply h2
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination -h
  have hcast : ((q : ZMod (p ^ k)) ^ r = -1) ↔ p ^ k ∣ 1 + q ^ r := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      linear_combination h
  rw [← hcast]
  constructor
  · intro h
    have h1 : (q : ZMod (p ^ k)) ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, h]
      norm_num
    have he : r ≠ 0 := by
      rintro rfl
      rw [pow_zero] at h
      exact hne h.symm
    have hd := orderOf_dvd_of_pow_eq_one h1
    refine ⟨?_, hd, ?_⟩
    · intro h0
      rw [h0] at hd
      have := zero_dvd_iff.mp hd
      omega
    · intro hd'
      have h3 := orderOf_dvd_iff_pow_eq_one.mp hd'
      rw [h] at h3
      exact hne h3
  · rintro ⟨_, hd, hnd⟩
    have h1 : (q : ZMod (p ^ k)) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hn1 : (q : ZMod (p ^ k)) ^ r ≠ 1 := fun h => hnd (orderOf_dvd_iff_pow_eq_one.mpr h)
    obtain ⟨N, hN⟩ : ∃ N, N = q ^ r := ⟨_, rfl⟩
    have hx : (q : ZMod (p ^ k)) ^ r = (N : ZMod (p ^ k)) := by rw [hN, Nat.cast_pow]
    rw [hx] at hn1 ⊢
    have hsq : (N : ZMod (p ^ k)) ^ 2 = 1 := by
      rw [← hx, ← pow_mul, mul_comm]
      exact h1
    haveI : Fact (1 < p ^ k) := ⟨by omega⟩
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0] at hsq
      simp at hsq
    · have hdvd : p ^ k ∣ (N - 1) * (N + 1) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hpos]
        push_cast
        linear_combination hsq
      by_cases hpd : p ∣ N - 1
      · have hnp : ¬ p ∣ N + 1 := by
          intro h
          have h3 : p ∣ (N + 1) - (N - 1) := Nat.dvd_sub h hpd
          have h4 : (N + 1) - (N - 1) = 2 := by omega
          rw [h4] at h3
          have := Nat.le_of_dvd (by norm_num) h3
          omega
        have hc : Nat.Coprime (p ^ k) (N + 1) :=
          Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hnp)
        have h5 : p ^ k ∣ N - 1 := hc.dvd_of_dvd_mul_right hdvd
        exfalso
        apply hn1
        have h6 := (ZMod.natCast_eq_zero_iff (N - 1) (p ^ k)).mpr h5
        rw [Nat.cast_sub hpos] at h6
        push_cast at h6
        linear_combination h6
      · have hc : Nat.Coprime (p ^ k) (N - 1) :=
          Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)
        have h5 : p ^ k ∣ N + 1 := hc.dvd_of_dvd_mul_left hdvd
        have h6 := (ZMod.natCast_eq_zero_iff (N + 1) (p ^ k)).mpr h5
        push_cast at h6
        linear_combination h6

end OMA.P_Erdos1052_ordpk

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H1 :=
  OMA.P_Erdos1052_ordpk.step
