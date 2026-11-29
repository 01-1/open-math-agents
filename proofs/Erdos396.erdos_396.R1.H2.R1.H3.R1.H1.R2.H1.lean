import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H1 := by
  classical
  intro p n L hp hn hdvd
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    have hdiv_j : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjL).trans hdvd
    obtain ⟨c, hc⟩ := hdiv_j
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · simp at hc
      · exact hpos
    have hpj1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hpj2 : 2 ≤ p ^ j := by
      calc 2 ≤ p ^ 1 := by simpa using hp.two_le
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have hmul : p ^ j * c = p ^ j * (c - 1) + p ^ j := by
      calc p ^ j * c = p ^ j * ((c - 1) + 1) := by rw [Nat.sub_add_cancel hc1]
        _ = p ^ j * (c - 1) + p ^ j := by ring
    have hdecomp : n = (p ^ j - 1) + p ^ j * (c - 1) := by omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hle_n1 : p ^ j ≤ n + 1 := by
      calc p ^ j = p ^ j * 1 := (mul_one _).symm
        _ ≤ p ^ j * c := Nat.mul_le_mul_left _ hc1
        _ = n + 1 := hc.symm
    have h2n : p ^ j ≤ 2 * n := by omega
    have hj_log : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt h2n
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_log⟩, by rw [hmod]; omega⟩
  calc
    L = (Finset.Icc 1 L).card := by simp [Nat.card_Icc]
    _ ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        Finset.card_le_card hsub
