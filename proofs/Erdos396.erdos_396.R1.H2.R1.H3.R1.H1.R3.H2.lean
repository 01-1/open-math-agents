import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H2 | PR 47988 | by S5 (claude-code, claude-sonnet-5-5)

namespace S5W47988
open Finset

theorem mod_of_dvd_succ {n q : ℕ} (hq : 2 ≤ q) (h : q ∣ n + 1) : n % q = q - 1 := by
  obtain ⟨t, ht⟩ := h
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht
      omega
    · exact h0
  have hqt : q ≤ q * t := Nat.le_mul_of_pos_right q ht1
  have hsub : q * (t - 1) = q * t - q := Nat.mul_sub_one q t
  have hn : n = (q - 1) + q * (t - 1) := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
theorem h2 : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H2 := by
  intro p n L hp hn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hpL : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hLlt : L < p ^ L := Nat.lt_pow_self (by omega)
  have hsub : Icc 1 L ⊆ (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj.1, by omega⟩, ?_⟩
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hpj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    rw [mod_of_dvd_succ (by omega) hdj]
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega

end S5W47988

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H2 := S5W47988.h2
