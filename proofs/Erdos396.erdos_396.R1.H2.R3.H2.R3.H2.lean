import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3
import Mathlib

/-!
# Kummer Prefix Carry and Legendre Sum Bounds on `Finset.Icc 1 (Nat.log p (2 * n))`
-/

-- Credit: @DPS0340

namespace Scratch396R1H2R2H2H1

open Finset

theorem h1_prefix_icc :
    ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
      L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  intro p n L hp hn hdvd
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact Nat.zero_le _
  have hp1 : 1 < p := hp.one_lt
  have hp2 : 2 ≤ p := hp.two_le
  have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hpL_le2n : p ^ L ≤ 2 * n := by omega
  have hL_log : L ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp1 hpL_le2n
  have hsub : Icc 1 L ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjL : j ≤ L := hj.2
    have hj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
    obtain ⟨q, hq⟩ := hj_dvd
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
      have hq' : p ^ j * q = p ^ j + p ^ j * (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpj_ge2 : 2 ≤ p ^ j :=
      le_trans hp2 (le_trans (by simp) (Nat.pow_le_pow_right hp.pos hj1))
    rw [mem_filter, mem_Icc]
    refine ⟨⟨hj1, le_trans hjL hL_log⟩, ?_⟩
    rw [hmod]
    omega
  calc
    L = (Icc 1 L).card := by rw [Nat.card_Icc]; omega
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_le_card hsub

theorem h1_legendre_icc :
    ∀ p n : ℕ, p.Prime →
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hdiv := Nat.div_add_mod n (p ^ j)
  have hmod_lt : n % p ^ j < p ^ j := Nat.mod_lt n hpj_pos
  split_ifs with hcarry
  · have h2n_lt : 2 * n < p ^ j * (2 * (n / p ^ j) + 2) := by
      calc
        2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdiv]
        _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
        _ < p ^ j * (2 * (n / p ^ j)) + 2 * p ^ j := by omega
        _ = p ^ j * (2 * (n / p ^ j) + 2) := by ring
    have hq_lt : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 :=
      Nat.div_lt_of_lt_mul h2n_lt
    omega
  · have h2n_lt : 2 * n < p ^ j * (2 * (n / p ^ j) + 1) := by
      calc
        2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdiv]
        _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
        _ < p ^ j * (2 * (n / p ^ j)) + p ^ j := by omega
        _ = p ^ j * (2 * (n / p ^ j) + 1) := by ring
    have hq_lt : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 :=
      Nat.div_lt_of_lt_mul h2n_lt
    omega

end Scratch396R1H2R2H2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H2 := Scratch396R1H2R2H2H1.h1_legendre_icc
