import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1
import Mathlib

/-!
# Kummer Prefix Carry, Large-Prime Single-Hit Collapse, and Legendre Sum Bounds for `Erdos396.R3.H2`
-/

-- Credit: @DPS0340

namespace Scratch396R3H2H1

open Finset

theorem h1_prefix :
    ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
      L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro p n L hp hn hdvd
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact Nat.zero_le _
  have hp1 : 1 < p := hp.one_lt
  have hp2 : 2 ≤ p := hp.two_le
  have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hL_lt_pow : L < p ^ L := Nat.lt_pow_self hp1
  have hsub : Ico 1 (L + 1) ⊆
      (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Ico] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjL : j ≤ L := Nat.lt_succ_iff.mp hj.2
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
    rw [mem_filter, mem_Ico]
    refine ⟨⟨hj1, by omega⟩, ?_⟩
    rw [hmod]
    omega
  calc
    L = (Ico 1 (L + 1)).card := by simp
    _ ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card :=
      Finset.card_le_card hsub

private lemma not_dvd_other_shift {k n p i j : ℕ}
    (hkn : k < n) (hpk : k + 1 < p) (hi : i ≤ k) (hj : j ≤ k)
    (hne : j ≠ i) (hdiv : p ∣ n - i) : ¬ p ∣ n - j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hdiv
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hd : p ∣ i - j := ⟨b - a, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ j - i := ⟨a - b, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
    omega

theorem h1_single_hit :
    ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
      (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m := by
  intro k n p m hp hkn hpk hbound
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hdiv₀⟩ := hex
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi₀)
    have hsum_eq : ∑ j ∈ range (k + 1), padicValNat p (n - j) = padicValNat p (n - i₀) := by
      refine Finset.sum_eq_single i₀ ?_ (fun h => absurd hi₀ h)
      intro j hj hjne
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      exact padicValNat.eq_zero_of_not_dvd (not_dvd_other_shift hkn hpk hi₀_le hj_le hjne hdiv₀)
    rw [hsum_eq]
    exact hbound i₀ hi₀_le
  · push Not at hex
    have hzero : ∑ j ∈ range (k + 1), padicValNat p (n - j) = 0 :=
      Finset.sum_eq_zero fun j hj => padicValNat.eq_zero_of_not_dvd (hex j hj)
    rw [hzero]
    exact Nat.zero_le m

theorem h1_legendre_sum :
    ∀ p n : ℕ, p.Prime →
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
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

end Scratch396R3H2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1.H1 := Scratch396R3H2H1.h1_prefix
