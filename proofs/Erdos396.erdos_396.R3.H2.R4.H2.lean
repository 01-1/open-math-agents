import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R4.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R4
-- Credit: @Hankyone

open Finset

namespace OMA.E396R4H2

lemma carry_shift {p v m i n j : ℕ} (hp : p.Prime) (hv1 : 1 ≤ v) (hip : i < p)
    (hn : n = p ^ v * m + i) (hj1 : 1 ≤ j) (hc : p ^ j ≤ 2 * (m % p ^ j)) :
    (1 ≤ j + v ∧ j + v < 2 * n + 1) ∧ p ^ (j + v) ≤ 2 * (n % p ^ (j + v)) := by
  have hi_lt : i < p ^ v := by
    calc i < p := hip
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv1
  have hr : m % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp.pos j)
  have hdecomp : n = (p ^ v * (m % p ^ j) + i) + p ^ (j + v) * (m / p ^ j) := by
    have h1 : m = p ^ j * (m / p ^ j) + m % p ^ j := (Nat.div_add_mod m (p ^ j)).symm
    rw [hn]
    conv_lhs => rw [h1]
    ring
  have hlt : p ^ v * (m % p ^ j) + i < p ^ (j + v) := by
    have h3 : p ^ v * (m % p ^ j + 1) ≤ p ^ v * p ^ j := Nat.mul_le_mul_left (p ^ v) hr
    rw [pow_add, mul_comm (p ^ j)]
    rw [Nat.mul_succ] at h3
    omega
  have hmod : n % p ^ (j + v) = p ^ v * (m % p ^ j) + i := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hcarry : p ^ (j + v) ≤ 2 * (n % p ^ (j + v)) := by
    rw [hmod, pow_add]
    have h4 := Nat.mul_le_mul_left (p ^ v) hc
    nlinarith [h4]
  have hrange : j + v < 2 * n + 1 := by
    have h1 : j + v < p ^ (j + v) := Nat.lt_pow_self hp.one_lt
    have h2 : n % p ^ (j + v) ≤ n := Nat.mod_le _ _
    omega
  exact ⟨⟨by omega, hrange⟩, hcarry⟩

end OMA.E396R4H2

open OMA.E396R4H2 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4.H2 := by
  intro k n p i hp hkp hik hkn hdvd v m
  have : Fact p.Prime := Fact.mk hp
  have hx : n - i ≠ 0 := by omega
  have hv1 : 1 ≤ v := one_le_padicValNat_of_dvd hx hdvd
  have hpv : p ^ v ∣ n - i := pow_padicValNat_dvd
  have hm : p ^ v * m = n - i := Nat.mul_div_cancel' hpv
  have hn : n = p ^ v * m + i := by omega
  constructor
  · rw [Finset.sum_eq_single i]
    · intro i' hi' hne
      rw [mem_range] at hi'
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : p ∣ (n - i') - (n - i) := Nat.dvd_sub hd hdvd
        have h2 : (n - i') - (n - i) = i - i' := by omega
        rw [h2] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
      · have h1 : p ∣ (n - i) - (n - i') := Nat.dvd_sub hdvd hd
        have h2 : (n - i) - (n - i') = i' - i := by omega
        rw [h2] at h1
        have := Nat.le_of_dvd (by omega) h1
        omega
    · intro hni; exact absurd (mem_range.mpr (by omega)) hni
  · apply Finset.card_le_card_of_injOn (fun j => j + v)
    · intro j hj
      rw [Finset.mem_coe, mem_filter, mem_Ico] at hj
      rw [Finset.mem_coe, mem_filter, mem_Ico]
      exact carry_shift hp hv1 (by omega) hn hj.1.1 hj.2
    · intro a _ b _ hab
      simpa using hab

