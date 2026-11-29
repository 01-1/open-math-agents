import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R4
-- Credit: @Hankyone

open Finset

namespace OMA.E396R4H1

lemma sum_val_factorial (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ i ∈ range k, padicValNat p (i + 1) = padicValNat p k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega : k + 1 ≠ 0) (Nat.factorial_ne_zero k)]
    exact add_comm _ _

lemma val_sub_eq (p : ℕ) [Fact p.Prime] {x y Z c : ℕ} (hxy : x + y = Z) (hx : x ≠ 0) (hy : y ≠ 0)
    (hZ : p ^ c ∣ Z) (hc : padicValNat p y < c) : padicValNat p x = padicValNat p y := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : p ^ (padicValNat p y + 1) ∣ x := (padicValNat_dvd_iff_le hx).mpr hlt
    have h2 : p ^ (padicValNat p y + 1) ∣ Z := (pow_dvd_pow p hc).trans hZ
    have h3 : p ^ (padicValNat p y + 1) ∣ y := by
      rw [← hxy] at h2; exact (Nat.dvd_add_right h1).mp h2
    have := (padicValNat_dvd_iff_le hy).mp h3
    omega
  · have h1 : p ^ padicValNat p y ∣ y := pow_padicValNat_dvd
    have h2 : p ^ padicValNat p y ∣ Z := (pow_dvd_pow p hc.le).trans hZ
    have h3 : p ^ padicValNat p y ∣ x := by
      rw [← hxy] at h2; exact (Nat.dvd_add_left h1).mp h2
    exact (padicValNat_dvd_iff_le hx).mp h3

lemma mod_of_dvd_succ {n P : ℕ} (hP : 0 < P) (h : P ∣ n + 1) : n % P = P - 1 := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => omega
  | succ c =>
    have hn : n = P * c + (P - 1) := by
      rw [Nat.mul_succ] at hc; omega
    rw [hn, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

end OMA.E396R4H1

open OMA.E396R4H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4.H1 := by
  intro k t p hp hpk n
  have : Fact p.Prime := Fact.mk hp
  have hFpos : 0 < (k + 1).factorial := Nat.factorial_pos _
  have hkF : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial _
  have hpF : p ∣ (k + 1).factorial := (Nat.Prime.dvd_factorial hp).mpr hpk
  have hF2 : 2 ≤ (k + 1).factorial := le_trans hp.two_le (Nat.le_of_dvd hFpos hpF)
  have hFF : 2 * (k + 1).factorial ≤ (k + 1).factorial ^ 2 := by nlinarith
  have hn1 : n + 1 = (k + 1).factorial ^ 2 * (t + 1) := by
    have : 0 < (k + 1).factorial ^ 2 * (t + 1) := by positivity
    show (k + 1).factorial ^ 2 * (t + 1) - 1 + 1 = _
    omega
  have hMle : (k + 1).factorial ^ 2 ≤ n + 1 := by
    rw [hn1]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he1 : 1 ≤ padicValNat p (k + 1).factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) hpF
  have hdiv : p ^ (2 * padicValNat p (k + 1).factorial) ∣ n + 1 := by
    rw [hn1]
    have h : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial := pow_padicValNat_dvd
    calc p ^ (2 * padicValNat p (k + 1).factorial)
        = (p ^ padicValNat p (k + 1).factorial) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ∣ (k + 1).factorial ^ 2 := pow_dvd_pow_of_dvd h 2
      _ ∣ (k + 1).factorial ^ 2 * (t + 1) := dvd_mul_right _ _
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [mem_range] at hi
    have hle : padicValNat p (i + 1) ≤ padicValNat p (k + 1).factorial := by
      have hd : i + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp (pow_padicValNat_dvd.trans hd)
    exact val_sub_eq p (Z := n + 1) (c := 2 * padicValNat p (k + 1).factorial)
      (by omega) (by omega) (by omega) hdiv (by omega)
  rw [Finset.sum_congr rfl hterm, sum_val_factorial]
  calc padicValNat p (k + 1).factorial ≤ 2 * padicValNat p (k + 1).factorial := by omega
    _ = (Icc 1 (2 * padicValNat p (k + 1).factorial)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      rw [mem_Icc] at hj
      have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdiv
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      have h2 : 2 ≤ p ^ j := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hjn : j < n + 1 := by
        calc j < p ^ j := Nat.lt_pow_self hp.one_lt
          _ ≤ n + 1 := Nat.le_of_dvd (by omega) hpj
      rw [mem_filter, mem_Ico, mod_of_dvd_succ hpos hpj]
      exact ⟨⟨hj.1, by omega⟩, by omega⟩

