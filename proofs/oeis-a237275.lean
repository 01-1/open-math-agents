import OMAStatements.S_oeis_a237275
import Mathlib.Tactic

namespace OMA.P_oeis_a237275

open OMA.S_oeis_a237275

private lemma pow_two_mod_ten (n : ℕ) (hn : 1 ≤ n) :
    2 ^ n % 10 = if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else if n % 4 = 3 then 8 else 6 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · have hk1 : (k + 1) % 4 = 1 := by omega
      simp [h, hk1]
    · have hk1 : (k + 1) % 4 = 2 := by omega
      simp [h, hk1]
    · have hk1 : (k + 1) % 4 = 3 := by omega
      simp [h, hk1]
    · have hk1 : (k + 1) % 4 = 0 := by omega
      simp [h, hk1]

private lemma exists_witness_mod_two (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 4 * 2 ^ n ∧ k % 10 = 2 ∧ 2 ^ n ∣ k := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h2mod := pow_two_mod_ten n (by omega)
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · refine ⟨2 * 2 ^ n, by positivity, by omega, ?_, dvd_mul_left _ _⟩
    simp only [h, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
      show (0 : ℕ) ≠ 3 by decide, ↓reduceIte] at h2mod
    omega
  · refine ⟨1 * 2 ^ n, by positivity, by omega, ?_, dvd_mul_left _ _⟩
    simp only [h, ↓reduceIte] at h2mod
    omega
  · refine ⟨3 * 2 ^ n, by positivity, by omega, ?_, dvd_mul_left _ _⟩
    simp only [h, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h2mod
    omega
  · refine ⟨4 * 2 ^ n, by positivity, by omega, ?_, dvd_mul_left _ _⟩
    simp only [h, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at h2mod
    omega

private lemma four_mul_two_pow_lt_three_pow {n : ℕ} (hn : 4 ≤ n) : 4 * 2 ^ n < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    omega

private theorem prove_main : type_of% @OMA.S_oeis_a237275.main := by
  intro n
  set S : Set ℕ := {k : ℕ | 0 < k ∧ 1 < k % 10 ∧ (k % 10) ^ n ∣ k}
  obtain ⟨w, hw_pos, hw_le, hw_mod, hw_dvd⟩ := exists_witness_mod_two n
  have hw_mem : w ∈ S := ⟨hw_pos, by omega, by rwa [hw_mod]⟩
  have hne : S.Nonempty := ⟨w, hw_mem⟩
  have ha_mem : a n ∈ S := Nat.sInf_mem hne
  have ha_le : a n ≤ w := Nat.sInf_le hw_mem
  have ha_pos : 0 < a n := ha_mem.1
  have ha_gt1 : 1 < a n % 10 := ha_mem.2.1
  have ha_dvd : (a n % 10) ^ n ∣ a n := ha_mem.2.2
  by_cases hn4 : 4 ≤ n
  · by_contra hne2
    have hge3 : 3 ≤ a n % 10 := by omega
    have h3n : 3 ^ n ≤ (a n % 10) ^ n := Nat.pow_le_pow_left hge3 n
    have hle_a : (a n % 10) ^ n ≤ a n := Nat.le_of_dvd ha_pos ha_dvd
    have hlt := four_mul_two_pow_lt_three_pow hn4
    omega
  · interval_cases n
    · -- n = 0: w = 2 is smallest
      have hw2 : a 0 ≤ 2 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      omega
    · -- n = 1: w = 2 is smallest
      have hw2 : a 1 ≤ 2 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      omega
    · -- n = 2: w = 12 is smallest
      have hw12 : a 2 ≤ 12 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      have hne2_imp : a 2 % 10 = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ a 2 % 10 := by omega
        have hle_a : (a 2 % 10) ^ 2 ≤ a 2 := Nat.le_of_dvd ha_pos ha_dvd
        have hd3 : a 2 % 10 = 3 := by nlinarith
        rw [hd3] at ha_dvd
        have h9 : 9 ∣ a 2 := ha_dvd
        omega
      exact hne2_imp
    · -- n = 3: w = 32 is smallest
      have hw32 : a 3 ≤ 32 := Nat.sInf_le ⟨by norm_num, by norm_num, by norm_num⟩
      have hne2_imp : a 3 % 10 = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ a 3 % 10 := by omega
        have hle_a : (a 3 % 10) ^ 3 ≤ a 3 := Nat.le_of_dvd ha_pos ha_dvd
        have hd3 : a 3 % 10 = 3 := by
          by_contra hne3
          have hge4 : 4 ≤ a 3 % 10 := by omega
          have h4 : 4 ^ 3 ≤ (a 3 % 10) ^ 3 := Nat.pow_le_pow_left hge4 3
          omega
        rw [hd3] at ha_dvd
        have h27 : 27 ∣ a 3 := ha_dvd
        omega
      exact hne2_imp

end OMA.P_oeis_a237275

theorem OMA.solution : type_of% @OMA.S_oeis_a237275.main :=
  OMA.P_oeis_a237275.prove_main
