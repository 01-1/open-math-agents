import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1
import Mathlib

/-!
# Kummer Digit, Remainder, and Legendre Jump Divisibility Criteria for `Nat.centralBinom`
-/

-- Credit: @DPS0340

namespace Scratch396R2H2H1

open Finset

theorem h1_rem :
    ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
  intro n p j hp hj1 hrem
  have hp1 : 1 < p := hp.one_lt
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hpow_le : p ^ j ≤ n + n := by omega
  have h2n_ne : n + n ≠ 0 := by
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    omega
  have hj_log : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 hpow_le
  have hmem : j ∈ (Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hj1, Nat.lt_succ_of_le hj_log⟩, by omega⟩
  have hcard_pos : 0 < ((Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  have hfact_pos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact hcard_pos
  by_contra hndvd
  have hzero : n.centralBinom.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  omega

theorem h1_digit :
    ∀ n p r : ℕ, p.Prime → p ≤ 2 * ((n / p ^ r) % p) → p ∣ n.centralBinom := by
  intro n p r hp hdig
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have hdiv_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    have hlt : (n % p ^ (r + 1)) / p ^ r < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hpr1]
      exact Nat.mod_lt n (pow_pos hp.pos (r + 1))
    have hsplit : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod n (p ^ (r + 1))]
      rw [hpr1, Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ hpr_pos]
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv_eq] at hdig
  have hmul : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc
      p ^ (r + 1) = p ^ r * p := hpr1
      _ ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) :=
        Nat.mul_le_mul_left (p ^ r) hdig
      _ = 2 * (p ^ r * ((n % p ^ (r + 1)) / p ^ r)) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r))
  exact h1_rem n p (r + 1) hp (by omega) hmul

theorem h1_legendre :
    ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom := by
  intro n p j hp hj1 hjump
  have hrem : p ^ j ≤ 2 * (n % p ^ j) := by
    by_contra hlt
    have hdiv := Nat.div_add_mod n (p ^ j)
    have h2n_lt : 2 * n < p ^ j * (2 * (n / p ^ j) + 1) := by
      calc
        2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdiv]
        _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
        _ < p ^ j * (2 * (n / p ^ j)) + p ^ j := by omega
        _ = p ^ j * (2 * (n / p ^ j) + 1) := by ring
    have hq_lt : (2 * n) / p ^ j < 2 * (n / p ^ j) + 1 :=
      Nat.div_lt_of_lt_mul h2n_lt
    omega
  exact h1_rem n p j hp hj1 hrem

end Scratch396R2H2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := Scratch396R2H2H1.h1_digit
