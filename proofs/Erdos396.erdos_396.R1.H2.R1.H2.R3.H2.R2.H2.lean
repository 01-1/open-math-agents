import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H2 := by
  classical
  intro p n hp
  have hterm : ∀ j ∈ Finset.Icc 1 (Nat.log p (2 * n)),
      (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j _
    let q := p ^ j
    have hq : 0 < q := pow_pos hp.pos j
    have h2n : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
      have h1 := (Nat.div_add_mod n q).symm
      calc 2 * n = 2 * (q * (n / q) + n % q) := congrArg (2 * ·) h1
        _ = 2 * (n % q) + q * (2 * (n / q)) := by ring
    have hdiv : (2 * n) / q = (2 * (n % q)) / q + 2 * (n / q) := by
      rw [h2n, Nat.add_mul_div_left _ _ hq]
    have hsub : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * (n % q)) / q := by
      change (2 * n) / q - 2 * (n / q) = (2 * (n % q)) / q
      rw [hdiv, Nat.add_sub_cancel_right]
    rw [hsub]
    change (2 * (n % q)) / q ≤ if q ≤ 2 * (n % q) then 1 else 0
    by_cases hc : q ≤ 2 * (n % q)
    · rw [if_pos hc]
      have hmod : n % q < q := Nat.mod_lt n hq
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    · rw [if_neg hc, Nat.div_eq_of_lt (by omega)]
  calc
    ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))
      ≤ ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by simp
