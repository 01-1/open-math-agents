import OMAReductions.R_OeisA259667_conjecture_1_R3
import Mathlib

/-!
# `OeisA259667.conjecture_1.R3.H1`: the base-3 central binomial congruence (Lucas 1878)

`n.centralBinom % 3` is `0` when a base-3 digit of `n` is `2`, and otherwise `2 ^ (#1-digits)`,
which is `1`/`2` according to the parity of `n`.

Proof: the recursive step of Lucas's theorem (`Nat.choose_modEq_choose_mod_mul_choose_div_nat`
with `p = 3`) gives, for `n = 3 q + r` (`r < 3`),

  `C(2n, n) ≡ C(2n % 3, r) * C((2n)/3, q)  (mod 3)`,

with `(2n % 3, (2n)/3) = (0, 2q)`, `(2, 2q)`, `(1, 2q+1)` for `r = 0, 1, 2`. So
`r = 2` gives `C(2n,n) ≡ C(1,2) * … = 0`, `r = 0` gives `C(2n,n) ≡ C(2q,q)`, and
`r = 1` gives `C(2n,n) ≡ 2 · C(2q,q)`; the induction hypothesis on `q = n/3` closes each case,
using `2·1 ≡ 2` and `2·2 ≡ 1 (mod 3)` for the parity branch of `r = 1`.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H1

open Nat

/-- A base-3 digit `2` of `n > 0` is either the last digit or a digit of `n / 3`. -/
private lemma two_mem_digits_three {n : ℕ} (hn : 0 < n) :
    2 ∈ Nat.digits 3 n ↔ n % 3 = 2 ∨ 2 ∈ Nat.digits 3 (n / 3) := by
  rw [Nat.digits_def' (by norm_num) hn]
  simp only [List.mem_cons, List.not_mem_nil, eq_comm]

/-- Lucas's congruence for the central binomial coefficient, modulo `3`. -/
private lemma centralBinom_mod_three_aux (n : ℕ) :
    n.centralBinom % 3 = (if 2 ∈ Nat.digits 3 n then 0 else if n % 2 = 0 then 1 else 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · have hdig := two_mem_digits_three hn
      have hn3 : n / 3 < n := by omega
      have ih3 := ih (n / 3) hn3
      have hlucas :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * n) (k := n) (p := 3)
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
      · -- n = 3 q : the recursion deletes a `0` digit
        have e1 : (2 * n) % 3 = 0 := by omega
        have e2 : (2 * n) / 3 = 2 * (n / 3) := by omega
        have key : n.centralBinom % 3 = (n / 3).centralBinom % 3 := by
          show (2 * n).choose n % 3 = (2 * (n / 3)).choose (n / 3) % 3
          rw [hlucas, e1, e2, h, show Nat.choose 0 0 = 1 from by decide]
          try norm_num
        rw [key, ih3]
        by_cases hd : 2 ∈ Nat.digits 3 (n / 3)
        · have hdn : 2 ∈ Nat.digits 3 n := by rw [hdig]; simp [h, hd]
          rw [if_pos hd, if_pos hdn]
        · have hdn : ¬ 2 ∈ Nat.digits 3 n := by rw [hdig]; simp [h, hd]
          rw [if_neg hd, if_neg hdn]
          by_cases hp : (n / 3) % 2 = 0
          · have h2 : n % 2 = 0 := by omega
            rw [if_pos hp, if_pos h2]
          · have h2 : ¬ n % 2 = 0 := by omega
            rw [if_neg hp, if_neg h2]
      · -- n = 3 q + 1 : the recursion keeps a `1` digit and doubles
        have e1 : (2 * n) % 3 = 2 := by omega
        have e2 : (2 * n) / 3 = 2 * (n / 3) := by omega
        have key : n.centralBinom % 3 = (2 * (n / 3).centralBinom) % 3 := by
          show (2 * n).choose n % 3 = (2 * ((2 * (n / 3)).choose (n / 3))) % 3
          rw [hlucas, e1, e2, h, show Nat.choose 2 1 = 2 from by decide]
          try norm_num
        have key2 : (2 * (n / 3).centralBinom) % 3 = (2 * ((n / 3).centralBinom % 3)) % 3 := by
          rw [Nat.mul_mod]
          try norm_num
        rw [key, key2, ih3]
        by_cases hd : 2 ∈ Nat.digits 3 (n / 3)
        · have hdn : 2 ∈ Nat.digits 3 n := by rw [hdig]; simp [h, hd]
          rw [if_pos hd, if_pos hdn]
          try norm_num
        · have hdn : ¬ 2 ∈ Nat.digits 3 n := by rw [hdig]; simp [h, hd]
          rw [if_neg hd, if_neg hdn]
          by_cases hp : (n / 3) % 2 = 0
          · have h2 : ¬ n % 2 = 0 := by omega
            rw [if_pos hp, if_neg h2]
            try norm_num
          · have h2 : n % 2 = 0 := by omega
            rw [if_neg hp, if_pos h2]
            try norm_num
      · -- n = 3 q + 2 : a `2` digit makes the coefficient divisible by `3`
        have e1 : (2 * n) % 3 = 1 := by omega
        have key : n.centralBinom % 3 = 0 := by
          show (2 * n).choose n % 3 = 0
          rw [hlucas, e1, h, show Nat.choose 1 2 = 0 from by decide]
          try norm_num
        rw [key]
        have hmem : 2 ∈ Nat.digits 3 n := by
          rw [hdig]; exact Or.inl h
        rw [if_pos hmem]

end OMA.R_OeisA259667_conjecture_1_R3_H1

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3.H1 :=
  fun n => OMA.R_OeisA259667_conjecture_1_R3_H1.centralBinom_mod_three_aux n
