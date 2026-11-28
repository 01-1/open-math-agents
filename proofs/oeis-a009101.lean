import OMAStatements.S_oeis_a009101

/-!
Original solution: @Masquer (PR 38546). Shorter proof: @NoahThatsWack.
The interval ending at 11 times a power of ten is invariant. A trajectory
that never stops would grow by at least one each step inside this interval.
-/

namespace OMA.A009101
open OMA.S_oeis_a009101

private lemma smallJump (x d : ℕ) (hx : x < 10 ^ d) : digitProd x ≤ 9 ^ d := by
  unfold digitProd
  split_ifs
  · exact Nat.zero_le _
  · refine (List.prod_le_pow_card _ 9 (fun a h => ?_)).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.digits_length_le_iff (by decide) x).2 hx))
    exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) h)

private lemma barrier (x e : ℕ) (lo : 10 * 10 ^ e ≤ x) (hi : x < 11 * 10 ^ e) :
    step x = x := by
  have ix : e < (Nat.digits 10 x).length := (Nat.lt_digits_length_iff (by decide) x).2 (by omega)
  have digit := Nat.getD_digits x e (b := 10) (by decide)
  have quotient : x / 10 ^ e = 10 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [List.getD_eq_getElem _ _ ix, quotient] at digit
  have hz := List.getElem_mem ix
  rw [digit] at hz
  change 0 ∈ Nat.digits 10 x at hz
  simp [step, digitProd, List.prod_eq_zero hz]

private lemma settles (n e : ℕ) (hn : n < 11 * 10 ^ e) (gap : 9 ^ (e+1) ≤ 10 ^ e) :
    ∃ k : ℕ, step (step^[k] n) = step^[k] n := by
  have stays (x : ℕ) (hx : x < 11 * 10 ^ e) : step x < 11 * 10 ^ e := by
    by_cases h : 10 * 10 ^ e ≤ x
    · rw [barrier x e h hx]; exact hx
    · have hj := smallJump x (e+1) (by rw [pow_succ]; omega)
      unfold step
      omega
  by_contra! never
  have bounds (k : ℕ) : k ≤ step^[k] n ∧ step^[k] n < 11 * 10 ^ e := by
    induction k with
    | zero => exact ⟨Nat.zero_le _, hn⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, stays _ ih.2⟩
      have h := never k
      change step^[k] n + digitProd (step^[k] n) ≠ step^[k] n at h
      change k+1 ≤ step^[k] n + digitProd (step^[k] n)
      omega
  exact (Nat.not_le_of_gt (bounds _).2) (bounds (11 * 10 ^ e)).1

end OMA.A009101

open OMA.A009101 in
theorem OMA.solution : type_of% @OMA.S_oeis_a009101.main := by
  intro n
  apply settles n (n+22)
  · have hn : n + 22 < 10 ^ (n + 22) := Nat.lt_pow_self (by decide)
    omega
  · change 9 ^ (n+23) ≤ 10 ^ (n+22)
    rw [pow_add 9 n 23, pow_add 10 n 22]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 9 ≤ 10) n)
      (by norm_num : 9 ^ 23 ≤ 10 ^ 22)
