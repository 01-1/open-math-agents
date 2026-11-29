import OMAStatements.S_oeis_a002815
import Mathlib.Tactic.Ring

open PowerSeries OMA.S_oeis_a002815 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002815.main := by
  have ha (n : ℕ) : a (n+1) = a n + 1 + (n+1).primeCounting := by
    unfold a
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    ac_rfl
  have hp (n : ℕ) : (n+1).primeCounting = n.primeCounting + (if (n+1).Prime then 1 else 0) :=
    Nat.count_succ _ _
  ring_nf
  ext1 n
  rcases n with _ | _ | n
  · simp [a, Nat.not_prime_zero]
  · simp [a, coeff_succ_mul_X, coeff_mul_X_pow']
  · simp (disch := omega) [coeff_succ_mul_X, coeff_mul_X_pow', ha, hp,
      show n+1+1-2 = n by omega]
    split <;> omega
