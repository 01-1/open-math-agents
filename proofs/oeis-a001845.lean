import OMAStatements.S_oeis_a001845
import Mathlib.Tactic.Ring

open PowerSeries OMA.S_oeis_a001845 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001845.main := by
  ring_nf
  ext1 n
  rcases n with _ | _ | _ | _ | n <;>
    simp (disch := omega) [a, coeff_X, coeff_X_pow, coeff_one,
      coeff_mul_X_pow', coeff_succ_mul_X] <;> ring
