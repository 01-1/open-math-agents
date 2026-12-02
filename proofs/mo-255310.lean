import OMAStatements.S_mo_255310
import Mathlib

open OMA.S_mo_255310
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_255310.main := by
  ext n
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub]
  rcases n with _ | _ | n
  · simp [fibSeries]
  · simp [fibSeries, coeff_X_pow_mul', coeff_succ_X_mul]
  · rw [coeff_X_pow_mul', if_pos (by omega), show n + 1 + 1 - 2 = n by omega, coeff_succ_X_mul]
    simp only [fibSeries, coeff_mk, coeff_X]
    rw [if_neg (by omega), Nat.fib_add_two]
    push_cast
    ring
