import OMAReductions.R_oeis_a309358_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  intro t ht₂ ht₁₀
  interval_cases t
  · apply Nat.not_prime_of_dvd_of_lt (m := 73) <;> norm_num
  · apply Nat.not_prime_of_dvd_of_lt (m := 17) <;> norm_num
  · apply Nat.not_prime_of_dvd_of_lt (m := 353) <;> norm_num
  · apply Nat.not_prime_of_dvd_of_lt (m := 19841) <;> norm_num
  · apply Nat.not_prime_of_dvd_of_lt (m := 1265011073) <;> norm_num
  · apply Nat.not_prime_of_dvd_of_lt (m := 257) <;> norm_num
  · apply Nat.not_prime_of_dvd_of_lt (m := 10753) <;> norm_num
  · rw [show (2 ^ 9 : ℕ) = 256 * 2 by norm_num, pow_mul]
    apply Nat.not_prime_of_dvd_of_lt (m := 1514497) <;> norm_num
