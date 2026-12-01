import OMAStatements.S_oeis_a065919
import Mathlib

-- Problem: A065919: Bessel polynomial y_n(4).
-- Multiply by the denominator (constant term 1) and compare x^2 coefficients:
-- 61/2 on the left, 1*5/2 + 4*1 + 12 = 37/2 on the right.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a065919.main) := by
  intro h
  have hQ : PowerSeries.constantCoeff (1 + PowerSeries.X * PowerSeries.mk
      (fun n => ((OMA.S_oeis_a065919.a n : ℕ) : ℚ) / ((n + 1).factorial : ℚ))) ≠ 0 := by simp
  have h2 := congrArg (fun s => PowerSeries.coeff 2 (s * (1 + PowerSeries.X * PowerSeries.mk
      (fun n => ((OMA.S_oeis_a065919.a n : ℕ) : ℚ) / ((n + 1).factorial : ℚ))))) h
  simp only [mul_assoc, PowerSeries.inv_mul_cancel _ hQ, mul_one] at h2
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_X,
    OMA.S_oeis_a065919.a, OMA.S_oeis_a065919.A059304, Finset.sum_range_succ, Nat.factorial] at h2
  norm_num at h2
