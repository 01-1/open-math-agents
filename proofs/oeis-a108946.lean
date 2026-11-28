import OMAStatements.S_oeis_a108946
import Mathlib

namespace OMA.S_oeis_a108946
open PowerSeries

noncomputable def S0 : PowerSeries ℚ := ((1-X)*(X+1)*(X^2+4*X+1))⁻¹

theorem hS : (1 + 4*X - 4*X^3 - X^4 : PowerSeries ℚ) * S0 = 1 := by
  have h : ((1-X)*(X+1)*(X^2+4*X+1) : PowerSeries ℚ) * S0 = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  have e : (1 + 4*X - 4*X^3 - X^4 : PowerSeries ℚ) = (1-X)*(X+1)*(X^2+4*X+1) := by ring
  rw [e]; exact h

theorem cf (k : ℕ) : coeff k ((1 + 4*X - 4*X^3 - X^4 : PowerSeries ℚ) * S0) =
    coeff k S0 + 4 * (if 1 ≤ k then coeff (k-1) S0 else 0) - 4 * (if 3 ≤ k then coeff (k-3) S0 else 0)
      - (if 4 ≤ k then coeff (k-4) S0 else 0) := by
  have e : (1 + 4*X - 4*X^3 - X^4 : PowerSeries ℚ) * S0 =
      S0 + PowerSeries.C (4:ℚ) * (X^1 * S0) - PowerSeries.C (4:ℚ) * (X^3 * S0) - X^4 * S0 := by
    simp only [map_ofNat]; ring
  rw [e]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul']

theorem s0 : coeff 0 S0 = 1 := by
  have := cf 0; rw [hS] at this; simpa using this.symm
theorem s1 : coeff 1 S0 = -4 := by
  have := cf 1; rw [hS] at this; simp [s0] at this; linarith
theorem s2 : coeff 2 S0 = 16 := by
  have := cf 2; rw [hS] at this; simp [s0, s1] at this; linarith
theorem s3 : coeff 3 S0 = -60 := by
  have := cf 3; rw [hS] at this; simp [s0, s1, s2] at this; linarith

theorem ca (n : ℕ) : a n = coeff n S0 + (if 1 ≤ n then coeff (n-1) S0 else 0) + (if 2 ≤ n then coeff (n-2) S0 else 0) := by
  unfold a signedSeries
  have e : ((X^2+X+1) * ((1-X)*(X+1)*(X^2+4*X+1))⁻¹ : PowerSeries ℚ) =
      X^2 * S0 + X^1 * S0 + S0 := by unfold S0; ring
  rw [e]
  simp only [map_add, coeff_X_pow_mul']
  ring

theorem a1 : a 1 = -3 := by rw [ca]; simp [s0, s1]; norm_num
theorem a2 : a 2 = 13 := by rw [ca]; simp [s0, s1, s2]; norm_num
theorem a3 : a 3 = -48 := by rw [ca]; simp [s1, s2, s3]; norm_num

theorem dev1 : deviation 1 = 1 := by
  unfold deviation deviationSeries
  simp

end OMA.S_oeis_a108946

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108946.main) := by
  intro h
  have h0 : OMA.S_oeis_a108946.c 1 = -OMA.S_oeis_a108946.deviation 1 := (h 0).2.1
  have h1 : OMA.S_oeis_a108946.c 1 = -7 := by
    unfold OMA.S_oeis_a108946.c
    rw [OMA.S_oeis_a108946.a1, show 1 + 1 = 2 from rfl, OMA.S_oeis_a108946.a2,
      show 1 + 2 = 3 from rfl, OMA.S_oeis_a108946.a3]
    norm_num
  rw [h1, OMA.S_oeis_a108946.dev1] at h0
  norm_num at h0
