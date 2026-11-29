import OMAStatements.S_oeis_a055838
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A055838

We first express the diagonal of A055830 as a coefficient of a power of the
inverse of `Q = 1 - X - X^2`. A polynomial certificate then writes the
proposed recurrence as a coefficient of `X * F' - (n + 3) * F`, whose
coefficient of degree `n + 3` vanishes.

Sources: https://oeis.org/A055838 and https://oeis.org/A055830.
Credit: @MistyDay86
-/

namespace OMA.A055838

open PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a055838

private noncomputable abbrev D := PowerSeries.derivative ℚ
private noncomputable abbrev x : ℚ⟦X⟧ := PowerSeries.X

private noncomputable def Q : ℚ⟦X⟧ := 1 - x - x ^ 2
private noncomputable def U : ℚ⟦X⟧ := Q⁻¹
private noncomputable def H : ℚ⟦X⟧ := x * Q

private theorem qu : Q * U = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [Q]

private theorem cancel_q {f g : ℚ⟦X⟧} (h : Q * f = Q * g) : f = g := by
  simpa only [← mul_assoc, mul_comm U Q, qu, one_mul] using congrArg (U * ·) h

private noncomputable def col (k : ℕ) : ℚ⟦X⟧ := mk fun i => (T i k : ℚ)

private theorem coeff_col (i k : ℕ) : coeff i (col k) = (T i k : ℚ) := coeff_mk i _

private theorem col_zero : col 0 = U := by
  apply cancel_q
  rw [qu]
  ext i
  rw [Q, sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_col, coeff_one]
  rcases i with _ | (_ | i)
  · simp [coeff_X_pow_mul', T]
  · simp [coeff_X_pow_mul', coeff_col, T]
  · rw [coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega), coeff_col, coeff_col,
      if_neg (by omega), T]
    rw [show i + 1 + 1 - 2 = i by omega]
    simp

private theorem col_step (k : ℕ) :
    Q * col (k + 1) = x * (col k - C (T 0 k : ℚ)) := by
  ext i
  rw [Q, sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_col]
  rcases i with _ | (_ | i)
  · simp [coeff_X_pow_mul', T]
  · have hc : constantCoeff (col k) = (T 0 k : ℚ) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_col]
    simp [coeff_X_pow_mul', coeff_col, T, hc]
  · rw [coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega), coeff_col, coeff_col,
      coeff_succ_X_mul, map_sub, coeff_col, coeff_C, if_neg (by omega), T]
    rw [show i + 1 + 1 - 2 = i by omega]
    simp only [show 1 ≤ k + 1 by omega, if_true, Nat.add_sub_cancel, Nat.cast_add]
    ring

private theorem col_succ (k : ℕ) : col (k + 1) = x ^ (k + 2) * ((1 + x) * U ^ (k + 2)) := by
  induction k with
  | zero =>
    apply cancel_q
    rw [col_step, col_zero]
    simp only [T, if_true, Nat.cast_one, map_one]
    calc
      x * (U - 1) = x * (U - Q * U) := by rw [qu]
      _ = x ^ 2 * ((1 + x) * U) := by
        rw [Q]
        ring
      _ = x ^ 2 * ((1 + x) * U) * (Q * U) := by rw [qu, mul_one]
      _ = _ := by norm_num; ring
  | succ k ih =>
    apply cancel_q
    rw [col_step, ih]
    simp only [T, Nat.succ_ne_zero, if_false, Nat.cast_zero, map_zero, sub_zero]
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ x (k + 2), pow_succ U (k + 2)]
    calc
      x * (x ^ (k + 2) * ((1 + x) * U ^ (k + 2))) =
          x * (x ^ (k + 2) * ((1 + x) * U ^ (k + 2))) * (Q * U) := by rw [qu, mul_one]
      _ = _ := by ring

-- The diagonal of the triangle is a coefficient of a power of Q⁻¹.
private theorem diag (n : ℕ) : (a n : ℚ) = coeff (n + 3) ((1 + x) * U ^ (n + 1)) := by
  cases n with
  | zero =>
    rw [pow_one, ← col_zero, add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_col, coeff_col]
    norm_num [a, T]
  | succ n =>
    have eq := congrArg (coeff (R := ℚ) (2 * (n + 1) + 4)) (col_succ n)
    rw [coeff_col, coeff_X_pow_mul', if_pos (by omega),
      show 2 * (n + 1) + 4 - (n + 2) = n + 1 + 3 by omega] at eq
    simpa [a] using eq

private noncomputable def A (n : ℚ) : ℚ := 5 * n * (n + 3) * (n - 1)
private noncomputable def B (n : ℚ) : ℚ := -2 * (n - 1) * (11 * n + 8) * (n + 2)
private noncomputable def E (n : ℚ) : ℚ := -3 * (3 * n - 1) * (3 * n - 2) * (n + 1)

private noncomputable def S (n : ℚ) : ℚ⟦X⟧ :=
  C (5*n - 5*n^2) + C (7*n^2 + 9*n - 16) * x +
    C (26*n^2 + 6*n - 26) * x^2 + C (2*n^2 + 3*n + 1) * x^3 +
    C (12 - 9*n - 21*n^2) * x^4 + C (3 - 6*n - 9*n^2) * x^5

-- The telescoping certificate, as a polynomial identity in x and n.
private theorem certificate (n : ℚ) :
    (1 + x) * (C (A n) + C (B n) * H + C (E n) * H^2) =
      x * Q * D (S n) - C (n + 3) * Q * S n - C n * x * D Q * S n := by
  simp only [S, Q, H, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    derivative_C, derivative_X, derivative_pow, derivative_one, mul_zero, mul_one, add_zero]
  simp only [A, B, E, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  norm_num
  ring

private theorem qu_pow (n : ℕ) : Q * U ^ (n + 1) = U ^ n := by
  rw [pow_succ', ← mul_assoc, qu, one_mul]

private theorem diff_pow (m : ℕ) :
    D (U ^ (m + 2)) = - C (m + 2 : ℚ) * U ^ (m + 3) * D Q := by
  rw [derivative_pow, show m + 2 - 1 = m + 1 by omega]
  have h : D U = -U^2 * D Q := derivative_inv' Q
  rw [h, show m + 3 = (m + 1) + 2 by omega, pow_add, map_add, map_natCast, map_ofNat]
  push_cast
  ring

private theorem telescoping (m : ℕ) :
    (1 + x) * (C (A (m + 2)) + C (B (m + 2)) * H + C (E (m + 2)) * H^2) *
      U ^ (m + 3) =
    x * D (S (m + 2) * U ^ (m + 2)) - C ((m : ℚ) + 5) * (S (m + 2) * U ^ (m + 2)) := by
  rw [certificate, Derivation.leibniz, smul_eq_mul, smul_eq_mul, diff_pow]
  rw [show (m : ℚ) + 2 + 3 = (m : ℚ) + 5 by ring]
  rw [← qu_pow (m + 2)]
  ring

private theorem coeff_cancel (m : ℕ) (f : ℚ⟦X⟧) :
    coeff (m + 5) (x * D f - C ((m : ℚ) + 5) * f) = 0 := by
  rw [map_sub, show m + 5 = m + 4 + 1 by omega, coeff_succ_X_mul,
    coeff_derivative, coeff_C_mul]
  push_cast
  ring

private theorem recurrence (m : ℕ) :
    A (m + 2) * (a (m + 2) : ℚ) + B (m + 2) * (a (m + 1) : ℚ) +
        E (m + 2) * (a m : ℚ) = 0 := by
  have h := congrArg (coeff (R := ℚ) (m + 5)) (telescoping m)
  rw [coeff_cancel] at h
  have shift₁ : H * U ^ (m + 3) = x * U ^ (m + 2) := by
    rw [H, mul_assoc, qu_pow (m + 2)]
  have shift₂ : H ^ 2 * U ^ (m + 3) = x ^ 2 * U ^ (m + 1) := by
    rw [pow_two, mul_assoc, shift₁]
    calc
      H * (x * U ^ (m + 2)) = x ^ 2 * (Q * U ^ (m + 2)) := by unfold H; ring
      _ = _ := by rw [qu_pow (m + 1)]
  have expand :
      (1 + x) * (C (A (m + 2)) + C (B (m + 2)) * H + C (E (m + 2)) * H ^ 2) *
        U ^ (m + 3) =
        C (A (m + 2)) * ((1 + x) * U ^ (m + 3)) +
        C (B (m + 2)) * (x * ((1 + x) * U ^ (m + 2))) +
        C (E (m + 2)) * (x ^ 2 * ((1 + x) * U ^ (m + 1))) := by
    calc
      _ = C (A (m + 2)) * ((1 + x) * U ^ (m + 3)) +
          C (B (m + 2)) * ((1 + x) * (H * U ^ (m + 3))) +
          C (E (m + 2)) * ((1 + x) * (H ^ 2 * U ^ (m + 3))) := by ring
      _ = _ := by rw [shift₁, shift₂]; ring
  rw [expand, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    show m + 5 = m + 4 + 1 by omega, coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega),
    show m + 4 + 1 - 2 = m + 3 by omega] at h
  simpa only [diag] using h

end OMA.A055838

open OMA.S_oeis_a055838 OMA.A055838 in
theorem OMA.solution : type_of% @OMA.S_oeis_a055838.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := recurrence m
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  have hc : (((5 * (↑(m + 2) : ℤ) * (↑(m + 2) + 3) * (↑(m + 2) - 1) * a (m + 2)
        - 2 * (↑(m + 2) - 1) * (11 * ↑(m + 2) + 8) * (↑(m + 2) + 2) * a (m + 1)
        - 3 * (3 * ↑(m + 2) - 1) * (3 * ↑(m + 2) - 2) * (↑(m + 2) + 1) * a m : ℤ) : ℚ)) = 0 := by
    push_cast
    unfold A B E at h
    linear_combination h
  exact_mod_cast hc

