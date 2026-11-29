import OMAStatements.S_oeis_a080894
import Mathlib

/-!
# Mathar's recurrence for A080894, the coefficients of `exp(x M(x))`

Put `y = X M`, so `X (1 + y + y^2) = y`, and `F = exp(y)`. Then `dF = F dy`, and the first three
derivatives of `y` are rational functions of `y` with denominators powers of `1 - y^2`:
`dy (1 - y^2) = (1 + y + y^2)^2`, and so on. Substituting, the differential operator that
corresponds to the recurrence annihilates `F` (`core`, `ode`), and the recurrence is the
coefficient of `X^n` in that identity.
-/

namespace A080894Proof

open PowerSeries OMA.S_oeis_a080894

set_option maxHeartbeats 4000000 in
/-- The algebraic identity behind the differential equation. -/
theorem core (X y u v t : PowerSeries ℚ) (hX : X * (1 + y + y ^ 2) = y)
    (hu : u * (1 - y ^ 2) = (1 + y + y ^ 2) ^ 2)
    (hv : v * (1 - y ^ 2) ^ 3 = (-2 * y ^ 9 - 6 * y ^ 8 - 6 * y ^ 7 + 6 * y ^ 6 + 30 * y ^ 5 + 48 * y ^ 4 + 48 * y ^ 3 + 30 * y ^ 2 + 12 * y + 2))
    (ht : t * (1 - y ^ 2) ^ 5 = (6 * y ^ 14 + 24 * y ^ 13 + 30 * y ^ 12 - 24 * y ^ 11 - 114 * y ^ 10 - 48 * y ^ 9 + 414 * y ^ 8 + 1224 * y ^ 7 + 1962 * y ^ 6 + 2136 * y ^ 5 + 1686 * y ^ 4 + 960 * y ^ 3 + 384 * y ^ 2 + 96 * y + 12))
    (hA : (1 + y + y ^ 2) ≠ 0) (hB : (1 - y ^ 2) ≠ 0) :
    X ^ 0 * ((0) + (1) * (X * u) + (-2) * (X ^ 2 * (u ^ 2 + v)) + (0) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 1 * ((-1) + (4) * (X * u) + (-3) * (X ^ 2 * (u ^ 2 + v)) + (-2) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 2 * ((0) + (27) * (X * u) + (26) * (X ^ 2 * (u ^ 2 + v)) + (4) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 3 * ((0) + (42) * (X * u) + (39) * (X ^ 2 * (u ^ 2 + v)) + (6) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) = 0 := by
  have h : (1 + y + y ^ 2) ^ 6 * (1 - y ^ 2) ^ 5 * (
      X ^ 0 * ((0) + (1) * (X * u) + (-2) * (X ^ 2 * (u ^ 2 + v)) + (0) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 1 * ((-1) + (4) * (X * u) + (-3) * (X ^ 2 * (u ^ 2 + v)) + (-2) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 2 * ((0) + (27) * (X * u) + (26) * (X ^ 2 * (u ^ 2 + v)) + (4) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 3 * ((0) + (42) * (X * u) + (39) * (X ^ 2 * (u ^ 2 + v)) + (6) * (X ^ 3 * (u ^ 3 + 3 * u * v + t)))) = 0 := by
    have e : (1 + y + y ^ 2) ^ 6 * (1 - y ^ 2) ^ 5 * (
      X ^ 0 * ((0) + (1) * (X * u) + (-2) * (X ^ 2 * (u ^ 2 + v)) + (0) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 1 * ((-1) + (4) * (X * u) + (-3) * (X ^ 2 * (u ^ 2 + v)) + (-2) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 2 * ((0) + (27) * (X * u) + (26) * (X ^ 2 * (u ^ 2 + v)) + (4) * (X ^ 3 * (u ^ 3 + 3 * u * v + t))) +
      X ^ 3 * ((0) + (42) * (X * u) + (39) * (X ^ 2 * (u ^ 2 + v)) + (6) * (X ^ 3 * (u ^ 3 + 3 * u * v + t)))) =
        (1) * (X * (1 + y + y ^ 2)) ^ 1 * (u * (1 - y ^ 2)) ^ 1 * (1 + y + y ^ 2) ^ 5 * (1 - y ^ 2) ^ 4 +
        (-2) * (X * (1 + y + y ^ 2)) ^ 2 * (u * (1 - y ^ 2)) ^ 2 * (1 + y + y ^ 2) ^ 4 * (1 - y ^ 2) ^ 3 +
        (-2) * (X * (1 + y + y ^ 2)) ^ 2 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 4 * (1 - y ^ 2) ^ 2 +
        (-1) * (X * (1 + y + y ^ 2)) ^ 1 * (1 + y + y ^ 2) ^ 5 * (1 - y ^ 2) ^ 5 +
        (4) * (X * (1 + y + y ^ 2)) ^ 2 * (u * (1 - y ^ 2)) ^ 1 * (1 + y + y ^ 2) ^ 4 * (1 - y ^ 2) ^ 4 +
        (-3) * (X * (1 + y + y ^ 2)) ^ 3 * (u * (1 - y ^ 2)) ^ 2 * (1 + y + y ^ 2) ^ 3 * (1 - y ^ 2) ^ 3 +
        (-3) * (X * (1 + y + y ^ 2)) ^ 3 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 3 * (1 - y ^ 2) ^ 2 +
        (-2) * (X * (1 + y + y ^ 2)) ^ 4 * (u * (1 - y ^ 2)) ^ 3 * (1 + y + y ^ 2) ^ 2 * (1 - y ^ 2) ^ 2 +
        (-6) * (X * (1 + y + y ^ 2)) ^ 4 * (u * (1 - y ^ 2)) ^ 1 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 2 * (1 - y ^ 2) ^ 1 +
        (-2) * (X * (1 + y + y ^ 2)) ^ 4 * (t * (1 - y ^ 2) ^ 5) ^ 1 * (1 + y + y ^ 2) ^ 2 * (1 - y ^ 2) ^ 0 +
        (27) * (X * (1 + y + y ^ 2)) ^ 3 * (u * (1 - y ^ 2)) ^ 1 * (1 + y + y ^ 2) ^ 3 * (1 - y ^ 2) ^ 4 +
        (26) * (X * (1 + y + y ^ 2)) ^ 4 * (u * (1 - y ^ 2)) ^ 2 * (1 + y + y ^ 2) ^ 2 * (1 - y ^ 2) ^ 3 +
        (26) * (X * (1 + y + y ^ 2)) ^ 4 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 2 * (1 - y ^ 2) ^ 2 +
        (4) * (X * (1 + y + y ^ 2)) ^ 5 * (u * (1 - y ^ 2)) ^ 3 * (1 + y + y ^ 2) ^ 1 * (1 - y ^ 2) ^ 2 +
        (12) * (X * (1 + y + y ^ 2)) ^ 5 * (u * (1 - y ^ 2)) ^ 1 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 1 * (1 - y ^ 2) ^ 1 +
        (4) * (X * (1 + y + y ^ 2)) ^ 5 * (t * (1 - y ^ 2) ^ 5) ^ 1 * (1 + y + y ^ 2) ^ 1 * (1 - y ^ 2) ^ 0 +
        (42) * (X * (1 + y + y ^ 2)) ^ 4 * (u * (1 - y ^ 2)) ^ 1 * (1 + y + y ^ 2) ^ 2 * (1 - y ^ 2) ^ 4 +
        (39) * (X * (1 + y + y ^ 2)) ^ 5 * (u * (1 - y ^ 2)) ^ 2 * (1 + y + y ^ 2) ^ 1 * (1 - y ^ 2) ^ 3 +
        (39) * (X * (1 + y + y ^ 2)) ^ 5 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 1 * (1 - y ^ 2) ^ 2 +
        (6) * (X * (1 + y + y ^ 2)) ^ 6 * (u * (1 - y ^ 2)) ^ 3 * (1 + y + y ^ 2) ^ 0 * (1 - y ^ 2) ^ 2 +
        (18) * (X * (1 + y + y ^ 2)) ^ 6 * (u * (1 - y ^ 2)) ^ 1 * (v * (1 - y ^ 2) ^ 3) ^ 1 * (1 + y + y ^ 2) ^ 0 * (1 - y ^ 2) ^ 1 +
        (6) * (X * (1 + y + y ^ 2)) ^ 6 * (t * (1 - y ^ 2) ^ 5) ^ 1 * (1 + y + y ^ 2) ^ 0 * (1 - y ^ 2) ^ 0 := by
      ring
    rw [e, hX, hu, hv, ht]
    ring
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
  · exact h

theorem cn (c : ℤ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff m f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem th1 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X * d⁄dX ℚ f) = (m : ℚ) * coeff m f := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem th2 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ f)) = (m : ℚ) * ((m : ℚ) - 1) * coeff m f := by
  rcases m with _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 - 2 = m := by omega
    rw [e, coeff_derivative, coeff_derivative]
    push_cast
    ring

theorem th3 (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ f))) =
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * coeff m f := by
  rcases m with _ | _ | _ | m
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · simp [coeff_X_pow_mul']
  · rw [coeff_X_pow_mul', if_pos (by omega)]
    have e : m + 1 + 1 + 1 - 3 = m := by omega
    rw [e, coeff_derivative, coeff_derivative, coeff_derivative]
    push_cast
    ring

theorem cP (al be ga de : ℤ) (G : PowerSeries ℚ) (p : ℕ) :
    coeff p ((al : PowerSeries ℚ) * G + (be : PowerSeries ℚ) * (X * d⁄dX ℚ G) +
      (ga : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ G)) +
      (de : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) =
      ((al : ℚ) + be * p + ga * (p * ((p : ℚ) - 1)) + de * (p * ((p : ℚ) - 1) * ((p : ℚ) - 2))) *
        coeff p G := by
  rw [map_add, map_add, map_add, cn, cn, cn, cn, th1, th2, th3]
  ring

theorem D_ofNat (n : ℕ) [n.AtLeastTwo] :
    d⁄dX ℚ (no_index (OfNat.ofNat n) : PowerSeries ℚ) = 0 := by
  have h := (d⁄dX ℚ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)).map_natCast (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

set_option maxHeartbeats 2000000 in
/-- The differential equation for `F = exp(y)`. -/
theorem ode (y : PowerSeries ℚ) (hc : constantCoeff y = 0) (hy : X * (1 + y + y ^ 2) = y) :
    ∀ F : PowerSeries ℚ, F = (exp ℚ).subst y →
      (((0 : ℤ) : PowerSeries ℚ) * F + ((1 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ F) + ((-2 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ F)) + ((0 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ F)))) +
      X * ((((-1 : ℤ) : PowerSeries ℚ) * F + ((4 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ F) + ((-3 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ F)) + ((-2 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ F))))) +
      X * (X * ((((0 : ℤ) : PowerSeries ℚ) * F + ((27 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ F) + ((26 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ F)) + ((4 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ F)))))) +
      X * (X * (X * ((((0 : ℤ) : PowerSeries ℚ) * F + ((42 : ℤ) : PowerSeries ℚ) * (X * d⁄dX ℚ F) + ((39 : ℤ) : PowerSeries ℚ) * (X ^ 2 * d⁄dX ℚ (d⁄dX ℚ F)) + ((6 : ℤ) : PowerSeries ℚ) * (X ^ 3 * d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ F))))))) = 0 := by
  intro F hF
  have hs : HasSubst y := HasSubst.of_constantCoeff_zero' hc
  have hA : ((1 + y + y ^ 2) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [hc] at h'
  have hB : ((1 - y ^ 2) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [hc] at h'
  have hF1 : d⁄dX ℚ F = F * d⁄dX ℚ y := by
    rw [hF, derivative_subst hs, derivative_exp]
  have h1 := congrArg (d⁄dX ℚ) hy
  generalize hu0 : d⁄dX ℚ y = u at h1 hF1
  have hF2 : d⁄dX ℚ (d⁄dX ℚ F) = F * u ^ 2 + F * d⁄dX ℚ u := by
    rw [hF1, Derivation.leibniz, hF1]
    simp only [smul_eq_mul]
    ring
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    derivative_X, smul_eq_mul, nsmul_eq_mul, hu0, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
  have hu : u * (1 - y ^ 2) = (1 + y + y ^ 2) ^ 2 := by
    linear_combination (-(1 + y + y ^ 2)) * h1 + (u * (1 + 2 * y)) * hy
  have h2 := congrArg (d⁄dX ℚ) hu
  generalize hv0 : d⁄dX ℚ u = v at h2 hF2
  have hF3 : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ F)) = F * u ^ 3 + 3 * F * u * v + F * d⁄dX ℚ v := by
    rw [hF2, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hF1, hv0]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hu0, hv0, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at h2
  have hv : v * (1 - y ^ 2) ^ 3 = (-2 * y ^ 9 - 6 * y ^ 8 - 6 * y ^ 7 + 6 * y ^ 6 + 30 * y ^ 5 + 48 * y ^ 4 + 48 * y ^ 3 + 30 * y ^ 2 + 12 * y + 2) := by
    linear_combination (1 - y ^ 2) ^ 2 * h2 +
      (2 * (1 + y + y ^ 2) * (1 + 2 * y) * (1 - y ^ 2) + 2 * y * (u * (1 - y ^ 2) + (1 + y + y ^ 2) ^ 2)) * hu
  have h3 := congrArg (d⁄dX ℚ) hv
  generalize ht0 : d⁄dX ℚ v = t at h3 hF3
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg,
    Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hu0, ht0, D_ofNat,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at h3
  have ht : t * (1 - y ^ 2) ^ 5 = (6 * y ^ 14 + 24 * y ^ 13 + 30 * y ^ 12 - 24 * y ^ 11 - 114 * y ^ 10 - 48 * y ^ 9 + 414 * y ^ 8 + 1224 * y ^ 7 + 1962 * y ^ 6 + 2136 * y ^ 5 + 1686 * y ^ 4 + 960 * y ^ 3 + 384 * y ^ 2 + 96 * y + 12) := by
    linear_combination (1 - y ^ 2) ^ 2 * h3 +
      ((-18 * y ^ 8 - 48 * y ^ 7 - 42 * y ^ 6 + 36 * y ^ 5 + 150 * y ^ 4 + 192 * y ^ 3 + 144 * y ^ 2 + 60 * y + 12) * (1 - y ^ 2) + 6 * y * (v * (1 - y ^ 2) ^ 3)) * hu + (6 * y * (1 + y + y ^ 2) ^ 2) * hv
  have hcore := core X y u v t hy hu hv ht hA hB
  rw [hF3, hF2, hF1]
  push_cast
  linear_combination F * hcore

end A080894Proof

open PowerSeries OMA.S_oeis_a080894 A080894Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := by
  intro M hM n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hc : constantCoeff (X * M : PowerSeries ℚ) = 0 := by simp
  have hy : X * (1 + X * M + (X * M) ^ 2) = X * M := by linear_combination (-X) * hM
  have hode := ode (X * M) hc hy _ rfl
  have h := congrArg (coeff (k + 3)) hode
  rw [map_add, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, cP, cP, cP, cP, map_zero] at h
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e2, e3]
  simp only [a, Nat.factorial_succ]
  push_cast
  push_cast at h
  linear_combination (((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ)) * h
