import OMAStatements.S_oeis_a006502
import Mathlib

namespace OMA.ProofA006502

open OMA.S_oeis_a006502
section

open Polynomial

lemma coeff_step (n k : ℕ) :
    (R (n+2)).coeff (k+2) =
      ((n : ℤ) + 2 - (k+1 : ℕ)) * (R (n+1)).coeff (k+1) +
      ((k : ℤ) + 2) * (R (n+1)).coeff (k+2) +
      (R n).coeff (k+2) - 2 * (R n).coeff (k+1) + (R n).coeff k := by
  have hpoly : R (n+2) =
      C ((n : ℤ)+2) * (X * R (n+1)) + X * (R (n+1)).derivative -
      X * (X * (R (n+1)).derivative) + R n - C 2 * (X * R n) + X * (X * R n) := by
    rw [R]
    simp only [map_ofNat]
    ring
  rw [hpoly]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_add,
    Nat.cast_one]
  ring

lemma outside : ∀ n k : ℕ, n < k → (R n).coeff k = 0
  | 0, k, hk => by simp [R, Polynomial.coeff_one, show k ≠ 0 by omega]
  | 1, k, hk => by simp [R, Polynomial.coeff_X, show (1 : ℕ) ≠ k by omega]
  | n+2, k, hk => by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m+2 := ⟨k-2, by omega⟩
    simp only [coeff_step,
      outside (n+1) (m+1) (by omega), outside (n+1) (m+2) (by omega),
      outside n (m+2) (by omega), outside n (m+1) (by omega), outside n m (by omega),
      mul_zero, zero_add, sub_zero]

noncomputable def leading (n : ℕ) : ℤ := (R n).coeff n
noncomputable def middle (n : ℕ) : ℤ := (R (n+1)).coeff n

lemma leading_step (n : ℕ) : leading (n+2) = leading (n+1) + leading n := by
  unfold leading
  rw [coeff_step]
  simp only [outside (n+1) (n+2) (by omega), outside n (n+2) (by omega),
    outside n (n+1) (by omega), mul_zero, add_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  ring

lemma middle_step (n : ℕ) :
    middle (n+2) = 2*middle (n+1) + middle n + ((n : ℤ)+2)*leading (n+2) - 2*leading (n+1) := by
  have h := coeff_step (n+1) n
  rw [outside (n+1) (n+2) (by omega)] at h
  simp only [leading, middle]
  push_cast at h
  linear_combination h

lemma diagonal_step (n : ℕ) :
    a (n+2) = 3*a (n+1) + a n + ((n : ℤ)+2)*middle (n+2) - 2*middle (n+1) + leading (n+2) := by
  have h := coeff_step (n+2) n
  simp only [a, leading, middle]
  push_cast at h
  linear_combination h

lemma bases : leading 0 = 1 ∧ leading 1 = 1 ∧ middle 0 = 0 ∧ middle 1 = -1 ∧ a 0 = 1 ∧ a 1 = 3 := by
  have h2 : R 2 = 1 - X + 2*X^2 := by
    norm_num [R, Polynomial.derivative_X]
    ring
  have hd2 : derivative (1 - X + 2*X^2 : Polynomial ℤ) = -1 + 4*X := by
    rw [show (2 : Polynomial ℤ) = C (2 : ℤ) by simp]
    simp only [derivative_add, derivative_sub, derivative_one, derivative_X,
      derivative_C_mul, derivative_X_pow, map_ofNat, pow_one]
    norm_num <;> ring
  have h3 : R 3 = 3*X + 3*X^3 := by
    rw [R, h2, hd2, show R 1 = (X : Polynomial ℤ) by rfl]
    norm_num [map_ofNat] <;> ring
  simp only [leading, middle, a, h2, h3]
  norm_num [R, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_one]

end

set_option maxHeartbeats 2000000 in
lemma denominator (n : ℕ) :
    a (n+12) - 10*a (n+11) + 34*a (n+10) - 32*a (n+9) - 54*a (n+8) + 94*a (n+7) + 50*a (n+6) - 94*a (n+5) - 54*a (n+4) + 32*a (n+3) + 34*a (n+2) + 10*a (n+1) + a n = 0 := by
  have a10 := diagonal_step (n+10)
  have a9 := diagonal_step (n+9)
  have a8 := diagonal_step (n+8)
  have a7 := diagonal_step (n+7)
  have a6 := diagonal_step (n+6)
  have a5 := diagonal_step (n+5)
  have a4 := diagonal_step (n+4)
  have a3 := diagonal_step (n+3)
  have a2 := diagonal_step (n+2)
  have a1 := diagonal_step (n+1)
  have a0 := diagonal_step n
  have middle10 := middle_step (n+10)
  have middle9 := middle_step (n+9)
  have middle8 := middle_step (n+8)
  have middle7 := middle_step (n+7)
  have middle6 := middle_step (n+6)
  have middle5 := middle_step (n+5)
  have middle4 := middle_step (n+4)
  have middle3 := middle_step (n+3)
  have middle2 := middle_step (n+2)
  have middle1 := middle_step (n+1)
  have leading10 := leading_step (n+10)
  have leading9 := leading_step (n+9)
  have leading8 := leading_step (n+8)
  have leading7 := leading_step (n+7)
  have leading6 := leading_step (n+6)
  have leading5 := leading_step (n+5)
  have leading4 := leading_step (n+4)
  have leading3 := leading_step (n+3)
  have leading2 := leading_step (n+2)
  push_cast at *
  -- Eliminate high indices from each of the three diagonals.
  linear_combination
    (1) * a10 + (-7) * a9 + (14) * a8 +
    (3) * a7 + (-31) * a6 + (4) * a5 +
    (31) * a4 + (3) * a3 + (-14) * a2 +
    (-7) * a1 + (-1) * a0 + (12 + (n : ℤ)) * middle10 +
    (-55 - 5*(n : ℤ)) * middle9 + (56 + 5*(n : ℤ)) * middle8 + (56 + 8*(n : ℤ)) * middle7 +
    (-86 - 10*(n : ℤ)) * middle6 + (-26 - 8*(n : ℤ)) * middle5 + (40 + 5*(n : ℤ)) * middle4 +
    (7 + 5*(n : ℤ)) * middle3 + (-8 + (n : ℤ)) * middle2 + (-2) * middle1 +
    (145 + 24*(n : ℤ) + (n : ℤ)^2) * leading10 + (-491 - 88*(n : ℤ) - 4*(n : ℤ)^2) * leading9 + (338 + 52*(n : ℤ) + 2*(n : ℤ)^2) * leading8 +
    (242 + 82*(n : ℤ) + 6*(n : ℤ)^2) * leading7 + (-251 - 48*(n : ℤ) - 2*(n : ℤ)^2) * leading6 + (-15 - 28*(n : ℤ) - 4*(n : ℤ)^2) * leading5 +
    (57 + 10*(n : ℤ) - (n : ℤ)^2) * leading4 + (4*(n : ℤ)) * leading3 + (-3) * leading2

open PowerSeries

set_option maxHeartbeats 2400000 in
lemma generating :
    (X^2+3*X-1)*(X^2+2*X-1)^2*(X^2+X-1)^3 * mk a =
      (1-7*X+18*X^2-10*X^3+5*X^4-15*X^5-39*X^6-20*X^7-3*X^8 : PowerSeries ℤ) := by
  let f := PowerSeries.mk a
  change (X^2+3*X-1)*(X^2+2*X-1)^2*(X^2+X-1)^3 * f = _
  have he : (X^2+3*X-1)*(X^2+2*X-1)^2*(X^2+X-1)^3 * f =
      f - (C (10 : ℤ)*f)*X + (C (34 : ℤ)*f)*X^2 - (C (32 : ℤ)*f)*X^3 - (C (54 : ℤ)*f)*X^4 + (C (94 : ℤ)*f)*X^5 +
        (C (50 : ℤ)*f)*X^6 - (C (94 : ℤ)*f)*X^7 - (C (54 : ℤ)*f)*X^8 + (C (32 : ℤ)*f)*X^9 + (C (34 : ℤ)*f)*X^10 +
        (C (10 : ℤ)*f)*X^11 + f*X^12 := by
    simp only [map_ofNat]
    ring
  have hright : (1-7*X+18*X^2-10*X^3+5*X^4-15*X^5-39*X^6-20*X^7-3*X^8 : PowerSeries ℤ) =
      1-X*C (7 : ℤ)+X^2*C (18 : ℤ)-X^3*C (10 : ℤ)+X^4*C (5 : ℤ)-X^5*C (15 : ℤ)-
        X^6*C (39 : ℤ)-X^7*C (20 : ℤ)-X^8*C (3 : ℤ) := by
    simp only [map_ofNat]
    ring
  rw [he, hright]
  apply PowerSeries.ext
  intro n
  have shift (q : PowerSeries ℤ) : coeff n (q*X) = if 1 ≤ n then coeff (n-1) q else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_mul_X_pow' q 1 n
  dsimp [f]
  simp only [map_add, map_sub, shift, coeff_mul_X_pow', coeff_C_mul, coeff_mul_C, coeff_mk, coeff_X_pow,
    coeff_one, coeff_X]
  obtain ⟨u0,u1,v0,v1,w0,w1⟩ := bases
  have u2 : leading 2 = 2 := by
    have h := leading_step 0
    norm_num [u1, u0] at h
    exact h
  have v2 : middle 2 = 0 := by
    have h := middle_step 0
    norm_num [v1, v0, u2, u1] at h
    exact h
  have w2 : a 2 = 14 := by
    have h := diagonal_step 0
    norm_num [w1, w0, v2, v1, u2] at h
    exact h
  have u3 : leading 3 = 3 := by
    have h := leading_step 1
    norm_num [u2, u1] at h
    exact h
  have v3 : middle 3 = 4 := by
    have h := middle_step 1
    norm_num [v2, v1, u3, u2] at h
    exact h
  have w3 : a 3 = 60 := by
    have h := diagonal_step 1
    norm_num [w2, w1, v3, v2, u3] at h
    exact h
  have u4 : leading 4 = 5 := by
    have h := leading_step 2
    norm_num [u3, u2] at h
    exact h
  have v4 : middle 4 = 22 := by
    have h := middle_step 2
    norm_num [v3, v2, u4, u3] at h
    exact h
  have w4 : a 4 = 279 := by
    have h := diagonal_step 2
    norm_num [w3, w2, v4, v3, u4] at h
    exact h
  have u5 : leading 5 = 8 := by
    have h := leading_step 3
    norm_num [u4, u3] at h
    exact h
  have v5 : middle 5 = 78 := by
    have h := middle_step 3
    norm_num [v4, v3, u5, u4] at h
    exact h
  have w5 : a 5 = 1251 := by
    have h := diagonal_step 3
    norm_num [w4, w3, v5, v4, u5] at h
    exact h
  have u6 : leading 6 = 13 := by
    have h := leading_step 4
    norm_num [u5, u4] at h
    exact h
  have v6 : middle 6 = 240 := by
    have h := middle_step 4
    norm_num [v5, v4, u6, u5] at h
    exact h
  have w6 : a 6 = 5329 := by
    have h := diagonal_step 4
    norm_num [w5, w4, v6, v5, u6] at h
    exact h
  have u7 : leading 7 = 21 := by
    have h := leading_step 5
    norm_num [u6, u5] at h
    exact h
  have v7 : middle 7 = 679 := by
    have h := middle_step 5
    norm_num [v6, v5, u7, u6] at h
    exact h
  have w7 : a 7 = 21532 := by
    have h := diagonal_step 5
    norm_num [w6, w5, v7, v6, u7] at h
    exact h
  have u8 : leading 8 = 34 := by
    have h := leading_step 6
    norm_num [u7, u6] at h
    exact h
  have v8 : middle 8 = 1828 := by
    have h := middle_step 6
    norm_num [v7, v6, u8, u7] at h
    exact h
  have w8 : a 8 = 83225 := by
    have h := diagonal_step 6
    norm_num [w7, w6, v8, v7, u8] at h
    exact h
  have u9 : leading 9 = 55 := by
    have h := leading_step 7
    norm_num [u8, u7] at h
    exact h
  have v9 : middle 9 = 4762 := by
    have h := middle_step 7
    norm_num [v8, v7, u9, u8] at h
    exact h
  have w9 : a 9 = 310464 := by
    have h := diagonal_step 7
    norm_num [w8, w7, v9, v8, u9] at h
    exact h
  have u10 : leading 10 = 89 := by
    have h := leading_step 8
    norm_num [u9, u8] at h
    exact h
  have v10 : middle 10 = 12132 := by
    have h := middle_step 8
    norm_num [v9, v8, u10, u9] at h
    exact h
  have w10 : a 10 = 1126502 := by
    have h := diagonal_step 8
    norm_num [w9, w8, v10, v9, u10] at h
    exact h
  have u11 : leading 11 = 144 := by
    have h := leading_step 9
    norm_num [u10, u9] at h
    exact h
  have v11 : middle 11 = 30432 := by
    have h := middle_step 9
    norm_num [v10, v9, u11, u10] at h
    exact h
  have w11 : a 11 = 4000602 := by
    have h := diagonal_step 9
    norm_num [w10, w9, v11, v10, u11] at h
    exact h
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals
    first
    | have h := denominator n
      simp only [
        if_pos (show 1 ≤ n+12 by omega), if_pos (show 2 ≤ n+12 by omega),
        if_pos (show 3 ≤ n+12 by omega), if_pos (show 4 ≤ n+12 by omega),
        if_pos (show 5 ≤ n+12 by omega), if_pos (show 6 ≤ n+12 by omega),
        if_pos (show 7 ≤ n+12 by omega), if_pos (show 8 ≤ n+12 by omega),
        if_pos (show 9 ≤ n+12 by omega), if_pos (show 10 ≤ n+12 by omega),
        if_pos (show 11 ≤ n+12 by omega), if_pos (show 12 ≤ n+12 by omega),
        if_neg (show n+12 ≠ 0 by omega), if_neg (show n+12 ≠ 1 by omega),
        if_neg (show n+12 ≠ 2 by omega), if_neg (show n+12 ≠ 3 by omega),
        if_neg (show n+12 ≠ 4 by omega), if_neg (show n+12 ≠ 5 by omega),
        if_neg (show n+12 ≠ 6 by omega), if_neg (show n+12 ≠ 7 by omega),
        if_neg (show n+12 ≠ 8 by omega), zero_mul, mul_zero, add_zero, sub_zero]
      exact h
    | norm_num [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11]

end OMA.ProofA006502

open OMA.ProofA006502 in
theorem OMA.solution : type_of% @OMA.S_oeis_a006502.main := generating
