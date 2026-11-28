import OMAStatements.S_oeis_a372015
import Mathlib

namespace LTS_A372015

open Finset PowerSeries OMA.S_oeis_a372015

noncomputable def Q (a : ℕ → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

theorem qcoeff (a : ℕ → ℕ) (n : ℕ) : coeff n (Q a) = a n := by
  simp [Q]

theorem constant_nat (n : ℕ) : PowerSeries.C (n : ℚ) = (n : PowerSeries ℚ) :=
  map_natCast (PowerSeries.C (R := ℚ)) n

theorem scaled_coeff (p : PowerSeries ℚ) (c : ℚ) (i n : ℕ) :
    coeff n (p * (PowerSeries.C c * X ^ i)) =
      if i ≤ n then coeff (n-i) p * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  split_ifs <;> simp

def weight (r k : ℕ) : ℕ := ((completions r k).map List.prod).sum

theorem sum_products (xs : List (List ℕ)) (k : ℕ) :
    (xs.map (fun x => k * x.prod)).sum = k * (xs.map List.prod).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem weight_step (r k : ℕ) :
    weight (r+1) k = weight r (k+1) + k * weight r 1 := by
  simp only [weight, completions, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.prod_cons, sum_products]

theorem weight_linear (r k : ℕ) : weight r (k+2) + weight r k = 2 * weight r (k+1) := by
  induction r generalizing k with
  | zero => simp [weight, completions] <;> omega
  | succ r ih =>
      rw [weight_step, weight_step, weight_step]
      have h := ih (k+1)
      nlinarith

theorem color_step (n : ℕ) :
    coloredCount (n+3) + coloredCount (n+1) = 3 * coloredCount (n+2) := by
  change weight (n+2) 1 + weight n 1 = 3 * weight (n+1) 1
  rw [weight_step (n+1) 1, weight_step n 2, weight_step n 1]
  have h := weight_linear n 1
  norm_num at h ⊢
  omega

theorem pairs_step (n : ℕ) : pairChoices (n+2) = pairChoices n + n + 1 := by
  unfold pairChoices
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_range_succ (n := n+2), sum_range_succ' (n := n+1)]
  simp only [Nat.sub_self, _root_.min_zero, zero_min, add_zero]
  have h :
      (∑ i ∈ range (n+1), min (i+1) (n+2-(i+1))) =
      ∑ i ∈ range (n+1), (min i (n-i) + 1) := by
    refine sum_congr rfl fun i hi => ?_
    have : i ≤ n := by simpa using hi
    omega
  rw [h, sum_add_distrib]
  simp [add_assoc]

theorem color_series :
    Q coloredCount * (1 - PowerSeries.C 3 * X + X ^ 2) = (1 - X) ^ 2 := by
  have hpoly : (1 - X : PowerSeries ℚ) ^ 2 = 1 - PowerSeries.C 2 * X + X ^ 2 := by
    rw [show PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) from constant_nat 2]
    ring
  rw [hpoly]
  apply PowerSeries.ext
  intro n
  rw [show (1 - PowerSeries.C 3 * X + X^2 : PowerSeries ℚ) =
    1 - PowerSeries.C 3 * X^1 + PowerSeries.C 1 * X^2 by simp]
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, scaled_coeff, qcoeff, coeff_one,
    coeff_X_pow, coeff_X, coeff_C_mul]
  rcases n with _ | _ | _ | n
  · norm_num [coloredCount, compositions, completions]
  · norm_num [coloredCount, compositions, completions]
  · norm_num [coloredCount, compositions, completions]
  · have h : (coloredCount (n+3) : ℚ) + coloredCount (n+1) = 3 * coloredCount (n+2) := by
      exact_mod_cast (color_step n)
    simp
    linarith

theorem arithmetic_series :
    Q (fun n => n+1) * (1 - X)^2 = 1 := by
  have hpoly : (1 - X : PowerSeries ℚ) ^ 2 =
      1 - PowerSeries.C 2 * X ^ 1 + PowerSeries.C 1 * X ^ 2 := by
    rw [show PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) from constant_nat 2]
    simp <;> ring
  rw [hpoly]
  apply PowerSeries.ext
  intro n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, scaled_coeff, qcoeff, coeff_one]
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · simp
    ring

theorem pair_series_first :
    Q pairChoices * (1 - X^2) = Q (fun n => n+1) * X^2 := by
  apply PowerSeries.ext
  intro n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', qcoeff]
  rcases n with _ | _ | n
  · have h : pairChoices 0 = 0 := by decide +kernel
    norm_num [h]
  · have h : pairChoices 1 = 0 := by decide +kernel
    norm_num [h]
  · have h : (pairChoices (n+2) : ℚ) = pairChoices n + (n : ℚ) + 1 := by
      exact_mod_cast (pairs_step n)
    simp
    linarith

theorem pair_series :
    Q pairChoices * ((1 - X)^2 * (1 - X^2)) = X^2 := by
  calc
    _ = (Q pairChoices * (1 - X^2)) * (1 - X)^2 := by ring
    _ = (Q (fun n => n+1) * (1 - X)^2) * X^2 := by rw [pair_series_first]; ring
    _ = _ := by rw [arithmetic_series, one_mul]

theorem total_series :
    Q totalPairs = Q coloredCount * (Q pairChoices * Q coloredCount) := by
  apply PowerSeries.ext
  intro n
  simp [totalPairs, coeff_mul, qcoeff, Nat.cast_sum, Nat.cast_mul]

theorem total_identity :
    Q totalPairs * ((1 + X)^2 * (1 - 3*X + X^2)^2) = X^2 - X^4 := by
  have hne : ((1 - (X : PowerSeries ℚ))^2 * (1 - X^2)) ≠ 0 := by
    intro h
    have ht := congrArg (constantCoeff (R := ℚ)) h
    simp at ht
  apply mul_right_cancel₀ hne
  have hc : Q coloredCount * (1 - 3*X + X^2) = (1-X)^2 := by
    simpa only [show PowerSeries.C (3 : ℚ) = (3 : PowerSeries ℚ) from constant_nat 3] using color_series
  calc
    _ = (Q coloredCount * (1 - 3*X + X^2))^2 *
          (Q pairChoices * ((1 - X)^2 * (1 - X^2))) * (1 + X)^2 := by
        rw [total_series]; ring
    _ = _ := by rw [hc, pair_series]; ring

theorem fib_step (n : ℕ) : (Nat.fib (n+2) : ℚ) = Nat.fib n + Nat.fib (n+1) := by
  exact_mod_cast (Nat.fib_add_two (n := n))

theorem fib_series : Q Nat.fib * (1 - X - X^2) = X := by
  rw [show (1 - X - X^2 : PowerSeries ℚ) =
    1 - PowerSeries.C 1 * X ^ 1 - PowerSeries.C 1 * X ^ 2 by simp]
  apply PowerSeries.ext
  intro n
  simp only [mul_sub, mul_one, map_sub, scaled_coeff, qcoeff, coeff_X]
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · have h := fib_step n
    simp
    linarith

theorem convolution_series : Q fibConvolution = (Q Nat.fib)^2 := by
  rw [pow_two]
  apply PowerSeries.ext
  intro n
  simp [fibConvolution, coeff_mul, qcoeff, Nat.cast_sum, Nat.cast_mul]

theorem convolution_identity : Q fibConvolution * (1 - X - X^2)^2 = X^2 := by
  rw [convolution_series, ← mul_pow, fib_series]

theorem convolution_step (n : ℕ) :
    (fibConvolution (n+4) : ℚ) = 2 * fibConvolution (n+3) + fibConvolution (n+2) -
      2 * fibConvolution (n+1) - fibConvolution n := by
  have h := congrArg (coeff (R := ℚ) (n+4)) convolution_identity
  have hp : (1 - X - X^2 : PowerSeries ℚ)^2 =
      1 - PowerSeries.C 2 * X^1 - PowerSeries.C 1 * X^2 +
        PowerSeries.C 2 * X^3 + PowerSeries.C 1 * X^4 := by
    rw [show PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) from constant_nat 2]
    simp <;> ring
  rw [hp] at h
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, scaled_coeff, qcoeff, coeff_X_pow] at h
  simp at h
  linarith

theorem total_step (n : ℕ) :
    (totalPairs (n+6) : ℚ) = 4 * totalPairs (n+5) - 10 * totalPairs (n+3) +
      4 * totalPairs (n+1) - totalPairs n := by
  have h := congrArg (coeff (R := ℚ) (n+6)) total_identity
  have hp : ((1 + X)^2 * (1 - 3*X + X^2)^2 : PowerSeries ℚ) =
      1 - PowerSeries.C 4 * X^1 + PowerSeries.C 10 * X^3 -
        PowerSeries.C 4 * X^5 + PowerSeries.C 1 * X^6 := by
    rw [show PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) from constant_nat 4,
      show PowerSeries.C (10 : ℚ) = (10 : PowerSeries ℚ) from constant_nat 10]
    simp <;> ring
  rw [hp] at h
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, scaled_coeff, qcoeff, coeff_X_pow] at h
  simp at h
  linarith

def product (n : ℕ) : ℕ := Nat.fib n * fibConvolution n

theorem product_step (n : ℕ) :
    (product (n+6) : ℚ) = 4 * product (n+5) - 10 * product (n+3) +
      4 * product (n+1) - product n := by
  simp only [product, Nat.cast_mul, fib_step (n+4), fib_step (n+3), fib_step (n+2),
    fib_step (n+1), fib_step n,
    convolution_step (n+2), convolution_step (n+1), convolution_step n]
  ring

theorem identity (n : ℕ) : totalPairs n = product n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> decide +kernel
      · apply Nat.cast_injective (R := ℚ)
        rw [show n = (n-6)+6 by omega, total_step, product_step]
        rw [ih ((n-6)+5) (by omega), ih ((n-6)+3) (by omega),
          ih ((n-6)+1) (by omega), ih (n-6) (by omega)]

end LTS_A372015

open OMA.S_oeis_a372015 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372015.main := by
  intro n
  exact LTS_A372015.identity (n+1)
