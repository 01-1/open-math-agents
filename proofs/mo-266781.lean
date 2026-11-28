import OMAStatements.S_mo_266781
import Mathlib

open Finset Polynomial OMA.S_mo_266781

private theorem constant_result (n : ℕ) : alternating n (fun _ => 1) = (-1 : ℂ)^n := by
  let q : ℂ[X] := X+1
  have ht : -q+1 = -(X : ℂ[X]) := by dsimp [q]; ring
  have he := congrArg (fun p : ℂ[X] => p.coeff n)
    (congrArg (fun p : ℂ[X] => q^n * p^n) ht)
  change (q^n*(-q+1)^n).coeff n = (q^n*(-(X : ℂ[X]))^n).coeff n at he
  rw [add_pow (-q) (1 : ℂ[X]) n, Finset.mul_sum, Polynomial.finsetSum_coeff] at he
  have hterm (k : ℕ) :
      (q^n * ((-q)^k * 1^(n-k) * (n.choose k : ℂ[X]))).coeff n =
        (-1 : ℂ)^k * (weight n k : ℂ) := by
    have hpoly :
        q^n * ((-q)^k * 1^(n-k) * (n.choose k : ℂ[X])) =
          C (((-1 : ℂ)^k)*(n.choose k : ℂ)) * q^(n+k) := by
      simp only [one_pow, mul_one, map_mul, map_pow, map_neg, C_1, C_eq_natCast]
      rw [show -q = (-1 : ℂ[X])*q by simp, mul_pow, pow_add]
      ring
    rw [hpoly, coeff_C_mul]
    change (-1 : ℂ)^k * (n.choose k : ℂ) * (((X : ℂ[X])+1)^(n+k)).coeff n = _
    rw [coeff_X_add_one_pow, Nat.choose_symm_add]
    simp only [weight, Nat.cast_mul]
    ring
  have hone : (q^n*(-(X : ℂ[X]))^n).coeff n = (-1 : ℂ)^n := by
    rw [show -(X : ℂ[X]) = C (-1) * X by simp, mul_pow, ← map_pow]
    rw [show q^n*(C ((-1 : ℂ)^n)*X^n) = C ((-1 : ℂ)^n)*(X^n*q^n) by ring]
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    simp [q, coeff_X_add_one_pow]
  simpa only [hterm, hone, alternating, mul_one] using he

private theorem difference (n : ℕ) (g h : ℕ → ℂ) :
    alternating n g - alternating n h =
      ∑ k ∈ range (n+1), (-1 : ℂ)^k * (weight n k : ℂ) * (g k - h k) := by
  simp only [alternating, mul_sub, Finset.sum_sub_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_266781.main := by
  intro n
  refine ⟨constant_result n, ?_, ?_⟩
  · have hsum : ∑ k ∈ range (n+1), (n.choose k : ℝ) = 2^n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [← hsum]
    apply Finset.sum_le_sum
    intro k hk
    have hp : 0 < (n+k).choose k := Nat.choose_pos (by omega)
    exact_mod_cast Nat.le_mul_of_pos_left (n.choose k) hp
  · intro δ hδ
    constructor
    · intro g h hh
      rw [difference]
      calc
        _ ≤ ∑ k ∈ range (n+1), ‖(-1 : ℂ)^k * (weight n k : ℂ) * (g k-h k)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ k ∈ range (n+1), δ * (weight n k : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_left (hh k (by simpa using hk)) (Nat.cast_nonneg (weight n k))
        _ = _ := by rw [weightSum, Finset.mul_sum]
    · let g (k : ℕ) : ℂ := 1 + (-1 : ℂ)^k * (δ : ℂ)
      refine ⟨g, ?_, ?_⟩
      · intro k hk
        simp [g, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      · rw [difference]
        have he : (∑ k ∈ range (n+1), (-1 : ℂ)^k * (weight n k : ℂ) * (g k - 1)) =
            ((δ * weightSum n : ℝ) : ℂ) := by
          rw [weightSum, Finset.mul_sum]
          push_cast
          apply Finset.sum_congr rfl
          intro k hk
          have hs : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by rw [← mul_pow]; simp
          calc
            _ = ((-1 : ℂ)^k * (-1 : ℂ)^k) * ((δ : ℂ) * (weight n k : ℂ)) := by dsimp [g]; ring
            _ = _ := by rw [hs, one_mul]
        rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg hδ (by unfold weightSum; positivity)