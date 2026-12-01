import OMAStatements.S_mo_12310
import Mathlib
open Finset Polynomial
open scoped BigOperators
open OMA.S_mo_12310
private theorem expandSigns {b : ℕ} (d : Fin b → ℕ) (k m : ℕ) :
 ((X^k * ∏ j : Fin b, (1 + C ((-1:ℤ)^(d j)) * X)) : ℤ[X]).coeff m =
 ∑ B ∈ (univ : Finset (Fin b)).powerset, if k+B.card=m then (-1:ℤ)^(∑ j ∈ B, d j) else 0 := by
 rw [prod_one_add, Finset.mul_sum, finsetSum_coeff]
 apply sum_congr rfl
 intro B _
 rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, prod_const]
 rw [show X^k * (C ((-1:ℤ) ^ ∑ j ∈ B, d j) * X^B.card) = C ((-1:ℤ) ^ ∑ j ∈ B, d j) * X^(k+B.card) by rw [pow_add]; ring, coeff_C_mul_X_pow]
 simp only [eq_comm (a := m)]

theorem OMA.solution : type_of% @OMA.S_mo_12310.main := by
 intro a b m _ E
 have h (A : Finset (Fin a)) := expandSigns (fun _ : Fin b => 0) A.card m
 simp only [pow_zero, map_one, one_mul, prod_const, card_univ, Fintype.card_fin, sum_const_zero] at h
 have hh (A : Finset (Fin a)) : ((X^A.card * ((1+X)^b - ∏ j : Fin b, (1 + C ((-1:ℤ)^(deg E A j)) * X)) : ℤ[X]).coeff m) = ∑ B ∈ (univ : Finset (Fin b)).powerset, (if A.card+B.card=m ∧ Odd (∑ j ∈ B, deg E A j) then (1:ℤ) else 0)*2 := by
  rw [mul_sub, coeff_sub, h, expandSigns, ← sum_sub_distrib]
  apply sum_congr rfl
  intro B _
  by_cases he : A.card+B.card=m <;> by_cases ho : Odd (∑ j ∈ B, deg E A j)
  · simp [he, ho, ho.neg_one_pow]
  · have hv := (Nat.not_odd_iff_even.mp ho).neg_one_pow (α := ℤ)
    simp [he, ho, hv]
  · simp [he]
  · simp [he]
 simp_rw [hh, ← Finset.sum_mul]
 omega
