import OMAStatements.S_mo_482170
import Mathlib

-- Problem: mo-482170, the in-place rational-basis coefficient algorithm for A208832.
-- Upstream: formal-conjectures statements/mo-482170.lean:0 (declaration OMA.S_mo_482170.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `T i = Sum_q row i q X^q`, `w c = (1 - c X)/(1 + c X)` and `B k = w 1 ... w k`. The carry
recursion says `(1 - c X) * carry_c = T i`, and the row recursion says
`X T (i+1) = T i - row i 0 + 2 c X carry_c` with `c = i + 1`; together
`T i - row i 0 * w c = X * w c * T (i+1)`. By induction the remainder
`1/(1 - X) - Sum_{k <= i} a k X^k B k` equals `X^(i+1) B i T i` (`T 0 = 1/(1 - X)`), so the
coefficient of `X^n` in the partial sum up to `n` is that of `1/(1 - X)`, namely `1`. -/

namespace MO482170Aux

open PowerSeries OMA.S_mo_482170

noncomputable def T (i : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (row i)

theorem carry_ser (c : ℕ) (r : ℕ → ℚ) : (1 - C (c : ℚ) * X) * PowerSeries.mk (carry c r) = PowerSeries.mk r := by
  ext q
  rcases q with _ | q
  · simp [carry]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    simp only [coeff_mk, carry]
    ring

theorem row_ser (i : ℕ) : X * T (i + 1) =
    T i - C (row i 0) + X * (C (2 * ((i + 1 : ℕ) : ℚ)) * PowerSeries.mk (carry (i + 1) (row i))) := by
  ext q
  rcases q with _ | q
  · simp [T]
  · rw [map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C,
      if_neg (Nat.add_one_ne_zero q)]
    simp only [T, coeff_mk, row]
    ring

theorem key (i : ℕ) : (1 + C ((i + 1 : ℕ) : ℚ) * X) * T i - C (row i 0) * (1 - C ((i + 1 : ℕ) : ℚ) * X) =
    X * (1 - C ((i + 1 : ℕ) : ℚ) * X) * T (i + 1) := by
  have hr := row_ser i
  have hc := carry_ser (i + 1) (row i)
  have hC2 : (C (2 * ((i + 1 : ℕ) : ℚ)) : ℚ⟦X⟧) = 2 * C ((i + 1 : ℕ) : ℚ) := by
    rw [map_mul, map_ofNat]
  have hT : PowerSeries.mk (row i) = T i := rfl
  rw [hT] at hc
  linear_combination (-(1 - C ((i + 1 : ℕ) : ℚ) * X)) * hr - X * T i * hC2 -
    X * C (2 * ((i + 1 : ℕ) : ℚ)) * hc

theorem step (i : ℕ) : T i - C (row i 0) * weight (i + 1) = X * weight (i + 1) * T (i + 1) := by
  have hk := key i
  have hinv : (1 + C ((i + 1 : ℕ) : ℚ) * X) * (1 + C ((i + 1 : ℕ) : ℚ) * X)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  unfold weight
  linear_combination (1 + C ((i + 1 : ℕ) : ℚ) * X)⁻¹ * hk - T i * hinv

theorem resid (i : ℕ) : PowerSeries.mk (fun _ => (1 : ℚ)) - ∑ k ∈ Finset.range (i + 1), C (a k) * (X : ℚ⟦X⟧) ^ k * basis k =
    X ^ (i + 1) * basis i * T i := by
  induction i with
  | zero =>
    ext q
    rcases q with _ | q
    · simp [T, row, basis, a]
    · simp [T, row, basis, a, coeff_one, coeff_succ_X_mul]
  | succ i ih =>
    have hb : basis (i + 1) = basis i * weight (i + 1) := by
      simp only [basis]
      rw [Finset.prod_range_succ]
    have ha : a (i + 1) = row i 0 := rfl
    have hs := step i
    rw [Finset.sum_range_succ, hb, ha]
    linear_combination ih + X ^ (i + 1) * basis i * hs

theorem solve : ∀ n : ℕ, coeff n
    (∑ k ∈ Finset.range (n + 1), C (a k) * (X : PowerSeries ℚ)^k * basis k) = 1 := by
  intro n
  have h := congrArg (coeff n) (resid n)
  rw [map_sub, coeff_mk, mul_assoc, coeff_X_pow_mul', if_neg (by omega)] at h
  linear_combination -h

end MO482170Aux

theorem OMA.solution : type_of% @OMA.S_mo_482170.main := MO482170Aux.solve
