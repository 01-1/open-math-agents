import OMAStatements.S_oeis_a352650
import Mathlib

namespace LTS_A352650

open Finset Polynomial OMA.S_oeis_a352650

theorem tstep (n k : ℕ) (h : k ≤ n + 1) :
    T (n + 1) k = ((n : ℚ) + 1) * T n k + (-1)^(n + 1 - k) := by
  simp only [T, if_pos h]

theorem tzero (n k : ℕ) (h : n < k) : T n k = 0 := by
  cases n with
  | zero => simp [T, show k ≠ 0 by omega]
  | succ n => simp [T, show ¬ k ≤ n + 1 by omega]

theorem tdiag (n : ℕ) : T n n = 1 := by
  cases n with
  | zero => simp [T]
  | succ n => simp [tstep n (n + 1) le_rfl, tzero n (n + 1) (by omega)]

theorem shifted_step (r k : ℕ) :
    T (r + 1 + k) k = ((r : ℚ) + k + 1) * T (r + k) k + (-1)^(r + 1) := by
  rw [show r + 1 + k = r + k + 1 by omega, tstep _ _ (by omega),
    show r + k + 1 - k = r + 1 by omega, Nat.cast_add]

theorem eval_step (r : ℕ) (x : ℚ) : (R (r + 1)).eval x = 1 + x * (R r).eval (x + 1) := by
  unfold R
  simp only [eval_finsetSum]
  rw [sum_range_succ' (n := r + 1)]
  simp only [ascPochhammer_zero, eval_one, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp,
    eval_add, mul_sum]
  exact add_comm _ _

theorem eval_identity (r k : ℕ) :
    T (r + k) k = (-1)^r * (R r).eval (-(r : ℚ) - k) := by
  induction r with
  | zero => simp [tdiag, R]
  | succ r ih =>
      rw [shifted_step, eval_step, pow_succ, ih]
      push_cast
      rw [show -((r : ℚ) + 1) - k + 1 = -(r : ℚ) - k by ring]
      ring

theorem degree_bound (r : ℕ) : (R r).natDegree ≤ r := by
  unfold R
  apply natDegree_sum_le_of_forall_le
  intro j hj
  simpa using hj

theorem coefficients (n k : ℕ) (hk : k ≤ n) :
    T n k = ∑ i ∈ range (n-k+1), (-1 : ℚ)^(n+k+i) * B (n-k) i * (n:ℚ)^i := by
  have h := eval_identity (n - k) k
  rw [Nat.sub_add_cancel hk] at h
  have hcast : ((n - k : ℕ) : ℚ) + k = n := by
    exact_mod_cast Nat.sub_add_cancel hk
  rw [show -((n - k : ℕ) : ℚ) - k = -(n : ℚ) by linarith,
    eval_eq_sum_range' (Nat.lt_succ_of_le (degree_bound (n - k))), mul_sum] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  unfold B
  rw [neg_pow]
  rw [show n + k + i = (n - k) + i + 2 * k by omega, pow_add, pow_add, pow_mul]
  norm_num
  ring

def weight (k i : ℕ) : ℚ := T (i + k) k * k / ((i : ℚ) + k - 1)

theorem weight_one (k : ℕ) (hk : 0 < k) : weight k 1 = k := by
  have h : (k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  unfold weight
  rw [show (1 : ℕ) + k = 0 + 1 + k by omega, shifted_step]
  norm_num [tdiag, h]

theorem weight_step (r k : ℕ) :
    weight k (r + 2) = (T (r + 1 + k) k + T (r + k) k) * k := by
  unfold weight
  push_cast
  have h : (r : ℚ) + 2 + k - 1 ≠ 0 := by
    have hr : 0 ≤ (r : ℚ) := by positivity
    have hk : 0 ≤ (k : ℚ) := by positivity
    linarith
  apply (div_eq_iff h).mpr
  have h1 := shifted_step r k
  have h2 := shifted_step (r + 1) k
  push_cast at h2
  rw [pow_succ (-1 : ℚ) (r + 1)] at h2
  linear_combination (k : ℚ) * (h2 + h1)

def alt (k r : ℕ) : ℚ :=
  ∑ i ∈ Icc 1 (r + 1), (-1)^(r + 1 - i) * weight k i

theorem alt_step (k r : ℕ) : alt k (r + 1) = weight k (r + 2) - alt k r := by
  unfold alt
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1 + 1)]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hsum :
      (∑ i ∈ Icc 1 (r + 1), (-1 : ℚ)^(r + 1 + 1 - i) * weight k i) =
        -(∑ i ∈ Icc 1 (r + 1), (-1 : ℚ)^(r + 1 - i) * weight k i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [show r + 1 + 1 - i = (r + 1 - i) + 1 by
      have := (mem_Icc.mp hi).2
      omega, pow_succ]
    ring
  rw [hsum]
  ring

theorem alt_identity (k : ℕ) (hk : 0 < k) (r : ℕ) :
    alt k r = T (r+k) k * k := by
  induction r with
  | zero => simp [alt, weight_one, hk, tdiag]
  | succ r ih => rw [alt_step, weight_step, ih]; ring

def U (k r : ℕ) : ℚ := T r 0 + ∑ i ∈ Icc 1 r, T r i * weight k i

theorem convolution_step (k r : ℕ) :
    U k (r + 1) = ((r : ℚ) + 1) * U k r + (-1)^(r + 1) + alt k r := by
  unfold U alt
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), tdiag, one_mul, tstep _ _ (by omega)]
  simp only [Nat.sub_zero]
  have hconv :
      (∑ i ∈ Icc 1 r, T (r + 1) i * weight k i) =
        ((r : ℚ) + 1) * (∑ i ∈ Icc 1 r, T r i * weight k i) +
          ∑ i ∈ Icc 1 r, (-1 : ℚ)^(r + 1 - i) * weight k i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [tstep _ _ (by have := (mem_Icc.mp hi).2; omega)]
    ring
  rw [hconv, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]
  simp only [Nat.sub_self, pow_zero, one_mul]
  ring

theorem convolution (k : ℕ) (hk : 0 < k) (r : ℕ) : T (r+k) k = U k r := by
  induction r with
  | zero => simp [U, T, tdiag]
  | succ r ih =>
      rw [shifted_step, convolution_step, alt_identity k hk, ← ih]
      ring

end LTS_A352650

open OMA.S_oeis_a352650 in
theorem OMA.solution : type_of% @OMA.S_oeis_a352650.main := by
  refine ⟨LTS_A352650.coefficients, ?_⟩
  intro n k hk hkn
  have h := LTS_A352650.convolution k hk (n-k)
  rw [Nat.sub_add_cancel hkn] at h
  rw [h]
  unfold LTS_A352650.U LTS_A352650.weight
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)
