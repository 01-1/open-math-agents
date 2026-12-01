import OMAStatements.S_mo_359303
import Mathlib

/-!
Shorter disproof of the statement and first solve formalized by @xor2k.

Let `U` and `W` be nonnegative smooth bumps with values in `[0,1]`, with `W = 1`
on a neighborhood of the support of `U`. Then `V = 2U - 3W ≤ 0` and `U' W' = 0`.
With `c(t) = max(t,0)`, the pairs `(U, 0)` and `(U,V)` give `-∫ (U')²` and
`∫ (U')²`, respectively. The integral is positive because `U` is nonconstant.
-/

open Filter Set MeasureTheory OMA.S_mo_359303
open scoped Topology

namespace OMA.P359303Compact

private noncomputable def U : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def W : ContDiffBump (0 : ℝ) :=
  ⟨3, 4, by norm_num, by norm_num⟩

private noncomputable def V (x : ℝ) : ℝ := 2*U x - 3*W x

private theorem compactH1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    InH1 f (deriv f) := by
  have hc : Continuous (deriv f) := hf.continuous_deriv_one
  have hd := hf.differentiable one_ne_zero
  exact ⟨hf.continuous.memLp_of_hasCompactSupport hs,
    hc.memLp_of_hasCompactSupport hs.deriv,
    fun a b => (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd.differentiableAt.hasDerivAt) (hc.intervalIntegrable _ _)).symm⟩

private theorem V_nonpos (x : ℝ) : V x ≤ 0 := by
  by_cases hx : dist x (0 : ℝ) < 3
  · have hW : W x = 1 := W.one_of_mem_closedBall hx.le
    unfold V
    rw [hW]
    linarith [W.nonneg' x, U.le_one (x := x)]
  · have hU : U x = 0 := U.zero_of_le_dist
      ((by norm_num : (2 : ℝ) ≤ 3).trans (not_lt.mp hx))
    simp [V, hU, W.nonneg' x]

private theorem derivative_product (x : ℝ) :
    deriv (U : ℝ → ℝ) x * deriv (W : ℝ → ℝ) x = 0 := by
  by_cases hx : dist x (0 : ℝ) < 3
  · have h := (W.eventuallyEq_one_of_mem_ball (x := x) hx).deriv_eq
    rw [show deriv (W : ℝ → ℝ) x = 0 by simpa only [Pi.one_def, deriv_const] using h, mul_zero]
  · have hU : x ∉ tsupport (U : ℝ → ℝ) := by
      rw [U.tsupport_eq, Metric.mem_closedBall]
      exact fun he => hx (he.trans_lt (by norm_num : (2 : ℝ) < 3))
    rw [deriv_of_notMem_tsupport hU, zero_mul]

private theorem slope_energy (hu : InH1 (U : ℝ → ℝ) (deriv U)) :
    0 < ∫ x, deriv (U : ℝ → ℝ) x ^ 2 := by
  have hD : Continuous (deriv (U : ℝ→ℝ)) := (U.contDiff (n := 1)).continuous_deriv_one
  have hi := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).1 hu.2.1
  have hU0 : U 0 = 1 := U.one_of_mem_closedBall (by
    simp [U])
  have hU2 : U 2 = 0 := U.zero_of_le_dist (by norm_num [U, Real.dist_eq])
  have he : ∃ t, deriv (U : ℝ→ℝ) t ≠ 0 := by
    by_contra! h
    have H := hu.2.2 0 2
    rw [hU2, hU0] at H
    simp [h] at H
  obtain ⟨t, ht⟩ := he
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi]
  exact (hD.pow 2).isOpen_support.measure_pos volume ⟨t, pow_ne_zero 2 ht⟩

end OMA.P359303Compact

open OMA.P359303Compact in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359303.main) := by
  intro h
  let c : ℝ → ℝ := fun x => max x 0
  let z : ℝ → ℝ := fun _ => 0
  let D := deriv (U : ℝ → ℝ)
  let E := deriv V
  have hu : InH1 (U : ℝ → ℝ) D := compactH1 U.contDiff U.hasCompactSupport
  have hv : InH1 V E := compactH1
    ((contDiff_const.mul (U.contDiff (n := 1))).sub
      (contDiff_const.mul (W.contDiff (n := 1))))
    ((U.hasCompactSupport.mul_left (f := fun _ => 2)).sub
      (W.hasCompactSupport.mul_left (f := fun _ => 3)))
  have hz : InH1 z z := ⟨MemLp.zero, MemLp.zero, by simp [z]⟩
  have huc : c ∘ (U : ℝ → ℝ) = U := funext fun x => max_eq_left U.nonneg
  have hzc : c ∘ z = z := by funext x; simp [c, z]
  have hvc : c ∘ V = z := funext fun x => max_eq_right (V_nonpos x)
  have hI := slope_energy hu
  rcases h c (fun _ _ hle => max_le_max hle le_rfl) ⟨1, Lp.lipschitzWith_pos_part⟩ (by simp [c]) with h₁ | h₂
  · have H := h₁ (U : ℝ → ℝ) D z z D z hu hz (huc.symm ▸ hu) (hzc.symm ▸ hz)
    have he : pairing D z D z = -(∫ x, D x ^ 2) := by simp [pairing, z, pow_two]
    rw [he] at H
    linarith
  · have H := h₂ (U : ℝ → ℝ) D V E D z hu hv (huc.symm ▸ hu) (hvc.symm ▸ hz)
    have he (x : ℝ) : E x = 2*D x-3*deriv (W : ℝ→ℝ) x :=
      ((((U.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt.const_mul 2).sub
        (((W.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt.const_mul 3)).deriv
    have ea : (fun x => (D x-z x)*(D x-E x)) = fun x => -(D x^2) := by
      funext x
      rw [he x]
      change (D x-0)*(D x-(2*D x-3*deriv (W : ℝ→ℝ) x)) = -(D x^2)
      linear_combination 3*derivative_product x
    rw [pairing, ea, integral_neg, neg_neg] at H
    linarith
