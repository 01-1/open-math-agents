import OMAStatements.S_mo_190560
import Mathlib
open Filter MeasureTheory OMA.S_mo_190560

theorem OMA.solution : type_of% @OMA.S_mo_190560.main := by
  intro α b hα hb
  let c := 2*α/b
  have hc : 0 < c := by dsimp [c]; positivity
  have hcb : c*b = 2*α := by dsimp [c]; field_simp
  let C := Real.log c + 1/c
  apply tendsto_atBot.mpr
  intro M
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (-M), eventually_ge_atTop (4*(C+1)/b)] with R hR hM hlarge
  have heq (x : ℝ) (hx : 0 ≤ x) : Real.log ((1+α*x)*G11 (b+1) b (Real.exp (-x))) = Real.log (1+α*x) - b*x := by
    have hp : 0 < 1+α*x := by positivity
    simp only [G11, add_sub_cancel_left, sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, div_one]
    rw [Real.log_mul hp.ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', Real.log_rpow (Real.exp_pos _), Real.log_exp]
    ring
  rw [intervalIntegral.integral_congr (fun x hx => heq x ((Set.uIcc_of_le hR ▸ hx).1))]
  have hf : ContinuousOn (fun x : ℝ => Real.log (1+α*x) - b*x) (Set.Icc 0 R) := by
    apply ContinuousOn.sub
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have := hx.1
    positivity
    fun_prop
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hR (hf.intervalIntegrable_of_Icc hR) ((show Continuous (fun x : ℝ => C - b/2*x) by fun_prop).intervalIntegrable 0 R) (by
    intro x hx
    have hx0 := hx.1
    have hp : 0 < 1+α*x := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos hp hc)
    rw [Real.log_div hp.ne' hc.ne'] at hh
    have ht : (1+α*x)/c = 1/c + b/2*x := by field_simp; nlinarith [congrArg (fun y : ℝ => y*x) hcb]
    rw [ht] at hh
    change Real.log (1+α*x) - b*x ≤ Real.log c + 1/c - b/2*x
    linarith)
  apply hbound.trans
  have hg : Continuous (fun x : ℝ => b/2*x) := by fun_prop
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := C)) (hg.intervalIntegrable 0 R), intervalIntegral.integral_const, intervalIntegral.integral_const_mul (b/2) (fun x : ℝ => x), integral_id]
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), smul_eq_mul]
  have hh := (div_le_iff₀ hb).mp hlarge
  nlinarith [mul_nonneg (show 0 ≤ R*b-4*(C+1) by linarith) hR]
