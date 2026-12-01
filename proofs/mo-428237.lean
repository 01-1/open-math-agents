import OMAStatements.S_mo_428237
import Mathlib

open OMA.S_mo_428237

theorem OMA.solution : type_of% @OMA.S_mo_428237.main := by
  intro σ hσ
  refine ⟨fun _ => 1, fun _ => -1, contDiff_const, contDiff_const, ?_, ?_⟩
  · intro h
    have hh := congrFun h (0 : ℝ)
    norm_num at hh
  intro a b x₀ x₁ hab z
  have shift (w : ℝ → ℝ) (hw : admissible a b x₀ x₁ w) :
      action σ (fun _ => 1) a b w = action σ (fun _ => -1) a b w +
        (-4 * (σ ^ 2)⁻¹) * (x₁ - x₀) := by
    have hc : Continuous (deriv w) := hw.1.continuous_deriv (by norm_num)
    have hFTC : (∫ t in a..b, deriv w t) = x₁ - x₀ := by
      rw [intervalIntegral.integral_deriv_eq_sub, hw.2.1, hw.2.2]
      · exact fun t _ => hw.1.differentiable (by norm_num) t
      · exact hc.intervalIntegrable _ _
    have hpoint : (fun t => lagrangian σ (fun _ => 1) (deriv w t) (w t)) =
        fun t => (σ ^ 2)⁻¹ * (-1 - deriv w t) ^ 2 + (-4 * (σ ^ 2)⁻¹) * deriv w t := by
      funext t
      simp [lagrangian, deriv_const]
      ring
    have hn : Continuous (fun t => (σ ^ 2)⁻¹ * (-1 - deriv w t) ^ 2) :=
      continuous_const.mul ((continuous_const.sub hc).pow 2)
    have hi : IntervalIntegrable (fun t => (-4 * (σ ^ 2)⁻¹) * deriv w t) MeasureTheory.volume a b :=
      (continuous_const.mul hc).intervalIntegrable _ _
    have hm : (∫ t in a..b, (-4 * (σ ^ 2)⁻¹) * deriv w t) =
        (-4 * (σ ^ 2)⁻¹) * (x₁ - x₀) := by
      rw [intervalIntegral.integral_const_mul, hFTC]
    unfold action
    rw [hpoint, intervalIntegral.integral_add (hn.intervalIntegrable _ _) hi, hm]
    simp [lagrangian, deriv_const]
  constructor <;> intro h <;> refine ⟨h.1, fun w hw => ?_⟩
  · have hh := h.2 w hw
    rw [shift z h.1, shift w hw] at hh
    linarith
  · rw [shift z h.1, shift w hw]
    exact add_le_add_left (h.2 w hw) _
