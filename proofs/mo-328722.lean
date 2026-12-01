import OMAStatements.S_mo_328722
import Mathlib
open MeasureTheory Set
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b hab p hp t
  let μ := volume.restrict (Icc a b)
  let g := fun y : ℝ => Real.exp (-y)
  let A := ∫ y, g y ∂μ
  have hg : Integrable g μ := ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop : ContinuousOn g (Icc a b))
  have hm : μ.real univ = b-a := by simp [μ, Measure.real, Real.volume_Icc, le_of_lt hab]
  have hA : 0 < A := by
    apply (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (fun x => (Real.exp_pos (-x)).le)) hg).2
    have hs : Function.support g = univ := Set.eq_univ_of_forall (fun x => (Real.exp_pos (-x)).ne')
    rw [hs]
    simp [μ, Real.volume_Icc, hab]
  have sep (f : ℝ → ℝ) (x : ℝ) : (∫ y, Real.exp (x-y)*f y ∂μ) = Real.exp x * ∫ y, g y * f y ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp [sub_eq_add_neg, Real.exp_add, g, mul_assoc]
  have calcI (c : ℝ) : (∫ y, g y * (1+c*Real.exp y) ∂μ) = A+c*(b-a) := by
    have he (y : ℝ) : g y * (1+c*Real.exp y) = g y + c := by
      dsimp [g]; rw [Real.exp_neg]; field_simp <;> ring
    simp_rw [he]
    rw [integral_add hg (integrable_const _), integral_const, smul_eq_mul, hm] <;> ring
  constructor
  · rintro ⟨f, hf, h⟩ ht
    let B := ∫ y, g y * f y ∂μ
    have eq : B = A + (t*B)*(b-a) := by
      rw [← calcI]; apply integral_congr_ae
      filter_upwards [h] with y hy
      rw [sep] at hy
      change f y - t * (Real.exp y * B) = 1 at hy
      congr 1 <;> nlinarith [hy]
    have ht' := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp ht
    nlinarith [congrArg (fun z : ℝ => z * B) ht']
  · intro ht
    let c := t*A/(1-t*(b-a))
    have hd : 1-t*(b-a) ≠ 0 := by intro h; apply ht; apply (eq_div_iff (sub_ne_zero.mpr hab.ne')).2; linarith
    have hc : c*(1-t*(b-a)) = t*A := div_mul_cancel₀ _ hd
    refine ⟨fun x => 1+c*Real.exp x, ?_, ?_⟩
    · apply (memLp_const (1 + abs c * Real.exp b) : MemLp _ p μ).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      calc
        ‖1+c*Real.exp x‖ ≤ ‖(1:ℝ)‖+‖c*Real.exp x‖ := norm_add_le _ _
        _ ≤ _ := by simp only [Real.norm_eq_abs, abs_mul, abs_one, abs_of_pos (Real.exp_pos x)]; gcongr <;> exact hx.2
    · filter_upwards with x
      rw [sep, calcI]
      nlinarith [congrArg (fun z : ℝ => z * Real.exp x) hc]
