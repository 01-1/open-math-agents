import OMAStatements.S_mo_250911
import Mathlib
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro E m n P hp sym A hA
  classical
  let B := fun i : Fin (n+1) => (fun z : Fin (n+1) → E => z i) ⁻¹' A
  have hm (i : Fin (n+1)) : MeasurableSet (B i) := measurable_pi_apply i hA
  have he (i : Fin (n+1)) : P (B i) = P (B 0) := by
    have h := (sym (Equiv.swap 0 i)).measure_preimage (hm 0).nullMeasurableSet
    simpa [B, Set.preimage, Function.comp_def] using h
  let f := fun (i : Fin (n+1)) (z : Fin (n+1) → E) => A.indicator (fun _ => (1 : ℝ≥0∞)) (z i)
  have hf (i) : Measurable (f i) := (measurable_const.indicator hA).comp (measurable_pi_apply i)
  have hi (i) : ∫⁻ z, f i z ∂P = P (B 0) := by
    change (∫⁻ z, (B i).indicator (fun _ => (1 : ℝ≥0∞)) z ∂P) = _
    rw [lintegral_indicator (hm i), lintegral_one]
    simpa using he i
  rw [Measure.map_apply (measurable_pi_apply _) hA]
  change P (B 0) = ∫⁻ z, _ * ∑ i, f i z ∂P
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ => hf i)), lintegral_finsetSum _ (fun i _ => hf i)]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
