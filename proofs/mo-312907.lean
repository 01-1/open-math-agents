import OMAStatements.S_mo_312907
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_312907.main := by
  intro B
  let k := max B 0 + 2
  have hk : 1 ≤ k := by dsimp [k]; linarith [le_max_right B 0]
  have hk0 : 0 < k := by linarith
  let t : unitInterval := ⟨1/k, by constructor <;> first | positivity | exact (div_le_one hk0).2 hk⟩
  let s := Iic t
  have hs : MeasurableSet s := measurableSet_Iic
  let d := s.indicator (fun _ => k)
  have hmass : volume.real s = 1/k := by
    rw [Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal t.property.1]
  have hcalc (a : ℝ) : (∫ x, s.indicator (fun _ => a) x) = (1/k)*a := by
    rw [integral_indicator hs, integral_const]
    simp [Measure.real, ← hmass]
  refine ⟨d, measurable_const.indicator hs, ?_, (memLp_const k).indicator hs, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s <;> simp [d, hx, hk0.le]
  · dsimp only [d]
    rw [hcalc]; field_simp
  · have heq (x : unitInterval) : (d x - 1)^2 = s.indicator (fun _ => k^2-2*k) x + 1 := by
      by_cases hx : x ∈ s <;> simp [d, hx] <;> ring
    simp_rw [heq]
    rw [integral_add ((integrable_const _).indicator hs) (integrable_const _), hcalc]
    have hone : (∫ _x : unitInterval, (1 : ℝ)) = 1 := by simp
    rw [hone]
    have hh : (1/k)*(k^2-2*k) = k-2 := by field_simp
    rw [hh]
    dsimp [k]; linarith [le_max_left B 0]
