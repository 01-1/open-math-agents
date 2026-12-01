import OMAStatements.S_mo_415555
import Mathlib
open MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, h⟩
    letI a : MeasurableSpace E := ⊤
    have hm : @Measurable E E a m id := Measurable.of_comap_le le_top
    have hs := (h E (Measure.dirac 0) id).2 hm
    have hr : IsSeparable (Set.range (id : E → E)) := by exact?
    rw [Set.range_id] at hr
    exact?
  · intro h
    letI := h
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    refine ⟨borel E, ?_⟩
    intro Ω a P hP X
    exact ⟨fun hx => hx.measurable, fun hx => hx.stronglyMeasurable⟩
