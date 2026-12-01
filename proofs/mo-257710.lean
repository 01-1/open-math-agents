import OMAStatements.S_mo_257710
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  classical
  intro X Y m f hf
  letI : MeasurableSpace X := m.comap f
  let g : Y → X := Function.surjInv hf
  have hg (y : Y) : f (g y) = y := Function.rightInverse_surjInv hf y
  have hfm : Measurable f := fun _ hs => ⟨_, hs, rfl⟩
  have hpre (s : Set Y) : g ⁻¹' (f ⁻¹' s) = s := by ext y; change (f (g y) ∈ s) ↔ _; rw [hg]
  have hgm : Measurable g := by
    intro B hB
    obtain ⟨s, hs, rfl⟩ := hB
    rwa [hpre]
  refine ⟨{ toFun := Measure.map f, invFun := Measure.map g, left_inv := ?_, right_inv := ?_ }, fun _ => rfl, ?_⟩
  · intro μ
    apply Measure.ext
    intro B hB
    obtain ⟨s, hs, rfl⟩ := hB
    rw [Measure.map_apply hgm (hfm hs), hpre, Measure.map_apply hfm hs]
  · intro ν
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hfm hs, Measure.map_apply hgm (hfm hs), hpre]
  · intro ν B hB
    obtain ⟨s, hs, rfl⟩ := hB
    change ν.map g (f ⁻¹' s) = _
    rw [Measure.map_apply hgm (hfm hs), hpre, hf.image_preimage]
