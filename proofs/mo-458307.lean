import OMAStatements.S_mo_458307
import Mathlib
open MeasureTheory FourierTransform OMA.S_mo_458307
private theorem plan {d} (a b : H d) : inner ℂ (𝓕 a : H d) (𝓕 b : H d) = inner ℂ a b :=
  (Lp.fourierTransformₗᵢ (Space d) ℂ).inner_map_map a b
theorem OMA.solution : type_of% @OMA.S_mo_458307.main := by
  intro d hd f g hg
  have eqi : inner ℂ f g = inner ℂ g f := by
    rw [← plan f g, ← plan g f, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with w hw
    rw [hw]
    simp [RCLike.inner_apply, mul_comm, mul_left_comm]
  rw [L2.inner_def, L2.inner_def] at eqi
  change (∫ z, g z * star (f z)) = ∫ z, f z * star (g z) at eqi
  simpa only [mul_comm (g _) (star (f _))] using eqi
