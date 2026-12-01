import OMAStatements.S_mo_377385
import Mathlib
open Filter Topology ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_377385.main := by
  intro E _ _ _ L c x
  let h : E ≃ₜ E := Homeomorph.subLeft (x + x)
  have hx : h x = x := by simp [h]
  have hm : Filter.map h (𝓝 x) = 𝓝 x := by
    rw [h.map_nhds_eq, hx]
  unfold OMA.S_mo_377385.strongSlope
  let q : E → ℝ≥0∞ := fun y => ENNReal.ofReal (max (L x + c - (L y + c)) 0 / dist x y)
  have he : (fun y => ENNReal.ofReal (max (-(L x + c) - -(L y + c)) 0 / dist x y)) = q ∘ h := by
    funext y
    have hd : dist x (h y) = dist x y := by
      change dist x (x + x - y) = dist x y
      rw [dist_eq_norm, dist_eq_norm, show x - (x + x - y) = -(x - y) by abel, norm_neg]
    have hn : L x + c - (L (h y) + c) = -(L x + c) - -(L y + c) := by
      change L x + c - (L (x + x - y) + c) = _
      rw [map_sub, map_add]
      ring
    simp only [Function.comp_apply, q, hd, hn]
  rw [he, Filter.limsup_comp, hm]
