import OMAStatements.S_mo_408552
import Mathlib
open OMA.S_mo_408552
theorem OMA.solution : type_of% @OMA.S_mo_408552.main := by
  intro g T A k a b hab hg hT hspeed hk hn hd
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hab.le] at hs
  have h := ((hd s).hasDerivAt.inv (hn s hs)).smul (hT s)
  change 1 / k s = 2 * (cross ((k s)⁻¹ • T s) (deriv (k⁻¹ • T) s) / 2)
  rw [h.deriv]
  have hh := hk s
  simp [cross] at hh ⊢
  field_simp [hn s hs]
  linear_combination k s * hh
