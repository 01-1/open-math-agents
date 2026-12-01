import OMAStatements.S_mo_321453
import Mathlib

open OMA.S_mo_321453

theorem OMA.solution : type_of% @OMA.S_mo_321453.main := by
  intro X F tX tF T φ h
  constructor
  · apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    convert continuous_snd.comp T.continuous using 1
    funext ⟨x,y⟩
    change φ x y = (T (x,y)).2
    rw [h]
  · apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    convert continuous_snd.comp T.continuous_symm using 1
    funext ⟨x,y⟩
    change (φ x).symm y = (T.symm (x,y)).2
    have e := h x ((φ x).symm y)
    rw [Homeomorph.apply_symm_apply] at e
    rw [← e, T.symm_apply_apply]
