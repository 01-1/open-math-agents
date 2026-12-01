import OMAStatements.S_mo_374823
import Mathlib

open OMA.S_mo_374823

theorem OMA.solution : type_of% @OMA.S_mo_374823.main := by
  intro B V _ _ _ _ b f s hb hf hs
  dsimp only
  constructor
  · intro hv h
    exact hv (congrArg Prod.snd h.1).symm
  · have h := ((hf.comp 0 hb).hasDerivAt.smul (hs.comp 0 hb).hasDerivAt).deriv
    unfold liftCurve
    dsimp only [Function.comp_apply, Pi.smul_apply] at h ⊢
    rw [show deriv (fun t => f (b t) • s (b t)) 0 = _ from h]
