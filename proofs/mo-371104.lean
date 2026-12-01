import OMAStatements.S_mo_371104
import Mathlib
open OMA.S_mo_371104
private theorem envelope {Y : Type*} [TopologicalSpace Y] (f : Y → EReal) :
    LowerSemicontinuous (neighborhoodFormula f) ∧ neighborhoodFormula f ≤ f ∧ ∀ g : Y → EReal, LowerSemicontinuous g → g ≤ f → g ≤ neighborhoodFormula f := by
  constructor
  · intro x a ha
    obtain ⟨U, hU⟩ := lt_iSup_iff.mp ha
    filter_upwards [U.property.1.mem_nhds U.property.2] with y hy
    exact hU.trans_le (le_iSup (fun V : {V : Set Y // IsOpen V ∧ y ∈ V} => ⨅ z : V.val, f z.val) ⟨U.val, U.property.1, hy⟩)
  constructor
  · intro x
    exact iSup_le fun U => iInf_le (fun y : U.val => f y.val) ⟨x, U.property.2⟩
  · intro g hg hgf x
    apply le_of_forall_lt
    intro a ha
    obtain ⟨b, hab, hbg⟩ := exists_between ha
    let U : {V : Set Y // IsOpen V ∧ x ∈ V} := ⟨g ⁻¹' Set.Ioi b, lowerSemicontinuous_iff_isOpen_preimage.mp hg b, hbg⟩
    exact lt_of_lt_of_le hab (le_trans (le_iInf fun z => (show b < g z.val from z.property).le.trans (hgf z.val))
      (le_iSup (fun V : {V : Set Y // IsOpen V ∧ x ∈ V} => ⨅ z : V.val, f z.val) U))

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro 𝕜 X _ _ _ _ F hF
  exact envelope (fun x : WeakSpace 𝕜 X => F x)
