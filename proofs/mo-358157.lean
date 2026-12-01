import OMAStatements.S_mo_358157
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ hausdorffX hausdorffY _ _ _ _ _ _ i hi hinj
  let e := Equiv.ofInjective i hinj
  have hc : Continuous e := hi.subtype_mk _
  have crit : (∃ b : X ≃ᵐ range i, b.toEquiv = e) ↔ ∀ s : Set X, IsClosed s → MeasurableSet (e '' s) := by
    constructor
    · rintro ⟨b, hb⟩ s hs
      rw [← hb, b.toEquiv.image_eq_preimage_symm]
      exact b.symm.measurable hs.measurableSet
    · intro h
      refine ⟨{ toEquiv := e, measurable_toFun := hc.measurable, measurable_invFun := ?_ }, rfl⟩
      apply measurable_of_isClosed
      intro s hs
      rw [← e.image_eq_preimage_symm]
      exact h s hs
  refine ⟨crit, fun hX => crit.mpr ?_⟩
  intro s hs
  obtain ⟨K, hK, hU⟩ := (isSigmaCompact_univ : IsSigmaCompact (univ : Set X))
  have h : e '' s = ⋃ n, e '' (K n ∩ s) := by
    rw [← image_iUnion, ← iUnion_inter, hU, univ_inter]
  rw [h]
  exact MeasurableSet.iUnion fun n => (((hK n).inter_right hs).image hc).isClosed.measurableSet
