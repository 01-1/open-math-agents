import OMAStatements.S_mo_92751
import Mathlib
open OMA.S_mo_92751
theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ N k P hp
  let G := (Fin N → K) ≃ₗ[K] (Fin N → K)
  have hor (Q : Submodule K (Fin N → K)) : Q ∈ MulAction.orbit G P ↔ Module.finrank K Q = k := by
    constructor
    · rintro ⟨g, rfl⟩
      change Module.finrank K (P.map g.toLinearMap) = k
      exact (P.equivMapOfInjective g.toLinearMap g.injective).finrank_eq.symm.trans hp
    · intro hq
      let e := LinearEquiv.ofFinrankEq P Q (hp.trans hq.symm)
      obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
      refine ⟨g, ?_⟩
      change P.map g.toLinearMap = Q
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hg ⟨y, hy⟩ ▸ (e ⟨y, hy⟩).property
      · intro hx
        obtain ⟨y, hy⟩ := e.surjective ⟨x,hx⟩
        exact ⟨y, y.property, (hg y).symm.trans (congrArg Subtype.val hy)⟩
  exact ⟨hor, ⟨(Equiv.subtypeEquivRight (fun Q => (hor Q).symm)).trans (MulAction.orbitEquivQuotientStabilizer G P)⟩⟩
