import OMAStatements.S_mo_291589
import Mathlib

open OMA.S_mo_291589

theorem OMA.solution : type_of% @OMA.S_mo_291589.main := by
  intro K C Γ _ _ _ _ _ w L _ _
  let r := (AlgEquiv.restrictNormalHom (F := K) (K₁ := C) L).domRestrict (inertia K w)
  have he : overInertia w L = r.ker := by
    ext σ
    change σ.val ∈ L.fixingSubgroup ↔ (AlgEquiv.restrictNormalHom L σ.val) = 1
    rw [L.mem_fixingSubgroup_iff]
    constructor
    · intro h
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      simpa only [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply] using h x x.property
    · intro h x hx
      have hh := AlgEquiv.restrictNormalHom_apply L σ.val (⟨x,hx⟩ : L)
      simpa [h] using hh.symm
  have hn : (overInertia w L).Normal := he ▸ inferInstanceAs r.ker.Normal
  refine ⟨hn, ?_, ?_⟩
  · rw [he]
    exact Finite.of_injective _ (QuotientGroup.quotientKerEquivRange r).injective
  · intro A _ ρ h
    exact ⟨QuotientGroup.lift _ ρ h, MonoidHom.ext fun _ => rfl⟩
