import OMAStatements.S_mo_436673
import Mathlib
open IntermediateField
theorem OMA.solution : type_of% @OMA.S_mo_436673.main := by
  intro K L _ _ _ _ _ _ m _ ρ hs ζ hz hw
  have hpow : ζ ^ (1 : ZMod m).val = ζ := by
    by_cases hm : m = 1
    · subst m
      have he : ζ = 1 := by simpa using hz.pow_eq_one
      simp [he]
    · have hm0 := NeZero.ne m
      haveI : Fact (1 < m) := ⟨by omega⟩
      rw [ZMod.val_one, pow_one]
  have he : (Matrix.GeneralLinearGroup.det.comp ρ).ker = (K⟮ζ⟯).fixingSubgroup := by
    apply Subgroup.ext
    intro σ
    change (ρ σ).det = 1 ↔ _
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h
      have hζ : σ ζ = ζ := by rw [hw, h]; exact hpow
      intro x hx
      apply IntermediateField.adjoin_induction K (p := fun x _ => σ x = x) _ _ _ _ _ hx
      · intro y hy
        obtain rfl : y = ζ := hy
        exact hζ
      · exact σ.commutes
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro a _ ha; simp [ha]
      · intro a b _ _ ha hb; simp [ha, hb]
    · intro h
      have hh := h ζ (subset_adjoin K {ζ} (Set.mem_singleton ζ))
      rw [hw] at hh
      apply Units.ext
      apply ZMod.val_injective m
      exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hh.trans hpow.symm)
  rw [he, IsGalois.fixedField_fixingSubgroup]
