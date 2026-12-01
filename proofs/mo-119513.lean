import OMAStatements.S_mo_119513

open CategoryTheory CategoryTheory.Limits
open CochainComplex.mappingCone

theorem OMA.solution : type_of% @OMA.S_mo_119513.main := by
  intro C _ _ _ _ X₁ X₁' X₂ X₂' e₁ e₂ f
  let H := OMA.S_mo_119513.squareHomotopy e₁ e₂ f
  let T := trianglehMapOfHomotopy H
  have h₁ : IsIso T.hom₁ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₁).hom
    infer_instance
  have h₂ : IsIso T.hom₂ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₂).hom
    infer_instance
  have h₃ : IsIso T.hom₃ :=
    Pretriangulated.isIso₃_of_isIso₁₂ T
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (HomotopyCategory.mappingCone_triangleh_distinguished (e₁.inv ≫ f ≫ e₂.hom)) h₁ h₂
  exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences
    (mapOfHomotopy H)).mp h₃
