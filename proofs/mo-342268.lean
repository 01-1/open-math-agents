import OMAStatements.S_mo_342268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342268.main := by
  intro N hN E K instE algE closure instK numK alg tower cyclo normalK χ
  haveI := IsAlgClosure.normal ℚ E
  dsimp only
  constructor
  · exact (IsCyclotomicExtension.Rat.galEquivZMod N K).surjective.comp
      (AlgEquiv.restrictNormalHom_surjective E)
  · refine ⟨χ.toUnitHom.comp _, fun _ => rfl, ?_⟩
    intro ρ hρ
    exact MonoidHom.ext hρ
