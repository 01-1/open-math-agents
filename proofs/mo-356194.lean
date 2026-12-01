import OMAStatements.S_mo_356194
import Mathlib

namespace OMA
private theorem actFormula {R : Type*} [Ring R] [Module R ℤ] (r : R) (z : ℤ) :
    r • z = (r • (1 : ℤ)) * z := by
  have h := (smulAddHom R ℤ r).map_zsmul z 1
  simpa [Int.zsmul_eq_mul, mul_comm z] using h

private def actionChar {R : Type*} [Ring R] (M : Module R ℤ) : R →+* ℤ where
  toFun r := M.smul r 1
  map_zero' := zero_smul R _
  map_one' := one_smul R _
  map_add' r s := add_smul r s _
  map_mul' r s := (mul_smul r s (1 : ℤ)).trans (actFormula r (s • (1 : ℤ)))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  let e : Module R ℤ ≃ (R →+* ℤ) := {
    toFun := actionChar
    invFun := fun f => Module.compHom ℤ f
    left_inv := by
      intro M
      apply Module.ext
      funext r z
      exact (actFormula r z).symm
    right_inv := by
      intro f
      ext r
      change f r * 1 = f r
      exact mul_one _ }
  constructor
  · exact ⟨e, fun M r z => actFormula r z⟩
  · constructor
    · rintro ⟨M⟩
      let f := e M
      have h : Function.Surjective f := fun z => ⟨(z : R), by simp⟩
      exact ⟨RingHom.ker f, inferInstance,
        ⟨RingHom.quotientKerEquivOfSurjective h⟩⟩
    · rintro ⟨I, hI, ⟨g⟩⟩
      exact ⟨e.symm (g.toRingHom.comp (Ideal.Quotient.mk I))⟩
