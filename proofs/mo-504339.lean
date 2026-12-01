import OMAStatements.S_mo_504339
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C inst
  refine ⟨𝟭 _, fun P X => yonedaEquiv.symm, Iso.refl _, ?_, ?_, ?_⟩
  · intro P X Y f a
    ext Z h
    change P.map h.op (P.map f.op a) = P.map (h ≫ f).op a
    simp
  · intro P Q g X a
    ext Z h
    exact congrArg (fun k => k a) (g.naturality h.op).symm
  · intro P X a
    change a = P.map (𝟙 X).op a
    simp
