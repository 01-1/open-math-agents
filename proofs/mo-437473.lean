import OMAStatements.S_mo_437473
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_437473.main := by
  intro C inst S Q φ
  have interchange (X : C) := φ.naturality (φ.app X)
  constructor
  · rintro ⟨f, rfl, _⟩
    refine ⟨f.app_η, fun X => ?_⟩
    rw [f.app_μ, ← Category.assoc, ← interchange X]
  · rintro ⟨hη, hμ⟩
    have hm (X : C) : S.μ.app X ≫ φ.app X =
        (S.map (φ.app X) ≫ φ.app (Q.obj X)) ≫ Q.μ.app X := by
      rw [hμ, ← Category.assoc, interchange X]
    refine ⟨MonadHom.mk φ hη hm, rfl, ?_⟩
    intro g hg
    apply MonadHom.ext
    exact congrArg NatTrans.app hg
