import Mathlib

/-! # "Monomorphicness" of a natural morphism induced by a monoidal functor
Source: https://mathoverflow.net/questions/268602

A sufficient condition: F is faithful and there is a probe G whose image is a separator and from which all maps F(G) → F(Z) lift. For a forgetful functor on spaces the one-point space is the natural probe.
-/
namespace OMA.S_mo_268602
open CategoryTheory MonoidalCategory
universe u v w t
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
variable {D : Type w} [Category.{t} D] [MonoidalCategory D] [MonoidalClosed D]

theorem main :
    ∀ (F : C ⥤ D) [F.Monoidal] [F.Faithful] (G : C),
      (∀ {A B : D} (f g : A ⟶ B), (∀ p : F.obj G ⟶ A, p ≫ f = p ≫ g) → f = g) →
      (∀ Z : C, Function.Surjective (F.map : (G ⟶ Z) → (F.obj G ⟶ F.obj Z))) →
      ∀ (X Y : C),
        Mono (MonoidalClosed.curry (Functor.LaxMonoidal.μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y))) := by sorry

end OMA.S_mo_268602
