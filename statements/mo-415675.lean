import Mathlib
/-! # A functor preserving adjunction between functor categories
https://mathoverflow.net/questions/415675

A sufficient condition is that the postcomposing functor have a right adjoint.
The square for left Kan extensions then commutes up to natural isomorphism.
-/
namespace OMA.S_mo_415675
open CategoryTheory CategoryTheory.Functor
universe u v w x y z
theorem main : ∀ {A : Type u} {B : Type v} [SmallCategory A] [SmallCategory B]
    {D : Type w} {E : Type x} [Category.{y} D] [Category.{z} E]
    (Q : A ⥤ B) (F : D ⥤ E) (G : E ⥤ D) (_ : F ⊣ G)
    (L : (A ⥤ D) ⥤ (B ⥤ D)) (M : (A ⥤ E) ⥤ (B ⥤ E))
    (_ : L ⊣ (whiskeringLeft A B D).obj Q) (_ : M ⊣ (whiskeringLeft A B E).obj Q),
    Nonempty (L ⋙ (whiskeringRight B D E).obj F ≅ (whiskeringRight A D E).obj F ⋙ M) := by sorry
end OMA.S_mo_415675
