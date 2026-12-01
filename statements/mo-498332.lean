import Mathlib
/-! # What does an adjunction pair on skeletal categories look like?
https://mathoverflow.net/questions/498332

Universal-arrow criterion, with literal uniqueness of the representing object (not of the counit arrow).
-/
namespace OMA.S_mo_498332
open CategoryTheory
universe u v w z
variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
def Universal (L : C ⥤ D) (Y : D) (X : C) : Prop :=
  ∃ e : L.obj X ⟶ Y, ∀ A : C, Function.Bijective (fun f : A ⟶ X => L.map f ≫ e)
theorem main : ∀ (_ : Skeletal C) (_ : Skeletal D) (L : C ⥤ D),
    L.IsLeftAdjoint ↔ ∀ Y, ∃! X, Universal L Y X := by sorry
end OMA.S_mo_498332
