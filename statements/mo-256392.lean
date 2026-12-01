import Mathlib
/-! # Beck's Theorem and the category of endos
https://mathoverflow.net/questions/256392
-/
namespace OMA.S_mo_256392
open CategoryTheory
universe u
structure EndoObj where
  A : Type u
  step : A → A
instance : Category EndoObj where
  Hom X Y := {f : X.A → Y.A // ∀ x, f (X.step x) = Y.step (f x)}
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.val ∘ f.val, fun x => by simp only [Function.comp_apply, f.property, g.property]⟩
/-- The free-endomorphism monad: generators at time zero, addition of iteration counts. -/
def T : Monad (Type u) where
  obj X := ℕ × X
  map f := TypeCat.ofHom fun p => (p.1, f p.2)
  η := { app := fun _ => TypeCat.ofHom fun x => (0,x) }
  μ := { app := fun _ => TypeCat.ofHom fun p => (p.1+p.2.1,p.2.2) }
  assoc _ := by
    apply ConcreteCategory.hom_ext
    intro p
    simp [Nat.add_assoc]
  left_unit _ := by apply ConcreteCategory.hom_ext; intro x; simp
  right_unit _ := by apply ConcreteCategory.hom_ext; intro x; simp
/-- An isomorphism of categories in object-bijection/hom-bijection form. -/
theorem main : ∃ (e : EndoObj.{u} ≃ T.{u}.Algebra) (h : ∀ X Y : EndoObj.{u}, (X ⟶ Y) ≃ (e X ⟶ e Y)), (∀ X, h X X (𝟙 X) = 𝟙 (e X)) ∧ ∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), h X Z (f ≫ g) = h X Y f ≫ h Y Z g := by sorry
end OMA.S_mo_256392
