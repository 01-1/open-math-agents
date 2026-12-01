import Mathlib
/-! # Is the Yoneda Lemma ever formulated in the way below?
https://mathoverflow.net/questions/504339
-/
namespace OMA.S_mo_504339
open CategoryTheory
universe v u
/-- `B` is a small-valued realization of the double bar: `e` identifies its
values with the actual (possibly higher-universe) transformation types,
intertwining pre- and postcomposition. The last condition specifies the
canonical isomorphism by its inverse, evaluation at the identity. -/
theorem main : ∀ (C : Type u) [Category.{v} C],
  ∃ (B : (Cᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type v))
    (e : ∀ (P : Cᵒᵖ ⥤ Type v) (X : C), (B.obj P).obj (.op X) ≃ (yoneda.obj X ⟶ P))
    (i : 𝟭 (Cᵒᵖ ⥤ Type v) ≅ B),
    (∀ P {X Y : C} (f : X ⟶ Y) (a : (B.obj P).obj (.op Y)),
      e P X ((B.obj P).map f.op a) = yoneda.map f ≫ e P Y a) ∧
    (∀ {P Q} (g : P ⟶ Q) X a, e Q X ((B.map g).app (.op X) a) = e P X a ≫ g) ∧
    (∀ P X a, (i.inv.app P).app (.op X) a = (e P X a).app (.op X) (𝟙 X)) := by sorry
end OMA.S_mo_504339
