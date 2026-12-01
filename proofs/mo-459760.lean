import OMAStatements.S_mo_459760

open OMA.S_mo_459760
open CategoryTheory Opposite

section Helpers

private noncomputable def simplexModFunctor (G : Type) [Group G] :
    Simplices G ⥤ ModuleCat.{0} ℤ where
  obj X := ModuleCat.of ℤ (Fin (X.unop.fst.unop.len + 1) →₀ ZMod 2)
  map {X Y} f := ModuleCat.ofHom
    { toFun := Finsupp.mapDomain f.unop.val.unop.toOrderHom
      map_add' := fun x y => Finsupp.mapDomain_add
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        exact Finsupp.mapDomain_smul r x }
  map_id X := by
    ext x i
    simp
  map_comp {X Y Z} f g := by
    ext x i
    simp

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_459760.main := by
  intro G _
  refine ⟨simplexModFunctor G, fun A ⟨iso⟩ => ?_⟩
  let X0 : Simplices G := op ⟨op (SimplexCategory.mk 0), ComposableArrows.mk₀ (SingleObj.star G)⟩
  let X1 : Simplices G := op ⟨op (SimplexCategory.mk 1), ComposableArrows.mk₁ (𝟙 (SingleObj.star G))⟩
  have e0 : (simplexModFunctor G).obj X0 ≅ A.obj (SingleObj.star G) := iso.app X0
  have e1 : (simplexModFunctor G).obj X1 ≅ A.obj (SingleObj.star G) := iso.app X1
  have e01 : (simplexModFunctor G).obj X0 ≅ (simplexModFunctor G).obj X1 := e0 ≪≫ e1.symm
  have hcard : Nat.card ((simplexModFunctor G).obj X0) = Nat.card ((simplexModFunctor G).obj X1) :=
    Nat.card_congr ((forget (ModuleCat.{0} ℤ)).mapIso e01).toEquiv
  have h0 : Nat.card ((simplexModFunctor G).obj X0) = 2 := by
    change Nat.card (Fin 1 →₀ ZMod 2) = 2
    rw [Nat.card_congr Finsupp.equivFunOnFinite]
    simp
  have h1 : Nat.card ((simplexModFunctor G).obj X1) = 4 := by
    change Nat.card (Fin 2 →₀ ZMod 2) = 4
    rw [Nat.card_congr Finsupp.equivFunOnFinite]
    simp
  omega
