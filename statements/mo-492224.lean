import Mathlib
/-! # Ind extension of Stone duality is fully faithful
https://mathoverflow.net/questions/492224

The hom-set criterion for full faithfulness: on a constant Stone source, the
comparison from the filtered colimit of hom-sets to the hom-set into the
Top-colimit must be surjective and injective. General ind-sources then give
limits of these comparisons by the ind-category hom formula.
-/
namespace OMA.S_mo_492224
open CategoryTheory CategoryTheory.Limits
 theorem main : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ Profinite.{0}) (S : Profinite.{0}) (c : Cocone (D ⋙ forget₂ Profinite TopCat)) (_ : IsColimit c),
 (∀ f : (forget₂ Profinite TopCat).obj S ⟶ c.pt, ∃ (i : J) (g : S ⟶ D.obj i), (forget₂ Profinite TopCat).map g ≫ c.ι.app i = f) ∧
 (∀ (i j : J) (g : S ⟶ D.obj i) (h : S ⟶ D.obj j), (forget₂ Profinite TopCat).map g ≫ c.ι.app i = (forget₂ Profinite TopCat).map h ≫ c.ι.app j → ∃ (k : J) (a : i ⟶ k) (b : j ⟶ k), g ≫ D.map a = h ≫ D.map b) := by sorry
end OMA.S_mo_492224
