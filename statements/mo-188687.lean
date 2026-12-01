import Mathlib
/-! # Map of adjunctions
https://mathoverflow.net/questions/188687

For reflective localizations, the square is a map of adjunctions exactly when H preserves local equivalences.
-/
namespace OMA.S_mo_188687
open CategoryTheory
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L : B ⥤ A} {G : A ⥤ B} {M : D ⥤ C} {F : C ⥤ D} {K : A ⥤ C} {H : B ⥤ D}
def mate (g : L ⊣ G) (f : M ⊣ F) (θ : G ⋙ H ≅ K ⋙ F) : H ⋙ M ⟶ L ⋙ K where
  app X := M.map (H.map (g.unit.app X)) ≫ M.map (θ.hom.app (L.obj X)) ≫ f.counit.app _
  naturality X Y p := by
    have a := congrArg (fun q => M.map (H.map q)) (g.unit.naturality p)
    have b := congrArg (fun q => M.map q) (θ.hom.naturality (L.map p))
    have c := f.counit.naturality (K.map (L.map p))
    dsimp at a b c ⊢
    simp only [Functor.map_comp] at a b
    simp only [Category.assoc]
    rw [reassoc_of% a, reassoc_of% b, c]

theorem main : ∀ {Kr : C ⥤ A} {Hr : D ⥤ B} (g : L ⊣ G) (f : M ⊣ F) (_k : K ⊣ Kr) (_h : H ⊣ Hr) (θ : G ⋙ H ≅ K ⋙ F) [G.Full] [G.Faithful] [F.Full] [F.Faithful], IsIso (mate g f θ) ↔ ∀ {X Y : B} (p : X ⟶ Y), IsIso (L.map p) → IsIso (M.map (H.map p)) := by sorry
end OMA.S_mo_188687
