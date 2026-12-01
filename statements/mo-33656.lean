import Mathlib
/-! # Does the category of pro-sets have a generator?
https://mathoverflow.net/questions/33656

Small cofiltered diagrams. A morphism is specified by a representative at every target index, compatible modulo common refinement (the limit-of-colimits description).
-/
namespace OMA.S_mo_33656
open CategoryTheory
universe u
structure Obj where
  I : Type u
  [cat : SmallCategory I]
  [cof : IsCofiltered I]
  D : I ⥤ Pointed.{u}
instance (X : Obj.{u}) : SmallCategory X.I := X.cat
structure Rep (G X : Obj.{u}) where
  idx : X.I → G.I
  val (j : X.I) : G.D.obj (idx j) → X.D.obj j
  pt (j : X.I) : val j (G.D.obj (idx j)).point = (X.D.obj j).point
  compat {j k : X.I} (t : j ⟶ k) : ∃ (i : G.I) (a : i ⟶ idx j) (b : i ⟶ idx k), ∀ x : G.D.obj i, X.D.map t (val j (G.D.map a x)) = val k (G.D.map b x)
def NonzeroMap (G X : Obj.{u}) : Prop := ∃ f : Rep G X, ∃ j : X.I, ∀ (i : G.I) (a : i ⟶ f.idx j), ∃ x : G.D.obj i, f.val j (G.D.map a x) ≠ (X.D.obj j).point
def NonzeroObj (X : Obj.{u}) : Prop := ∃ j : X.I, ∀ (i : X.I) (a : i ⟶ j), ∃ x : X.D.obj i, X.D.map a x ≠ (X.D.obj j).point
theorem main : ¬ ∃ G : Obj.{u}, ∀ X : Obj.{u}, NonzeroObj X → NonzeroMap G X := by sorry
end OMA.S_mo_33656
