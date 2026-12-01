import Mathlib
/-! # Significance of some expected results when defining Grothendieck topology
https://mathoverflow.net/questions/340111
-/
namespace OMA.S_mo_340111
open CategoryTheory
variable {C : Type} [Category.{0} C]
/-- Descent data for `Over.forget U`. Its fibers are discrete: vertical
isomorphisms are precisely equalities of the structure maps to U. Thus
all the glueing isomorphisms amount to the matching-family condition. -/
abbrev Desc (X U : C) (S : Sieve X) := Discrete {x : Presieve.FamilyOfElements (yoneda.obj U) S.arrows // x.Compatible}
/-- Restriction from the fiber over X to descent data on the sieve. -/
def comparison (X U : C) (S : Sieve X) : Discrete (X ⟶ U) ⥤ Desc X U S :=
  Discrete.functor fun t => Discrete.mk ⟨fun _ f _ => f ≫ t, by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    change g₁ ≫ f₁ ≫ t = g₂ ≫ f₂ ≫ t
    rw [← Category.assoc, ← Category.assoc, e]⟩
/-- Stack condition for this particular discrete-fibered category. -/
def SliceIsStack (J : GrothendieckTopology C) (U : C) : Prop :=
  ∀ (X : C) (S : Sieve X), S ∈ J X → (comparison X U S).IsEquivalence
/-- A single site and object give negative answers to both questions. -/
theorem main : ∃ (C : Type) (_ : Category.{0} C) (J : GrothendieckTopology C) (U : C),
    (¬ Presieve.IsSheaf J (yoneda.obj U)) ∧ ¬ SliceIsStack J U := by sorry
end OMA.S_mo_340111
