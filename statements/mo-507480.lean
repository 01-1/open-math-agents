import Mathlib

/-! # Implication of equivalence of categories on exact sequences, Tannakian formalism

Source: https://mathoverflow.net/questions/507480

A sufficient condition on the source alone: its chosen exact structure admits every
kernel-cokernel pair (for instance the standard exact structure on a quasi-abelian category).
The target need not have this property.
-/
namespace OMA.S_mo_507480
open CategoryTheory CategoryTheory.Limits
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Preadditive C]

def KerCoker {A B D : C} (i : A ⟶ B) (p : B ⟶ D) : Prop :=
  ∃ h : i ≫ p = 0, Nonempty (IsLimit (KernelFork.ofι i h)) ∧
    Nonempty (IsColimit (CokernelCofork.ofπ p h))

/-- Quillen exact structure on an additive category, in terms of conflations. -/
structure ExactData (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] where
  confl : {A B D : C} → (A ⟶ B) → (B ⟶ D) → Prop
  pair : ∀ {A B D : C} {i : A ⟶ B} {p : B ⟶ D}, confl i p → KerCoker i p
  iso_closed : ∀ {A B D A' B' D' : C} {i : A ⟶ B} {p : B ⟶ D} {i' : A' ⟶ B'} {p' : B' ⟶ D'},
    (a : A ≅ A') → (b : B ≅ B') → (d : D ≅ D') → i ≫ b.hom = a.hom ≫ i' → p ≫ d.hom = b.hom ≫ p' → confl i p → confl i' p'
  zero_pair : ∃ Z : C, IsZero Z ∧ confl (𝟙 Z) (𝟙 Z)
  comp_in : ∀ {A B D X Y : C} {i : A ⟶ B} {j : B ⟶ D} {p : B ⟶ X} {q : D ⟶ Y}, confl i p → confl j q → ∃ (Z : C) (r : D ⟶ Z), confl (i ≫ j) r
  comp_out : ∀ {A B D X Y : C} {p : A ⟶ B} {q : B ⟶ D} {i : X ⟶ A} {j : Y ⟶ B}, confl i p → confl j q → ∃ (Z : C) (k : Z ⟶ A), confl k (p ≫ q)
  cobase : ∀ {A B D X : C} {i : A ⟶ B} {p : B ⟶ D}, confl i p → ∀ (f : A ⟶ X), ∃ (Y : C) (g : B ⟶ Y) (j : X ⟶ Y) (q : Y ⟶ D), IsPushout i f g j ∧ confl j q ∧ g ≫ q = p
  base : ∀ {A B D X : C} {i : A ⟶ B} {p : B ⟶ D}, confl i p → ∀ (f : X ⟶ D), ∃ (Y : C) (g : Y ⟶ B) (q : Y ⟶ X) (j : A ⟶ Y), IsPullback g q p f ∧ confl j q ∧ j ≫ g = i

theorem main : ∀ {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (S : ExactData C) (T : ExactData D) (E : C ≌ D),
    (∀ {A B Z : C} (i : A ⟶ B) (p : B ⟶ Z), S.confl i p → T.confl (E.functor.map i) (E.functor.map p)) →
    (∀ {A B Z : C} (i : A ⟶ B) (p : B ⟶ Z), KerCoker i p → S.confl i p) →
    ∀ {A B Z : D} (i : A ⟶ B) (p : B ⟶ Z), T.confl i p → S.confl (E.inverse.map i) (E.inverse.map p) := by sorry
end OMA.S_mo_507480
