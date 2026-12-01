import Mathlib

/-! # All sieves form a set

Source: https://mathoverflow.net/questions/429191

The universe of objects need not be the universe of hom-sets. The set bound
is in the ambient universe containing both, not necessarily the hom universe.
-/
namespace OMA.S_mo_429191
open CategoryTheory
universe u v

abbrev Incoming (C : Type u) [Category.{v} C] (X : C) := Σ Y : C, Y ⟶ X

/-- Realize the sieves as a subset of the power set of all arrows into X. -/
theorem main : ∀ (C : Type u) [Category.{v} C] (X : C),
    ∃ e : Sieve X ↪ Set (Incoming C X),
      (∀ (S : Sieve X) (Y : C) (f : Y ⟶ X), ⟨Y, f⟩ ∈ e S ↔ S f) ∧
      Set.range e = {A | ∀ (Y Z : C) (f : Y ⟶ X) (g : Z ⟶ Y),
        (⟨Y, f⟩ : Incoming C X) ∈ A → ⟨Z, g ≫ f⟩ ∈ A} := by sorry
end OMA.S_mo_429191
