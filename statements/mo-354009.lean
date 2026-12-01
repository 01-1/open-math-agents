import Mathlib

/-! # The category `add M` for a module `M`
Source: https://mathoverflow.net/questions/354009
-/
namespace OMA.S_mo_354009

/-- Object predicates specify full subcategories (all linear maps are retained).
We use replete subcategories: the zero module and binary module products
(which are biproducts) describe closure under finite biproducts. -/
def AdditiveClass {A : Type} [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  (∀ X, C X → Module.Finite A X) ∧
  (∀ X Y : ModuleCat.{0} A, C X → (X ≃ₗ[A] Y) → C Y) ∧
  (∀ X : ModuleCat.{0} A, Subsingleton X → C X) ∧
  (∀ X Y, C X → C Y → C (ModuleCat.of A (Prod X Y)))

/-- A split inclusion into a finite power, i.e. a direct summand of a finite sum. -/
def InAdd {A : Type} [Ring A] (M N : ModuleCat.{0} A) : Prop :=
  ∃ n : ℕ, ∃ i : N →ₗ[A] (Fin n → M), ∃ p : (Fin n → M) →ₗ[A] N,
    p.comp i = LinearMap.id

/-- The proposed characterization as the smallest additive full subcategory. -/
theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M N : ModuleCat.{0} A), Module.Finite A M → Module.Finite A N →
    (InAdd M N ↔ ∀ C : ModuleCat.{0} A → Prop, AdditiveClass C → C M → C N) := by sorry
end OMA.S_mo_354009
