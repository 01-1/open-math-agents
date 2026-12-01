import Mathlib
/-! # Cyclic relation algebra
https://mathoverflow.net/questions/334931

We describe the carrier as a closed subset of an ambient Boolean algebra, with the induced Boolean operations. -/
namespace OMA.S_mo_334931

def Closed {B : Type} [BooleanAlgebra B] (m : B → B → B) (e : B) (v : B → B) (s : Set B) : Prop :=
  e ∈ s ∧ (∀ x ∈ s, xᶜ ∈ s) ∧ (∀ x ∈ s, v x ∈ s) ∧ (∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s ∧ m x y ∈ s)

def power {B : Type} (m : B → B → B) (e x : B) : ℕ → B
| 0 => e
| n+1 => m (power m e x n) x

theorem main : ∃ (B : Type) (_ : BooleanAlgebra B) (m : B → B → B) (e : B) (v : B → B) (s g : Set B),
  Closed m e v s ∧ s.Infinite ∧ g.Finite ∧ g ⊆ s ∧ (∀ t, Closed m e v t → g ⊆ t → s ⊆ t) ∧
  (∀ x ∈ s, (Set.range (power m e x)).Finite) ∧
  (∀ x ∈ s, m e x = x ∧ m x e = x ∧ v (v x) = x) ∧
  (∀ x ∈ s, ∀ y ∈ s, v (m x y) = m (v y) (v x) ∧ v (x ⊔ y) = v x ⊔ v y ∧ m (v x) (m x y)ᶜ ⊔ yᶜ = yᶜ) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, m (m x y) z = m x (m y z) ∧ m (x ⊔ y) z = m x z ⊔ m y z) := by sorry
end OMA.S_mo_334931
