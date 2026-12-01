import Mathlib

/-! # Construction of the smallest nucleus above a prenucleus

Source: https://mathoverflow.net/questions/484068
-/
namespace OMA.S_mo_484068

def IsNucleus (j : Prop → Prop) : Prop :=
  (∀ p q, j (p ∧ q) ↔ j p ∧ j q) ∧ (∀ p, p → j p) ∧ (∀ p, j (j p) ↔ j p)

def hull (f : Prop → Prop) (p : Prop) : Prop :=
  ∀ q : Prop, ((f q → q) ∧ (p → q)) → q

theorem main : ∀ f : Prop → Prop, (∀ p q : Prop, (p → q) → f p → f q) →
    IsNucleus (hull f) ∧ (∀ p, f p → hull f p) ∧
    ∀ j : Prop → Prop, IsNucleus j → (∀ p, f p → j p) → ∀ p, hull f p → j p := by sorry

end OMA.S_mo_484068
