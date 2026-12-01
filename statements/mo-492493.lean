import Mathlib
/-! # Cartesian product in Zermelo-minus?
https://mathoverflow.net/questions/492493

A transitive countermodel, with even full external separation. Extensionality and foundation are inherited from the ambient well-founded sets. -/
namespace OMA.S_mo_492493
open ZFSet

def num : ℕ → ZFSet.{0}
  | 0 => ∅
  | n+1 => insert (num n) (num n)

theorem main : ∃ (M : ZFSet.{0} → Prop) (w : ZFSet.{0}),
  (∀ x, M x → ∀ y ∈ x, M y) ∧ M ∅ ∧
  (∀ x y, M x → M y → M {x,y}) ∧
  (∀ x, M x → M x.sUnion) ∧
  (∀ x, M x → ∀ p : ZFSet → Prop, M (x.sep p)) ∧
  M w ∧ (∀ x, x ∈ w ↔ ∃ n, num n = x) ∧
  ¬ ∃ p, M p ∧ ∀ z, z ∈ p ↔ ∃ a ∈ w, ∃ b ∈ w, z = ZFSet.pair a b := by sorry
end OMA.S_mo_492493
