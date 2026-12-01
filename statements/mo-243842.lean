import Mathlib

/-! # Reversing the arrows-dual theorems

Source: https://mathoverflow.net/questions/243842

An example for the “no longer true” alternative: regard the natural-number
order as a thin category (an arrow from `m` to `n` means `m ≤ n`). It has
products of every nonempty family, but the reversed category does not.
`IsGLB` is exactly the product universal property in an order; applying the
same property to the order dual reverses all its arrows.
-/

namespace OMA.S_mo_243842

universe u

def NonemptyProducts (P : Type*) [PartialOrder P] : Prop :=
  ∀ (I : Type u) [Nonempty I] (d : I → P), ∃ p : P, IsGLB (Set.range d) p

theorem main : NonemptyProducts.{0} ℕ ∧ ¬ NonemptyProducts.{0} ℕᵒᵈ := by sorry

end OMA.S_mo_243842
