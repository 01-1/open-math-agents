import Mathlib

/-! # Neither Even Nor Odd Natural Numbers
https://mathoverflow.net/questions/142761

Use just the recursion equations and the first-order induction instances needed
below, shared by PA and MA. `parity` is statement (2), with `S` in place of
adding one. No assumption is made about whether zero has a predecessor.
-/
namespace OMA.S_mo_142761

def parity {A : Type*} (s : A → A) (add : A → A → A) (x : A) : Prop :=
  (∃ y, add y y = x) ∨ (∃ y, s (add y y) = x)

theorem main : ∀ (A : Type*) (z : A) (s : A → A) (add : A → A → A),
  (∀ a, add a z = a) → (∀ a b, add a (s b) = s (add a b)) →
  (∀ a, (add (s a) z = s (add a z)) →
    (∀ b, add (s a) b = s (add a b) → add (s a) (s b) = s (add a (s b))) →
    ∀ b, add (s a) b = s (add a b)) →
  (parity s add z → (∀ x, parity s add x → parity s add (s x)) → ∀ x, parity s add x) →
  ∀ x, parity s add x := by sorry

end OMA.S_mo_142761
