import Mathlib
/-! # Can every "not-too-big" differential field be thought of as actually consisting of functions?
https://mathoverflow.net/questions/441268

No differential field with nonzero derivation can be fully concrete, regardless of size or characteristic. We prove the stronger obstruction using only necessary conditions: constants, unique composition up to no-disagreement, and weak compatibility with addition and multiplication. Thus additional requirements such as injectivity up to no-disagreement cannot remedy the obstruction. -/
namespace OMA.S_mo_441268

def Agree {A : Type*} (f g : A → Option A) : Prop := ∀ x a b, f x = some a → g x = some b → a = b

theorem main : ∀ (K : Type*) [Field K] (D : K →+ K),
    (∀ a b, D (a*b) = a*D b + b*D a) →
    (∃ a, D a ≠ 0) →
    let C := {a : K // D a = 0}
    ¬ ∃ p : K → C → Option C,
      (∀ c : C, ∀ x, p c.val x = some c) ∧
      (∀ a b : K, ∃! g : K, Agree (p g) (fun x => (p b x).bind (p a))) ∧
      (∀ a b x u v w, p a x = some u → p b x = some v → p (a+b) x = some w → w.val = u.val + v.val) ∧
      (∀ a b x u v w, p a x = some u → p b x = some v → p (a*b) x = some w → w.val = u.val * v.val) := by sorry
end OMA.S_mo_441268
