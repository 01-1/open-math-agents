import Mathlib
/-! # Are there nilpotent Manin triples?
https://mathoverflow.net/questions/237475

An existence answer over ℚ: a nonabelian two-step nilpotent quadratic Lie algebra with complementary isotropic Lie subalgebras. We spell out the Lie and form identities in coordinates on a six-dimensional vector space.
-/
namespace OMA.S_mo_237475
abbrev V := (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)
def Bilin {W : Type} [AddCommGroup W] [Module ℚ W] (f : V → V → W) : Prop :=
 (∀ x y z, f (x+y) z = f x z + f y z) ∧ (∀ (r : ℚ) x y, f (r • x) y = r • f x y) ∧
 (∀ x y z, f x (y+z) = f x y + f x z) ∧ (∀ (r : ℚ) x y, f x (r • y) = r • f x y)
theorem main : ∃ (b : V → V → V) (q : V → V → ℚ) (A B : Submodule ℚ V),
 Bilin b ∧ (∀ x, b x x = 0) ∧ (∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0) ∧
 (∀ x y z, b x (b y z) = 0) ∧ (∃ x y, b x y ≠ 0) ∧ Bilin q ∧
 (∀ x y, q x y = q y x) ∧ (∀ x, (∀ y, q x y = 0) → x = 0) ∧
 (∀ x y z, q (b x y) z = q x (b y z)) ∧ IsCompl A B ∧
 (∀ x ∈ A, ∀ y ∈ A, b x y ∈ A ∧ q x y = 0) ∧
 (∀ x ∈ B, ∀ y ∈ B, b x y ∈ B ∧ q x y = 0) := by sorry
end OMA.S_mo_237475
