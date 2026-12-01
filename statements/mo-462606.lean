import Mathlib

/-! # Tensorization of the squared-log inequality on two-point spaces
Source: https://mathoverflow.net/questions/462606

`Bool` labels the two signs. Expectations use uniform probability, including on the
product. The sum acts by applying each operator on its own coordinate slice.
-/
namespace OMA.S_mo_462606
noncomputable section
open scoped BigOperators

def mean {X : Type} [Fintype X] (f : X → ℝ) := (∑ x, f x) / Fintype.card X

def norm₂ {X : Type} [Fintype X] (f : X → ℝ) := Real.sqrt (mean (fun x => f x ^ 2))

def bound {X : Type} [Fintype X] (T : (X → ℝ) → X → ℝ) :=
  ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
    mean (fun x => f x ^ 2 * Real.log (f x / norm₂ f) ^ 2) ≤ mean (fun x => T f x * f x)

abbrev Op := (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)

def liftSum {n : ℕ} (B : Fin n → Op) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :=
  ∑ i, B i (fun b => f (Function.update x i b)) (x i)

theorem main : ∀ n : ℕ, 0 < n → ∀ B : Fin n → Op,
    (∀ i, bound (B i)) → bound (liftSum B) := by sorry

end
end OMA.S_mo_462606
