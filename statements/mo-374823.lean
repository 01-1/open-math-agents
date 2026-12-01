import Mathlib

/-! # Product rule for vector bundle (Leibniz rule)
https://mathoverflow.net/questions/374823

Use local vector bundle coordinates: a base curve is `b`, the section is
`x ↦ (x,s x)`, and its scalar multiple is `x ↦ (x,f x • s x)`.
-/
namespace OMA.S_mo_374823

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Jet (B V : Type*) := (B × B) × (V × V)

noncomputable def liftCurve (b : ℝ → B) (u : ℝ → V) : Jet B V :=
  ((b 0, deriv b 0), (u 0, deriv u 0))

noncomputable def verticalTerm (x : B) (u v : V) (c : ℝ) : Jet B V :=
  ((x, 0), (u, c • v))

def secondarySmul (a : ℝ) (p : Jet B V) : Jet B V :=
  (p.1, a • p.2)

def SecondarySum (p q r : Jet B V) : Prop :=
  p.1 = q.1 ∧ r = (p.1, p.2 + q.2)

theorem main : ∀ (b : ℝ → B) (f : B → ℝ) (s : B → V),
    DifferentiableAt ℝ b 0 → DifferentiableAt ℝ f (b 0) →
    DifferentiableAt ℝ s (b 0) →
    let a := f (b 0); let u := s (b 0); let da := deriv (f ∘ b) 0
    let lhs := liftCurve b (fun t => f (b t) • s (b t))
    (deriv b 0 ≠ 0 → ¬ SecondarySum (verticalTerm (b 0) u u da)
        (secondarySmul a (liftCurve b (s ∘ b))) lhs) ∧
    lhs = ((b 0, deriv b 0), (a • u, a • deriv (s ∘ b) 0 + da • u)) := by sorry

end OMA.S_mo_374823
