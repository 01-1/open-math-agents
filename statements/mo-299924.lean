import Mathlib
/-! # Well-definedness of Guillemin and Pollack's differential
https://mathoverflow.net/questions/299924

Local maps are represented by germs on ambient spaces. `p,q` are source
parametrizations, `a,b` target parametrizations, and `h,k` the two local
representatives. `s,t` change source coordinates. Tangent vectors are
represented by velocities of parametrizations. -/
namespace OMA.S_mo_299924
open Filter
open scoped Topology
variable {U V X Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem main : ∀ (p q : U → X) (a b : V → Y) (f : X → Y) (h k : U → V)
  (s t : U → U) (r : X → U),
  DifferentiableAt ℝ p 0 → DifferentiableAt ℝ q 0 →
  DifferentiableAt ℝ h 0 → DifferentiableAt ℝ k 0 →
  DifferentiableAt ℝ a (h 0) → DifferentiableAt ℝ b (k 0) →
  DifferentiableAt ℝ s 0 → DifferentiableAt ℝ t 0 → s 0 = 0 → t 0 = 0 →
  p =ᶠ[𝓝 0] q ∘ s → q =ᶠ[𝓝 0] p ∘ t →
  f ∘ p =ᶠ[𝓝 0] a ∘ h → f ∘ q =ᶠ[𝓝 0] b ∘ k →
  DifferentiableAt ℝ r (p 0) → r ∘ p =ᶠ[𝓝 0] id →
  Set.range (fderiv ℝ p 0) = Set.range (fderiv ℝ q 0) ∧
  (∀ u, fderiv ℝ r (p 0) (fderiv ℝ p 0 u) = u) ∧
  (∀ u v, fderiv ℝ p 0 u = fderiv ℝ q 0 v →
    fderiv ℝ a (h 0) (fderiv ℝ h 0 u) = fderiv ℝ b (k 0) (fderiv ℝ k 0 v)) := by sorry
end OMA.S_mo_299924
