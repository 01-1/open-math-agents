import Mathlib
/-! # Invariant functions on the dual Lie algebra
https://mathoverflow.net/questions/241640

Counterexample in global component charts: the carrier is two copies of the real
line. The identity component chart identifies its tangent and cotangent at zero
with ℝ. In dimension one the transpose of a linear map has the same scalar.
-/
namespace OMA.S_mo_241640
open scoped ContDiff
abbrev G := ℝ × Bool
def e : G := (0,false)
def mul (a b : G) : G := (a.1 + (if a.2 then -b.1 else b.1), xor a.2 b.2)
def inv (a : G) : G := ((if a.2 then a.1 else -a.1), a.2)
/-- Transpose of the derivative at the identity of conjugation by g⁻¹. -/
noncomputable def coad (g : G) (p : ℝ) : ℝ := p * deriv (fun t : ℝ => (mul (mul (inv g) (t,false)) g).1) 0
/-- Take U to be the entire dual real line and z=0. The finite orbits
are embedded zero-manifolds, so k-ℓ=1 at every point. -/
theorem main :
 (∀ a b c, mul (mul a b) c = mul a (mul b c)) ∧
 (∀ a, mul e a = a ∧ mul a e = a ∧ mul (inv a) a = e ∧ mul a (inv a) = e) ∧
 (∀ i j : Bool, ContDiff ℝ ∞ (fun v : ℝ × ℝ => (mul (v.1,i) (v.2,j)).1)) ∧
 (∀ i : Bool, ContDiff ℝ ∞ (fun x : ℝ => (inv (x,i)).1)) ∧
 (∀ p : ℝ, (Set.range (fun g => coad g p)).Finite) ∧
 ¬ ∃ f : Polynomial ℝ, (∀ g p, f.eval (coad g p) = f.eval p) ∧ Function.Surjective (fderiv ℝ (fun t => f.eval t) 0) := by sorry
end OMA.S_mo_241640
