import Mathlib
/-! # Is the hypothesis "uniformly equivalent" needed?
https://mathoverflow.net/questions/482961

Use separate Hilbert-space copies of the same function space for its different norms.
`H` carries the limiting (index zero) norm, `B` the reference norm, and `V n`
 the varying norms. The linear equivalences identify copies pointwise. -/
namespace OMA.S_mo_482961
open Filter Topology
theorem main : ∀ (X H B : Type*) (V : ℕ → Type*)
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
 [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℂ (V n)] [∀ n, CompleteSpace (V n)]
 (b : H ≃ₗ[ℂ] B) (e : ∀ n, H ≃ₗ[ℂ] V n)
 (k : X → H) (r : X → B) (v : ∀ n, X → V n)
 (_ : ∀ x y : H, (∀ z, inner ℂ (k z) x = inner ℂ (k z) y) → x = y)
 (_ : ∀ z x, inner ℂ (r z) (b x) = inner ℂ (k z) x)
 (_ : ∀ n z x, inner ℂ (v n z) (e n x) = inner ℂ (k z) x)
 (ε : ℕ → ℝ) (_ : Tendsto ε atTop (𝓝 0))
 (_ : ∀ n x, |‖e n x‖ ^ 2 - ‖x‖ ^ 2| ≤ ε n * ‖b x‖ ^ 2),
 ∀ z w, Tendsto (fun n => inner ℂ (v n z) (v n w)) atTop (𝓝 (inner ℂ (k z) (k w))) := by sorry
end OMA.S_mo_482961
