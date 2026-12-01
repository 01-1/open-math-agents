import Mathlib
/-! # Spectrum of 'complexified' Laplace operator
https://mathoverflow.net/questions/445912

Eigenvalue formulation: on the real smooth functions use the L² inner product and Green's symmetry. We state the argument for any real inner product space satisfying these data; a complex function is encoded by its two real components.
-/
namespace OMA.S_mo_445912
theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (A : E →ₗ[ℝ] E) (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (lam : ℕ → ℝ)
    (hs : ∀ r, (∃ x : E, x ≠ 0 ∧ A x = r • x) ↔ r ∈ Set.range lam),
    {z : ℂ | ∃ x y : E, (x ≠ 0 ∨ y ≠ 0) ∧
      A x = z.re • x - z.im • y ∧ A y = z.im • x + z.re • y} =
      Set.range (fun n => (lam n : ℂ)) := by sorry
end OMA.S_mo_445912
