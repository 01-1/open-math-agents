import Mathlib
/-! # Numerically solving for pseudo inverse of non-squared Vandermonde matrix
https://mathoverflow.net/questions/270853

Analytical parametrization: start with arbitrary coefficients and interpolate the
residual on the distinct nodes. Coincident rows must have consistent data.
-/
namespace OMA.S_mo_270853
noncomputable def node {m : ℕ} (a : Fin m → ℝ) (j : Fin m) : ℂ := Complex.exp ((Complex.I - 1) * a j)
noncomputable def row {m n : ℕ} (a : Fin m → ℝ) (x : Fin (n+1) → ℂ) (j : Fin m) : ℂ := ∑ k, x k * node a j ^ (k : ℕ)
noncomputable def correction {m n : ℕ} [Nonempty (Fin m)] (a : Fin m → ℝ) (b : Fin m → ℂ) (t : Fin (n+1) → ℂ) : Polynomial ℂ := by
  classical
  exact Lagrange.interpolate (Finset.univ.image (node a)) id (fun z => b (Function.invFun (node a) z) - row a t (Function.invFun (node a) z))
noncomputable def answer {m n : ℕ} [Nonempty (Fin m)] (a : Fin m → ℝ) (b : Fin m → ℂ) (t : Fin (n+1) → ℂ) (k : Fin (n+1)) : ℂ := t k + (correction a b t).coeff k
 theorem main : ∀ (m n : ℕ) [Nonempty (Fin m)], m < n → ∀ (a : Fin m → ℝ), (∀ j, 0 < a j) → ∀ b : Fin m → ℂ,
  ((∃ x : Fin (n+1) → ℂ, row a x = b) ↔ (∀ i j, node a i = node a j → b i = b j)) ∧
  ((∀ i j, node a i = node a j → b i = b j) → {x : Fin (n+1) → ℂ | row a x = b} = Set.range (answer (n := n) a b)) := by sorry
end OMA.S_mo_270853
