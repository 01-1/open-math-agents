import Mathlib
/-! # Closed form expression for Tr[(DW)^k]
https://mathoverflow.net/questions/334778

Sum of scalar weights over all closed index walks (the exponent is written k+1).
-/
namespace OMA.S_mo_334778
open scoped BigOperators
noncomputable def kernel (M : ℕ) (t : ℝ) : ℂ := ∑ m ∈ Finset.range M, Complex.exp (-Complex.I * (m : ℂ) * (Real.pi : ℂ) * (t : ℂ))
def weight {n : ℕ} (a : Fin n → Fin n → ℂ) (i j : Fin n) (p : List (Fin n)) : ℂ := ((i :: p).zipWith a (p ++ [j])).prod
theorem main : ∀ (N M k : ℕ), 0 < N → 0 < M → ∀ (b : Fin N → ℂ) (t : Fin N → Fin N → ℝ), (∀ i j, t i j = t j i) → (∀ i, t i i = 0) →
  Matrix.trace ((Matrix.diagonal b * Matrix.of (fun i j => kernel M (t i j))) ^ (k+1)) = ∑ i, ∑ p : Fin k → Fin N, weight (fun u v => b u * kernel M (t u v)) i i (List.ofFn p) := by sorry
end OMA.S_mo_334778
