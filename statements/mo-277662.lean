import Mathlib
/-! # What is the entropy of binomial decay?
https://mathoverflow.net/questions/277662

We use the signed entropy convention of the question. By the entropy chain rule the path entropy is the sum of the expected conditional one-turn entropies. At time t the survivor count is Bin(N,(1-p)^t); conditional on k survivors the next death count is Bin(k,p). The k=0 conditional entropy is zero.
-/
namespace OMA.S_mo_277662
open scoped BigOperators
noncomputable def mass (n k : ℕ) (x : ℝ) := (n.choose k : ℝ) * x^k * (1-x)^(n-k)
noncomputable def oneTurn (k : ℕ) (p : ℝ) := ∑ d ∈ Finset.range (k+1), mass k d p * Real.log (mass k d p)
noncomputable def increment (N t : ℕ) (p : ℝ) := ∑ i ∈ Finset.range N, mass N (i+1) ((1-p)^t) * oneTurn (i+1) p
noncomputable def coeff (N i j : ℕ) (p : ℝ) := (N.choose (i+1) : ℝ) * ((N-(i+1)).choose j : ℝ) * (-1)^j * oneTurn (i+1) p
noncomputable def formula (N : ℕ) (p : ℝ) (g : ℝ → ℝ) := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N-(i+1)+1), coeff N i j p * g ((1-p)^(i+1+j))
theorem main : ∀ (N T : ℕ) (p : ℝ), 0 < p → p < 1 →
 (∑ t ∈ Finset.range T, increment N t p) = formula N p (fun r => (1-r^T)/(1-r)) ∧
 HasSum (fun t => increment N t p) (formula N p (fun r => (1-r)⁻¹)) := by sorry
end OMA.S_mo_277662
