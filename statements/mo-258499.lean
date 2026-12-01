import Mathlib
/-! # Best estimator for a 3 coin problem
https://mathoverflow.net/questions/258499 -/
namespace OMA.S_mo_258499
noncomputable section

def mass (n i : ℕ) (p : ℝ) : ℝ := n.choose i * p^i * (1-p)^(n-i)
def loss (p t : ℝ) := p * |t-1| + (1-p) * |t|
def risk (groups : Bool) (k l : ℕ) (x y z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (l+1), mass k i x * mass l j y *
    (if groups then z * loss x ((i:ℝ)/k) + (1-z) * loss y ((j:ℝ)/l)
     else z * loss x (((i:ℝ)+j)/(k+l)) + (1-z) * loss y (((i:ℝ)+j)/(k+l)))

theorem main : ∃ rule : ℕ → ℕ → Bool, ∀ k l : ℕ, 0 < k → 0 < l →
  ∀ x y : ℝ, 0 < x → x < 1 → x ≠ 1/2 → 0 < y → y < 1 → y ≠ 1/2 →
  (rule k (k+l) = true ↔ risk false k l x y (1/2) < risk true k l x y (1/2)) := by sorry
end
end OMA.S_mo_258499
