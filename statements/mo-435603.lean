import Mathlib
/-! # Return time of random walk on a tree
https://mathoverflow.net/questions/435603 -/
namespace OMA.S_mo_435603
noncomputable def avg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (f : V → ℝ) : ℝ :=
  (∑ y ∈ G.neighborFinset x, f y) / G.degree x
/-- Moments of the hitting time of r truncated at k. The transition averages are for the uniform neighbor law and the square recurrence expands (1+T)^2. -/
noncomputable def moments {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) [DecidableEq V] : ℕ → V → ℝ × ℝ
| 0, _ => (0,0)
| k+1, x => if x = r then (0,0) else (1 + avg G x (fun y => (moments G r k y).1), 1 + 2 * avg G x (fun y => (moments G r k y).1) + avg G x (fun y => (moments G r k y).2))
/-- First step unconditionally, then hit the root. The supremum over cutoffs gives the untruncated second moment by monotone convergence. -/
theorem main :
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] [Nontrivial V] (r : V), G.IsTree →
    (⨆ k : ℕ, ENNReal.ofReal (1 + 2 * avg G r (fun y => (moments G r k y).1) + avg G r (fun y => (moments G r k y).2))) ≤
    ENNReal.ofReal ((2 * (2 * (Fintype.card V : ℝ)) ^ (Finset.univ.sup (fun x => G.dist x r) + 1) + 1)^2) := by sorry
end OMA.S_mo_435603
