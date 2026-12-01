import Mathlib
/-! # Hemisphere containing the maximum number of points scattered on a sphere
https://mathoverflow.net/questions/435151

Exact reduction of every score threshold to a finite disjunction of linear feasibility problems. Test thresholds in decreasing order; a feasible system gives a maximizing normal at the first successful threshold. `strict` also allows the open-hemisphere convention.
-/
namespace OMA.S_mo_435151
open scoped BigOperators Classical

def side (strict : Bool) (a : ℝ) : Prop := if strict then 0 < a else 0 ≤ a

theorem main : ∀ (k n : ℕ), 0 < k → ∀ (x : Fin n → Fin k → ℝ),
    (∀ i, ∑ j, (x i j)^2 = 1) → ∀ (strict : Bool) (t : ℕ),
    (∃ v : Fin k → ℝ, v ≠ 0 ∧ t ≤ (Finset.univ.filter (fun i => side strict (∑ j, v j * x i j))).card) ↔
    ∃ S : Finset (Fin n), t ≤ S.card ∧ ∃ j : Fin k, ∃ sign : Bool, ∃ w : Fin k → ℝ,
      (1 ≤ (if sign then w j else -w j)) ∧ ∀ i ∈ S, side strict (∑ l, w l * x i l) := by sorry
end OMA.S_mo_435151
