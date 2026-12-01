import Mathlib
/-! # Testing if a point is inside a convex polytope formed by halfspaces in n-dimension
Source: https://mathoverflow.net/questions/219057

Orient each row as `a · x ≤ b` (negate lower-bound rows). In the exact-real
arithmetic/comparison model each row test costs a length-`n` dot product and
one comparison. The second component of `scan` counts those comparisons.
-/
namespace OMA.S_mo_219057

def scan {α : Type*} (test : α → Bool) : List α → Bool × ℕ
  | [] => (true, 0)
  | r :: rs => if test r then
      let ans := scan test rs
      (ans.1, ans.2 + 1)
    else (false, 1)

theorem main : ∀ (n : ℕ) (rows : List ((Fin n → ℝ) × ℝ)) (x : Fin n → ℝ),
  let result := scan (fun r => decide ((∑ j, r.1 j * x j) ≤ r.2)) rows
  (result.1 = true ↔ x ∈ ⋂ r ∈ (rows.toFinset : Finset ((Fin n → ℝ) × ℝ)), {y | (∑ j, r.1 j * y j) ≤ r.2}) ∧ result.2 ≤ rows.length := by sorry
end OMA.S_mo_219057
