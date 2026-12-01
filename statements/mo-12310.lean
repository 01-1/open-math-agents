import Mathlib
/-! # Counting subgraphs of bipartite graphs
https://mathoverflow.net/questions/12310 -/
namespace OMA.S_mo_12310
open Finset Polynomial
open scoped BigOperators
/-- The two vertex classes are separately indexed; `E i j` records a cross edge. -/
def deg {a b : ℕ} (E : Fin a → Fin b → Bool) (A : Finset (Fin a)) (j : Fin b) : ℕ := (A.filter (fun i => E i j)).card

theorem main : ∀ (a b m : ℕ) (_ : m ≤ a+b) (E : Fin a → Fin b → Bool),
  (∑ A ∈ (univ : Finset (Fin a)).powerset, ∑ B ∈ (univ : Finset (Fin b)).powerset,
    if A.card + B.card = m ∧ Odd (∑ j ∈ B, deg E A j) then (1:ℤ) else 0) =
  (∑ A ∈ (univ : Finset (Fin a)).powerset,
    ((X^(A.card) * ((1+X)^b - ∏ j : Fin b, (1 + C ((-1:ℤ)^(deg E A j)) * X)) : ℤ[X]).coeff m)) / 2 := by sorry
end OMA.S_mo_12310
