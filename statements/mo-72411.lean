import Mathlib

/-! # Bound on how many 2-colored graphs have maxredclique i, maxblueclique j
https://mathoverflow.net/questions/72411
-/
namespace OMA.S_mo_72411

/-- Count labeled red graphs (the blue graph is their complement). -/
noncomputable def count (i j n : ℕ) : ℕ :=
  (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.cliqueNum = i ∧ Gᶜ.cliqueNum = j)).card

/-- The total over positive orders is bounded by the number of all labeled graphs
at the first `2^(i+j+2)` positive orders. -/
theorem main : ∀ i j : ℕ, (∑' n : ℕ, (count i j (n+1) : ℝ)) ≤
    ∑ n ∈ Finset.range (2^(i+j+2)), (Fintype.card (SimpleGraph (Fin (n+1))) : ℝ) := by sorry
end OMA.S_mo_72411
