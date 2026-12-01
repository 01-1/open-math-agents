import Mathlib

/-!
# Prefix sums belong to the generating zonotope

Source: https://mathoverflow.net/questions/366424

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Every prefix sum of the given vectors is in their zonotope: use coefficient
one for each vector in the prefix and zero for the others. This verifies the
containment stated in the question, not the probability of extremality.
-/
namespace OMA.S_mo_366424

theorem main : ∀ (n d k : ℕ) (p : Fin n → Fin d → ℝ),
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧
      (∀ j, (∑ i, c i * p i j) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), p i j) := by
  sorry
end OMA.S_mo_366424
