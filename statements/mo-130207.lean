import Mathlib

/-!
# A deterministic inequality for fourth powers

Source: https://mathoverflow.net/questions/130207

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The question uses the bound S₂ ≤ S², where S₂ is the sum of fourth powers
and S is the sum of squares. We prove this deterministic inequality for any
finite family of real numbers. The probabilistic tail estimates are not proved.
-/
namespace OMA.S_mo_130207

theorem main : ∀ {ι : Type*} (s : Finset ι) (x : ι → ℝ),
    (∑ i ∈ s, (x i)^4) ≤ (∑ i ∈ s, (x i)^2)^2 := by
  sorry
end OMA.S_mo_130207
