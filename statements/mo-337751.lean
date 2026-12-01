import Mathlib

/-!
# The root-element addition law in SL₃

Source: https://mathoverflow.net/questions/337751

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For n=3, the elementary matrices e₁,₃(m) displayed in the question satisfy
an additive one-parameter law and have determinant one. This records a concrete
property of the family; it does not characterize the corresponding elements
in general Chevalley groups.
-/
namespace OMA.S_mo_337751

noncomputable def e (m : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, m; 0, 1, 0; 0, 0, 1]

theorem main (m k : ℤ) : e m * e k = e (m+k) ∧ (e m).det = 1 := by
  sorry
end OMA.S_mo_337751