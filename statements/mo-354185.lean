import Mathlib

/-! # Variational forms of non-convex functions
Source: https://mathoverflow.net/questions/354185
-/
namespace OMA.S_mo_354185

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Fenchel conjugate on the continuous real dual, allowing an infinite supremum. -/
noncomputable def conjugate (f : E → ℝ) (v : E →L[ℝ] ℝ) : EReal :=
  ⨆ x, ((v x - f x : ℝ) : EReal)

noncomputable def biconjugate (f : E → ℝ) (x : E) : EReal :=
  ⨆ v : E →L[ℝ] ℝ, (v x : EReal) - conjugate f v

/-- Any attained minimum is preserved, in value and attainment, by biconjugation;
no convexity or finite dimension is needed. -/
theorem main : ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : E → ℝ) (a : E) (h : ∀ x, f a ≤ f x),
    biconjugate f a = (f a : EReal) ∧ ∀ x, biconjugate f a ≤ biconjugate f x := by sorry

end OMA.S_mo_354185
