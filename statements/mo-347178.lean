import Mathlib

/-!
# Gradient-step supremum when a maximum is attained

Source: https://mathoverflow.net/questions/347178

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

If f on a real Hilbert space attains its global maximum at a, then every
value f(x+∇f(x)) is at most f(a), and equality is achieved at x=a. This
settles the question whenever the maximum is attained; it does not treat
the case in which the supremum is unattained. Mathlib defines the gradient
as zero when the derivative does not exist, so the result also applies to
functions beyond the C¹ class asked about.
-/
namespace OMA.S_mo_347178

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (a : E),
    (∀ x, f x ≤ f a) →
    (∀ x, f (x + gradient f x) ≤ f a) ∧ f (a + gradient f a) = f a := by
  sorry
end OMA.S_mo_347178