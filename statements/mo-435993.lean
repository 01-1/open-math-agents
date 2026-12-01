import Mathlib

/-!
# Reduction of a characteristic-two quadratic

Source: https://mathoverflow.net/questions/435993

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

When the linear coefficient a is nonzero, solving x²+a x+b=0 in a field of
characteristic two is equivalent to solving y²+y=b/a² with y=x/a. This is an
algebraic reduction only; it does not provide a finite-field root algorithm.
-/
namespace OMA.S_mo_435993

theorem main : ∀ {K : Type*} [Field K] [CharP K 2] (a b x : K) (ha : a ≠ 0),
    x^2 + a*x + b = 0 ↔ (x/a)^2 + x/a = b/a^2 := by
  sorry
end OMA.S_mo_435993
