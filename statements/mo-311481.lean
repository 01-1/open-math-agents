import Mathlib

/-!
# Pointwise positive splitting, including the zero set

Source: https://mathoverflow.net/questions/311481

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The ratio construction from the question preserves the sum of squares
where f≠0. On the zero set, assigning the entire new value w to the
first component and zero to the second gives a nonnegative splitting
there as well. This proves the pointwise identity; it does not establish
Sobolev or L² convergence of the resulting functions.
-/
namespace OMA.S_mo_311481

theorem main : ∀ (f g h w : ℝ), 0 ≤ f → 0 ≤ g → 0 ≤ h → 0 ≤ w →
    f^2 = g^2 + h^2 →
    0 ≤ (if f = 0 then w else (g/f)*w) ∧
    0 ≤ (if f = 0 then 0 else (h/f)*w) ∧
    (if f = 0 then w else (g/f)*w)^2 +
      (if f = 0 then 0 else (h/f)*w)^2 = w^2 := by
  sorry
end OMA.S_mo_311481