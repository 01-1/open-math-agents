import Mathlib

/-!
# A sufficient root bound for a monic quadratic

Source: https://mathoverflow.net/questions/439380

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For degree two, the coefficient condition 2|a|+|b|<4 guarantees that every
root of z²+az+b lies in the open disk of radius two. This supplies one
sufficient event, not the probability or its large-degree asymptotics.
-/
namespace OMA.S_mo_439380

theorem main : ∀ (a b z : ℂ) (hcoeff : 2 * ‖a‖ + ‖b‖ < 4) (hroot : z^2 + a*z + b = 0), ‖z‖ < 2 := by
  sorry
end OMA.S_mo_439380
