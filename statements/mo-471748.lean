import Mathlib

/-! # Size and usual height of an algebraic number
Source: https://mathoverflow.net/questions/471748
-/
namespace OMA.S_mo_471748
open Polynomial

/-- `P` is the primitive positive-leading integer minimal polynomial of `a`.
`H` and `r` are the maxima defining the usual height and house, respectively;
`d` generates the ideal of integral multipliers. -/
theorem main : ∀ (a : ℂ) (P : ℤ[X]) (H r : ℝ) (d : ℤ),
    P.IsPrimitive → Irreducible P → 0 < P.leadingCoeff → aeval a P = 0 →
    IsGreatest {t : ℝ | ∃ k ≤ P.natDegree, t = |(P.coeff k : ℝ)|} H →
    IsGreatest {t : ℝ | ∃ b : ℂ, aeval b P = 0 ∧ t = ‖b‖} r →
    0 < d → (∀ u : ℤ, d ∣ u ↔ IsIntegral ℤ ((u : ℂ) * a)) →
    H ≥ Real.sqrt ((P.natDegree : ℝ) + 1) * max r (d : ℝ) := by sorry

end OMA.S_mo_471748
