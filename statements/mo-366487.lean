import Mathlib

/-!
# Clarification regarding the definition of absolute height of an algebraic number

Source: https://mathoverflow.net/questions/366487
Credit: @lucataco

The asker quotes, from page 1-2 of arXiv:0906.4286, Mahler's inequality
  `|α₁ - α₂| ≥ H(α₁)^(-(d-1))`                                        (1)
'for all pairs of conjugate algebraic numbers α₁ and α₂ of degree d', where H(α) is
described there as 'the absolute height of the minimal polynomial of α over ℤ'.
The asker then recalls the absolute logarithmic height
  `h(α) = ∑_{v ∈ M_K} ([K_v : ℚ_v] / [K : ℚ]) log max {1, |α|_v}`
and, for algebraic integers α, the multiplicative height `H(α) = e^{h(α)}`, and asks:
'is this multiplicative height the same one as referred to by the H(α) occurring in
equation (1)?', adding that from Mahler's bound (2) they could only derive
`|α₁ - α₂| > H(α)^(-d²)` and asking 'how (1) exactly follows from (2) with H(α) denoting the
multiplicative height in both inequalities'.

Status on the page: no answer and no comments.

What `main` states: inequality (1) with H the multiplicative height `e^{h}` of the question,
for every algebraic integer α₁ and every conjugate α₂ ≠ α₁. Encoding:
* algebraic numbers are complex numbers; α₁ is an algebraic integer (`IsIntegral ℤ α₁`),
  because the asker introduces `H = e^{h}` for algebraic integers;
* α₂ is a conjugate of α₁: a root of the minimal polynomial `minpoly ℚ α₁`, and α₂ ≠ α₁;
  the degree d is `(minpoly ℚ α₁).natDegree`;
* H(α₁) is Mathlib's absolute multiplicative height `NumberField.absMulHeight₁ α₁`, that is
  the product over all places v of ℚ(α₁) of `max {1, |α₁|_v}` (archimedean places counted
  with their local degree), raised to the power `1 / [ℚ(α₁) : ℚ]`; this is exactly `e^{h(α₁)}`
  with h as written in the question (h does not depend on the choice of K);
* the right side of (1) is the real power `H(α₁) ^ (-(d - 1))`.
So `main` holds exactly when the multiplicative height of the question can serve as the H of
inequality (1) for algebraic integers; a proof of `main` answers the question yes, a disproof
answers it no. Not stated here: the side question of how (1) is derived from Mahler's
inequality (2), and which height the cited paper actually uses.
-/

namespace OMA.S_mo_366487

open Polynomial

theorem main : ∀ α₁ α₂ : ℂ, IsIntegral ℤ α₁ → aeval α₂ (minpoly ℚ α₁) = 0 → α₁ ≠ α₂ →
    NumberField.absMulHeight₁ α₁ ^ (-(((minpoly ℚ α₁).natDegree : ℝ) - 1)) ≤ ‖α₁ - α₂‖ := by
  sorry

end OMA.S_mo_366487
