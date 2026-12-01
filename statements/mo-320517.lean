import Mathlib

/-!
# Leyland numbers that are squares
Leyland numbers are the integers x^y + y^x with x, y > 1 (and also 3). The question observes
that 100 = 2^6 + 6^2 is a square Leyland number and that, among the first 5000 Leyland
numbers (OEIS A076980), it is the only square, and asks whether there are others.

This file formalizes only a finite special case of that observation: 100 = 6^2 + 2^6 is a
square, and for all integers 2 <= y < x <= 40 the number x^y + y^x is a square only for
(x, y) = (6, 2). The question for all Leyland numbers (and the extra value 3) is not
formalized.

Source: https://mathoverflow.net/questions/320517

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_320517

theorem main :
    (6 ^ 2 + 2 ^ 6 = 10 ^ 2) ∧
    ∀ x y : ℕ, 2 ≤ y → y < x → x ≤ 40 → IsSquare (x ^ y + y ^ x) → x = 6 ∧ y = 2 := by sorry

end OMA.S_mo_320517
