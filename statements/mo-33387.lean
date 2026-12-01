import Mathlib

/-!
# An explicit formula for the Euler zigzag numbers
The Euler zigzag (up/down) number `A_n` is the number of alternating permutations of `n` elements.
The question states the explicit formula
`A_n = i^(n+1) * sum_{k=1}^{n+1} sum_{j=0}^{k} C(k,j) (-1)^j (k-2j)^(n+1) / (2^k i^k k)`.
This file formalizes the finite special cases `n = 0, ..., 6`: `A_n` is defined as the number of
permutations `s` of `Fin n` that go up at even positions and down at odd positions
(`s 0 < s 1 > s 2 < ...`), and the claim is that the formula (evaluated in the complex numbers)
equals this count. The formula for all `n` is not formalized.

Source: https://mathoverflow.net/questions/33387

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_33387

/-- Number of up/down (alternating) permutations of `Fin n`:
`s 0 < s 1 > s 2 < s 3 > ...`. -/
def zigzag (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Equiv.Perm (Fin n) =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      (if i.val % 2 = 0 then s i < s j else s j < s i)).card

/-- The explicit formula from the question, evaluated in `ℂ`. -/
noncomputable def formula (n : ℕ) : ℂ :=
  Complex.I ^ (n + 1) *
    ∑ k ∈ Finset.Icc 1 (n + 1), ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℂ) * (-1) ^ j * ((k : ℂ) - 2 * j) ^ (n + 1)) /
        (2 ^ k * Complex.I ^ k * k)

example : zigzag 4 = 5 := by decide +kernel

theorem main : ∀ n ∈ Finset.range 7, (zigzag n : ℂ) = formula n := by sorry

end OMA.S_mo_33387
