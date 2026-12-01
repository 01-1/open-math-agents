import Mathlib

/-!
# The six-point chord configuration

Source: https://mathoverflow.net/questions/264320

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

On six cyclically labeled points, excluding the point itself and its two
nearest neighbors in either direction leaves exactly the opposite point.
The opposite-point map is a fixed-point-free involution. Therefore there
is exactly one permitted pairing in this case, as stated in the question.
The count for larger numbers of points is not addressed.
-/
namespace OMA.S_mo_264320

theorem main :
    (∀ i j : ZMod 6, (j ≠ i ∧ j ≠ i+1 ∧ j ≠ i-1 ∧
      j ≠ i+2 ∧ j ≠ i-2) ↔ j = i+3) ∧
    (∀ i : ZMod 6, (i+3)+3 = i ∧ i+3 ≠ i) := by
  sorry
end OMA.S_mo_264320