import Mathlib
/-! # Lower bound for sum of (squared) distances under a minimum distance restriction
https://mathoverflow.net/questions/239192 -/
namespace OMA.S_mo_239192
abbrev Points := Fin 4 → ℝ × ℝ
def sqDist (p : Points) (i j : Fin 4) : ℝ := ((p i).1 - (p j).1)^2 + ((p i).2 - (p j).2)^2
def separated (p : Points) : Prop := ∀ i j, i < j → 1 ≤ sqDist p i j
def pairs (d : Fin 4 → Fin 4 → ℝ) : ℝ := d 0 1 + d 0 2 + d 0 3 + d 1 2 + d 1 3 + d 2 3
theorem main : IsLeast {s : ℝ | ∃ p : Points, separated p ∧ pairs (sqDist p) = s} 8 ∧
    IsLeast {s : ℝ | ∃ p : Points, separated p ∧ pairs (fun i j => Real.sqrt (sqDist p i j)) = s} (5 + Real.sqrt 3) := by sorry
end OMA.S_mo_239192
