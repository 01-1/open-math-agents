import Mathlib.GroupTheory.PresentedGroup

/-!
# Stallings' conjecture for geodesic braid words

Kirby's list, Problem 1.8: https://math.berkeley.edu/~kirby/problems.ps.gz
MathOverflow discussion: https://mathoverflow.net/questions/465848/problem-1-8-from-kirbys-list

The conjecture is interpreted as extension by a copy of the final
*signed* letter; appending its inverse would trivially cancel.
-/

namespace OMA.S_mo_465848

/-- The defining relators for the Artin presentation of the braid group. -/
def artinRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | ∃ i j : Fin (n - 1),
    let a := FreeGroup.of i
    let b := FreeGroup.of j
    ((i.val + 1 = j.val) ∧ r = (a * b * a) * (b * a * b)⁻¹) ∨
    ((i.val + 1 < j.val) ∧ r = (a * b) * (b * a)⁻¹)}

/-- The group of braids on `n` strands. -/
abbrev Braid (n : ℕ) := PresentedGroup (artinRelators n)

/-- `true` marks a positive crossing; `false` marks its inverse. -/
abbrev Letter (n : ℕ) := Fin (n - 1) × Bool

def evalLetter {n : ℕ} (a : Letter n) : Braid n :=
  let g : Braid n := PresentedGroup.of a.1
  if a.2 then g else g⁻¹

def evalWord {n : ℕ} (w : List (Letter n)) : Braid n :=
  (w.map evalLetter).prod

/-- A word is geodesic if no shorter word represents the same braid. -/
def IsGeodesic {n : ℕ} (w : List (Letter n)) : Prop :=
  ∀ v : List (Letter n), evalWord v = evalWord w → w.length ≤ v.length

/-- Appending a copy of the last signed letter preserves geodesicity. -/
theorem main (n : ℕ) (w : List (Letter n)) (a : Letter n) :
    IsGeodesic (w ++ [a]) → IsGeodesic (w ++ [a, a]) := by
  sorry

end OMA.S_mo_465848
