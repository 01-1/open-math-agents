import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# An integral Jacobson–Morozov theorem?

Source: https://mathoverflow.net/questions/360902

For every positive dimension and every unipotent matrix `m` in `SL(n, ℤ)`,
the question asks whether some positive level `k` admits a group homomorphism
from the principal congruence subgroup of `SL(2, ℤ)` to `SL(n, ℤ)`. The subgroup is the kernel of
entrywise reduction modulo `k`.
The homomorphism must send `upperUnipotent k`, the matrix with diagonal
entries 1, lower-left entry 0, and upper-right entry `k`, to `m` itself.
Unipotence means that the matrix minus the identity is nilpotent.
-/

namespace OMA.S_mo_360902

open scoped MatrixGroups

/-- The principal congruence subgroup of level `k` in `SL(2, ℤ)`. -/
def principalCongruence (k : ℕ) : Subgroup SL(2, ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod k))).ker

/-- The upper triangular unipotent at level `k`, regarded as an element of that level. -/
def upperUnipotent (k : ℕ) : principalCongruence k :=
  ⟨ModularGroup.T ^ (k : ℤ), by
    change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod k))
      (ModularGroup.T ^ (k : ℤ)) = 1
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (((ModularGroup.T ^ (k : ℤ)).val i j : ℤ) : ZMod k) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod k)) i j
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp⟩

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (m : SL(n, ℤ)),
      IsNilpotent ((m : Matrix (Fin n) (Fin n) ℤ) - 1) →
        ∃ (k : ℕ) (_ : 0 < k) (f : principalCongruence k →* SL(n, ℤ)),
          f (upperUnipotent k) = m := by
  sorry

end OMA.S_mo_360902
