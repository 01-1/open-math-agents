import Mathlib
/-! # The log transform turns scalar multiplication into addition. Is there an analogous transformation for matrix-vector multiplication?
Source: https://mathoverflow.net/questions/348073

There is no universal reversible vector transform turning application of a nonsingular matrix into addition of a matrix-dependent offset, even in dimension two and requiring the rule only for positive inputs and outputs.
-/
namespace OMA.S_mo_348073
abbrev V := Fin 2 → ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def Positive (v : V) : Prop := ∀ i, 0 < v i
 theorem main : ∀ (G : Type*) [AddCommGroup G], ¬ ∃ (f : V → G) (c : M → G), Set.InjOn f {v | Positive v} ∧ ∀ (A : M) (v : V), A.det ≠ 0 → Positive v → Positive (A.mulVec v) → f (A.mulVec v) = c A + f v := by sorry
end OMA.S_mo_348073
