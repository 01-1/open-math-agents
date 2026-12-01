import Mathlib
/-! # A good way to bound the following exponential sum over Z/qZ involving linear forms?
https://mathoverflow.net/questions/330386
-/
namespace OMA.S_mo_330386
open Matrix
/-- The primitive triples are precisely the unimodular rows modulo q. -/
def primitive {q : ℕ} (a : Fin 3 → ZMod q) : Prop := ∃ b, a ⬝ᵥ b = 1
noncomputable def expSum {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℤ) (q : ℕ) [NeZero q] : ℂ := by
  classical
  exact ∑ a : Fin 3 → ZMod q, if primitive a then ∑ h : Fin n → ZMod q, ZMod.stdAddChar (a ⬝ᵥ ((A.map (Int.castRingHom (ZMod q))).mulVec h)) else 0
/-- Eventual exact vanishing (stronger than any of the proposed power bounds).
Full rational row rank is expressed by a nonzero maximal minor. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin 3) (Fin n) ℤ), (∃ j : Fin 3 → Fin n, (A.submatrix id j).det ≠ 0) → ∃ Q : ℕ, ∀ (q : ℕ) [NeZero q], Q < q → expSum A q = 0 := by sorry
end OMA.S_mo_330386
