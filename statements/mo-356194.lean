import Mathlib

/-! # Module structure for ℤ
Source: https://mathoverflow.net/questions/356194
-/
namespace OMA.S_mo_356194

universe u

theorem main : ∀ (R : Type u) [Ring R],
    (∃ e : Module R ℤ ≃ (R →+* ℤ), ∀ (M : Module R ℤ) (r : R) (z : ℤ),
      M.smul r z = e M r * z) ∧
    (Nonempty (Module R ℤ) ↔ ∃ (I : Ideal R) (_ : I.IsTwoSided),
      Nonempty (R ⧸ I ≃+* ℤ)) := by sorry

end OMA.S_mo_356194
