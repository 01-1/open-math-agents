import Mathlib
/-! # Integrality certification for product of two matrices A B⁻¹
https://mathoverflow.net/questions/360988
-/
namespace OMA.S_mo_360988

theorem main : ∀ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 → B.det ≠ 0 →
    ((∀ i j, ∃ z : ℤ, ((A.map (Int.castRingHom ℚ)) * (B.map (Int.castRingHom ℚ))⁻¹) i j = (z : ℚ)) ↔
      ∀ i j, B.det ∣ (A * B.adjugate) i j) := by sorry
end OMA.S_mo_360988
