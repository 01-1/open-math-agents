import Mathlib

/-! Public key cryptography based on non-invertible matrices?
https://mathoverflow.net/questions/419082 -/

namespace OMA.S_mo_419082

/-- For the protocol using an agreed, public base matrix, the eavesdropper can
solve the two displayed linear matrix equations for `T` using only the public
transcript. Every solution gives the shared key by one matrix multiplication. -/
theorem main :
    ∀ (p n : ℕ) [Fact p.Prime],
      ∀ (M₀ : Matrix (Fin n) (Fin n) (ZMod p)), M₀.det = 0 →
      ∀ (a b : ℕ), 0 < a → 0 < b →
      ∀ (X_A X_B : (Matrix (Fin n) (Fin n) (ZMod p))ˣ),
      let M_A := M₀ ^ a
      let M_B := M₀ ^ b
      let P_A := M_A * (X_A : Matrix (Fin n) (Fin n) (ZMod p))
      let P_B := M_B * (X_B : Matrix (Fin n) (Fin n) (ZMod p))
      let S_A := M_A * P_B
      let S_B := M_B * P_A
      let solves := fun T => (P_A * T) * M₀ = M₀ * (P_A * T) ∧ (P_A * T) * P_B = S_A
      (∃ T, solves T) ∧ ∀ T, solves T →
        S_B * T = M_A * M_B ∧ S_B * T = M_B * M_A := by sorry

end OMA.S_mo_419082
