import OMAStatements.S_mo_419082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419082.main := by
  intro p n hp M₀ hsing a b ha hb X_A X_B M_A M_B P_A P_B S_A S_B solves
  have hcomm : Commute M_A M_B := (Commute.refl M₀).pow_pow a b
  constructor
  · refine ⟨↑(X_A⁻¹), ?_⟩
    have hA : P_A * (↑(X_A⁻¹) : Matrix (Fin n) (Fin n) (ZMod p)) = M_A := by
      dsimp [P_A]
      rw [mul_assoc, Units.mul_inv, mul_one]
    dsimp only [solves]
    rw [hA]
    exact ⟨((Commute.refl M₀).pow_left a).eq, rfl⟩
  · intro T hT
    obtain ⟨hc, he⟩ := hT
    have hc' : Commute (P_A * T) M_B := (show Commute (P_A * T) M₀ from hc).pow_right b
    have he' : (P_A * T) * M_B = M_A * M_B := by
      have h := congrArg (fun Z : Matrix (Fin n) (Fin n) (ZMod p) => Z * (↑(X_B⁻¹) : Matrix (Fin n) (Fin n) (ZMod p))) he
      simpa only [S_A,P_B,mul_assoc, Units.mul_inv, mul_one] using h
    have hk : S_B * T = M_A * M_B := calc
      S_B * T = M_B * (P_A * T) := mul_assoc _ _ _
      _ = (P_A * T) * M_B := hc'.eq.symm
      _ = M_A * M_B := he'
    exact ⟨hk, hk.trans hcomm.eq⟩
