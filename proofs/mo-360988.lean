import OMAStatements.S_mo_360988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360988.main := by
  intro n hn A B hA hB
  let f := Int.castRingHom ℚ
  have hd : (B.det : ℚ) ≠ 0 := by exact_mod_cast hB
  have D : (B.map f).det = f B.det := (f.map_det B).symm
  have J : (B.map f).adjugate = B.adjugate.map f := (f.map_adjugate B).symm
  have h (i j : Fin n) : (A.map f * (B.map f)⁻¹) i j = (((A * B.adjugate) i j : ℤ) : ℚ) / B.det := by
    rw [Matrix.inv_def, D, J, Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, div_eq_inv_mul]
    rfl
  constructor
  · intro H i j
    obtain ⟨z,hz⟩ := H i j
    rw [h, div_eq_iff hd] at hz
    refine ⟨z, ?_⟩
    rw [mul_comm] at hz
    exact_mod_cast hz
  · intro H i j
    obtain ⟨z,hz⟩ := H i j
    refine ⟨z, ?_⟩
    rw [h, div_eq_iff hd, hz, Int.cast_mul, mul_comm]
