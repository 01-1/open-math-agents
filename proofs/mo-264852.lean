import OMAStatements.S_mo_264852
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m _ _ A B C _ _ hC
  let _ := hC.invertible
  have hD : IsUnit (-C) := hC.neg
  let _ := hD.invertible
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hD).ne_zero
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fromBlocks₂₂, invOf_neg, Matrix.invOf_eq_nonsing_inv]
  simp [hd, Matrix.mul_neg, Matrix.neg_mul]
