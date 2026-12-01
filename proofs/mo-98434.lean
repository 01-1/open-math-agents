import OMAStatements.S_mo_98434
import Mathlib
open Matrix OMA.S_mo_98434

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  intro n hn a d l hC hd hl x
  have hF : (F n).det ≠ 0 := by
    unfold F
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    exact Fin.ext ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_inj i.isLt j.isLt hij)
  let C := (Matrix.circulant a).map ((↑) : ℝ → ℂ)
  let D := diagonal (fun i => (d i : ℂ))
  have he : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) x - (C + D)) * F n = Matrix.of (fun i j => (x - d i - l j) * F n i j) := by
    rw [Matrix.sub_mul, Matrix.add_mul, show C * F n = _ from hl]
    ext i j
    simp [D, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  change x ∈ spectrum ℂ (C + D) ↔ _
  rw [← he, Matrix.det_mul, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  simp [isUnit_iff_ne_zero, hF]
