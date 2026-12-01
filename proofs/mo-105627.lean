import OMAStatements.S_mo_105627
import Mathlib

open OMA.S_mo_105627
open scoped Matrix.Norms.Operator

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def J : M := !![1, 1; 0, 1]

private theorem jspec : spectrum ℂ J = {1} := by
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, J, Matrix.sub_apply, sub_eq_zero]

private theorem proj : IsSpectralProjection J {1} 1 := by
  refine ⟨by simp, Commute.one_right _, ?_, ?_⟩
  · intro z
    simp [← spectrum.mem_iff, jspec]
  · intro z
    simp [jspec]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105627.main) := by
  intro h
  classical
  have hr : spectralRadius ℂ J = 1 := by simp [spectralRadius, jspec]
  have he := h M J {1} (by simp [hr]) (by ext z; simp [jspec, hr]; aesop) 1 (fun _ => 1) (by simpa using proj) (by simpa using proj)
  have eq : J = 1 := by simpa using he
  have bad := congrFun (congrFun eq (0 : Fin 2)) (1 : Fin 2)
  norm_num [J, Matrix.one_apply] at bad
