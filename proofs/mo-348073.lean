import OMAStatements.S_mo_348073
import Mathlib
open OMA.S_mo_348073
open Matrix
 theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro G _ ⟨f,c,hi,h⟩
  let A : M := !![0,1;1,0]
  let u : V := ![1,1]
  let v : V := ![1,2]
  let w : V := ![2,1]
  have hd : A.det ≠ 0 := by norm_num [A, Matrix.det_fin_two]
  have eu : A.mulVec u = u := by ext i; fin_cases i <;> norm_num [A,u,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have ev : A.mulVec v = w := by ext i; fin_cases i <;> norm_num [A,v,w,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have pu : Positive u := by intro i; fin_cases i <;> norm_num [u]
  have pv : Positive v := by intro i; fin_cases i <;> norm_num [v]
  have pw : Positive w := by intro i; fin_cases i <;> norm_num [w]
  have hu := h A u hd pu (by rw [eu]; exact pu)
  rw [eu] at hu
  have hc : c A = 0 := add_right_cancel (show c A + f u = 0 + f u by simpa using hu.symm)
  have hv := h A v hd pv (by rw [ev]; exact pw)
  rw [ev,hc,zero_add] at hv
  have he := congrFun (hi pw pv hv) 0
  norm_num [v,w] at he
