import OMAStatements.S_mo_363058
import Mathlib
open OMA.S_mo_363058 Matrix
 theorem OMA.solution : type_of% @OMA.S_mo_363058.main := by
  intro a b p q z hab hz
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrArg (fun M : Matrix I I ℂ => M 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, B] at e
    apply hab
    have ez : ((a : ℂ) - b) * z = 0 := by linear_combination e
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right hz)
  · intro h
    have e := congrFun h (0, 1)
    norm_num [v] at e
  · funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, L, A, B, Matrix.kronecker_apply, v] <;> ring
