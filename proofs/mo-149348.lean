import OMAStatements.S_mo_149348
import Mathlib
open scoped Matrix TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_149348.main := by
  intro A _ _ _ ι _ _ U hd hu
  let E : Matrix ι ι A := fun i j => algebraMap ℂ A (Coalgebra.counit (R := ℂ) (U i j))
  let L : Matrix ι ι A := fun i j => HopfAlgebra.antipode ℂ (U i j)
  have hLU : L * U = E := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    have h := DFunLike.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := ℂ) (A := A)) (U i j)
    simpa [L, E, LinearMap.comp_apply, hd, map_sum] using h
  have hEU : E * U = U := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    have h := DFunLike.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := ℂ) (A := A)) (U i j)
    have h' := congrArg (TensorProduct.lid ℂ A) h
    simpa [E, LinearMap.comp_apply, hd, map_sum, Algebra.smul_def] using h'
  have hUU : U * star U = 1 := hu.2
  have he : E = 1 := by
    calc
      E = E * (U * star U) := by rw [hUU, mul_one]
      _ = 1 := by rw [← mul_assoc, hEU, hUU]
  have hl : L = star U := by
    calc
      L = L * (U * star U) := by rw [hUU, mul_one]
      _ = star U := by rw [← mul_assoc, hLU, he, one_mul]
  intro i j
  exact congrArg (fun M : Matrix ι ι A => M i j) hl
