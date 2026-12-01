import OMAStatements.S_mo_139028
import Mathlib
open TensorProduct
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139028.main) := by
  intro H
  let R := ZMod 4
  let M : Matrix (Fin 1) (Fin 1) R := fun _ _ => 2
  have h := H R R 1 1 M
  have hm : M = 0 := h (by
    intro p
    ext i j
    change (1 : p.asIdeal.ResidueField) ⊗ₜ[R] (2 : R) = 0
    have hnil : (2 : R)^2 = 0 := by decide
    have hp := p.isPrime.mem_of_pow_mem 2 (hnil ▸ p.asIdeal.zero_mem : (2 : R)^2 ∈ p.asIdeal)
    have hz := Ideal.algebraMap_residueField_eq_zero.mpr hp
    calc
      _ = (1 : p.asIdeal.ResidueField) ⊗ₜ[R] ((2 : R) • (1 : R)) := by simp
      _ = ((2 : R) • (1 : p.asIdeal.ResidueField)) ⊗ₜ[R] (1 : R) := TensorProduct.tmul_smul _ _ _
      _ = 0 := by rw [Algebra.smul_def, hz]; simp)
  have he := congrFun (congrFun hm 0) 0
  exact (by decide : (2 : R) ≠ 0) he
