import OMAStatements.S_mo_344894

namespace OMA.X_mo_344894

open OMA.S_mo_344894

theorem mvm_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) R) (S : Fin n → M) :
    matVecMul P (matVecMul Q S) = matVecMul (P * Q) S := by
  funext i
  simp only [matVecMul, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem mvm_smul_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (d : R) (S : Fin n → M) : matVecMul (d • (1 : Matrix (Fin n) (Fin n) R)) S = d • S := by
  funext i
  simp only [matVecMul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply]

end OMA.X_mo_344894

open OMA.S_mo_344894 OMA.X_mo_344894 in
theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hdet hdiv T
  choose S' hS' using fun j => hdiv P.det hdet (T j)
  refine ⟨matVecMul P.adjugate S', ?_⟩
  rw [mvm_mul, Matrix.mul_adjugate, mvm_smul_one]
  funext j
  exact hS' j
