import OMAStatements.S_mo_498193

open Matrix OMA.S_mo_498193
open scoped BigOperators

namespace IntegralBruhatProof

variable {R : Type*} [CommRing R] {n : ℕ}

private abbrev SquareMatrix (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

private theorem projection_sq (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (pivotProjection σ j : SquareMatrix R n) * pivotProjection σ j = pivotProjection σ j := by
  unfold pivotProjection
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : σ i ≤ σ j <;> simp [hi]

private theorem projection_upper (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (b : Fin n → Fin n) : (pivotProjection σ j : SquareMatrix R n).BlockTriangular b :=
  Matrix.blockTriangular_diagonal _

private theorem padded_upper (σ : Equiv.Perm (Fin n)) (j : Fin n)
    {b : Fin n → Fin n} {A : SquareMatrix R n} (hA : A.BlockTriangular b) :
    (paddedCorner (pivotProjection σ j) A).BlockTriangular b := by
  have hE := projection_upper (R := R) σ j b
  exact ((hE.mul hA).mul hE).add (Matrix.blockTriangular_one.sub hE)

private theorem padded_diag (σ : Equiv.Perm (Fin n)) (j i : Fin n) (A : SquareMatrix R n) :
    paddedCorner (pivotProjection σ j) A i i = if σ i ≤ σ j then A i i else 1 := by
  by_cases hi : σ i ≤ σ j <;>
    simp [paddedCorner, pivotProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, hi]

private theorem det_of_ordered_upper (σ : Equiv.Perm (Fin n)) {A : SquareMatrix R n}
    (hA : A.BlockTriangular σ) : A.det = ∏ i, A i i := by
  have hB : (A.submatrix σ.symm σ.symm).IsUpperTriangular := by
    intro i j hij
    apply hA
    simpa only [Equiv.apply_symm_apply, id_eq] using hij
  calc
    A.det = (A.submatrix σ.symm σ.symm).det := (Matrix.det_submatrix_equiv_self σ.symm A).symm
    _ = ∏ i, A (σ.symm i) (σ.symm i) := Matrix.det_of_isUpperTriangular hB
    _ = ∏ i, A i i := Equiv.prod_comp σ.symm (fun i ↦ A i i)

private theorem padded_det_unit (σ τ : Equiv.Perm (Fin n)) (j : Fin n) {A : SquareMatrix R n}
    (hA : A.BlockTriangular τ) (hAd : IsUnit A.det) :
    IsUnit (paddedCorner (pivotProjection σ j) A).det := by
  rw [det_of_ordered_upper τ (padded_upper σ j hA), IsUnit.prod_univ_iff]
  rw [det_of_ordered_upper τ hA, IsUnit.prod_univ_iff] at hAd
  intro i
  rw [padded_diag]
  split
  · exact hAd i
  · exact isUnit_one

private theorem upper_inverse {b : Fin n → Fin n} {A : SquareMatrix R n}
    (hA : A.BlockTriangular b) (hAd : IsUnit A.det) : (A⁻¹).BlockTriangular b := by
  let := (Matrix.isUnit_iff_isUnit_det A |>.mpr hAd).invertible
  exact Matrix.blockTriangular_inv_of_blockTriangular hA

private theorem preserves_prefix (σ : Equiv.Perm (Fin n)) (j : Fin n) {W : SquareMatrix R n}
    (hW : W.BlockTriangular σ) :
    W * pivotProjection σ j = pivotProjection σ j * W * pivotProjection σ j := by
  ext a b
  by_cases hb : σ b ≤ σ j
  · by_cases ha : σ a ≤ σ j
    · simp [pivotProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb]
    · have hab := hW (hb.trans_lt (lt_of_not_ge ha))
      simp [pivotProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, ha, hb, hab]
  · simp [pivotProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, hb]

private theorem multiply_padded {E U W : SquareMatrix R n}
    (hE : E * E = E) (hW : W * E = E * W * E) :
    paddedCorner E U * paddedCorner E W = paddedCorner E (U * W) := by
  have hEF : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hE, sub_self]
  have hFE : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self]
  have hFF : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.mul_sub, Matrix.mul_one, hFE, sub_zero]
  simp only [paddedCorner, Matrix.add_mul, Matrix.mul_add]
  have hcross₁ : E * U * E * (1 - E) = 0 := by
    rw [Matrix.mul_assoc, hEF, Matrix.mul_zero]
  have hcross₂ : (1 - E) * (E * W * E) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFE, Matrix.zero_mul, Matrix.zero_mul]
  rw [hcross₁, hcross₂, hFF, add_zero, zero_add]
  congr 1
  calc
    E * U * E * (E * W * E) = E * U * (E * (E * W * E)) := by
      rw [Matrix.mul_assoc (E * U)]
    _ = E * U * (E * W * E) := by
      rw [← Matrix.mul_assoc E (E * W), ← Matrix.mul_assoc E E W, hE]
    _ = E * (U * W) * E := by
      rw [← hW]
      simp only [Matrix.mul_assoc]

private theorem projection_mul_padded {E A : SquareMatrix R n} (hE : E * E = E) :
    E * paddedCorner E A = E * A * E := by
  rw [paddedCorner, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hE, sub_self, add_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE]

private theorem reindexed_factor_iff (M U V : SquareMatrix R n) (σ : Equiv.Perm (Fin n)) :
    M = U * (σ.toPEquiv.toMatrix : SquareMatrix R n) * V ↔ M.submatrix id σ = U * V.submatrix σ σ := by
  have hReindex :
      (U * (σ.toPEquiv.toMatrix : SquareMatrix R n) * V).submatrix id σ =
        U * V.submatrix σ σ := by
    simpa only [Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_submatrix,
      Matrix.submatrix_id_id, Function.comp_id, Function.id_comp] using
      (Matrix.submatrix_mul U (V.submatrix σ id) id id σ Function.bijective_id)
  rw [← hReindex]
  constructor
  · exact fun h ↦ congrArg (fun A : SquareMatrix R n ↦ A.submatrix id σ) h
  · intro h
    ext i j
    simpa using congrArg (fun A : SquareMatrix R n ↦ A i (σ.symm j)) h

private theorem test_of_factor {M U V : SquareMatrix R n} {σ : Equiv.Perm (Fin n)}
    (hU : IsUnit U) (hV : IsUnit V) (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hM : M = U * (σ.toPEquiv.toMatrix : SquareMatrix R n) * V) : passesPivotTest M σ := by
  have hN := (reindexed_factor_iff M U V σ).mp hM
  dsimp only [passesPivotTest]
  rw [hN]
  intro j
  let E : SquareMatrix R n := pivotProjection σ j
  let W : SquareMatrix R n := V.submatrix σ σ
  let C : SquareMatrix R n := paddedCorner E (U * W)
  let CU : SquareMatrix R n := paddedCorner E U
  let CW : SquareMatrix R n := paddedCorner E W
  have hw : W.BlockTriangular σ := fun _ _ h ↦ hv h
  have hWd : IsUnit W.det := by
    change IsUnit (V.submatrix σ σ).det
    rw [Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hE : E * E = E := projection_sq σ j
  have hW : W * E = E * W * E := preserves_prefix σ j hw
  have hProd : CU * CW = C := multiply_padded hE hW
  have hCU : IsUnit CU.det :=
    padded_det_unit σ (Equiv.refl _) j hu ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hCW : IsUnit CW.det := padded_det_unit σ σ j hw hWd
  have hC : IsUnit C.det := by
    rw [← hProd, Matrix.det_mul]
    exact hCU.mul hCW
  have hWE : W * E = E * CW := hW.trans (projection_mul_padded hE).symm
  have hCancel : U * W * E * C⁻¹ = U * E * CU⁻¹ := by
    calc
      U * W * E * C⁻¹ = U * E * CW * C⁻¹ := by
        rw [Matrix.mul_assoc U W E, hWE, ← Matrix.mul_assoc]
      _ = (U * E * CU⁻¹) * C * C⁻¹ := by
        rw [← hProd, ← Matrix.mul_assoc (U * E * CU⁻¹),
          Matrix.nonsing_inv_mul_cancel_right _ _ hCU]
      _ = U * E * CU⁻¹ := Matrix.mul_nonsing_inv_cancel_right _ _ hC
  have hUpper : (U * E * CU⁻¹).IsUpperTriangular :=
    (hu.mul (projection_upper σ j id)).mul
      (upper_inverse (padded_upper σ j hu) hCU)
  refine ⟨hC, ?_⟩
  intro i hi
  change (U * W * E * C⁻¹) i j = 0
  rw [hCancel]
  exact hUpper hi

private theorem factor_of_test {M : SquareMatrix R n} {σ : Equiv.Perm (Fin n)}
    (h : passesPivotTest M σ) :
    ∃ U V : SquareMatrix R n, IsUnit U ∧ IsUnit V ∧ U.IsUpperTriangular ∧ V.IsUpperTriangular ∧
      M = U * (σ.toPEquiv.toMatrix : SquareMatrix R n) * V := by
  let N : SquareMatrix R n := M.submatrix id σ
  let E (j : Fin n) : SquareMatrix R n := pivotProjection σ j
  let C (j : Fin n) : SquareMatrix R n := paddedCorner (E j) N
  let X : SquareMatrix R n := Matrix.of (fun i j ↦ (E j * (C j)⁻¹) i j)
  let U := N * X
  have hX : X.BlockTriangular σ := by
    intro i j hij
    change (E j * (C j)⁻¹) i j = 0
    simp [E, pivotProjection, Matrix.diagonal_mul, not_le_of_gt hij]
  have hEntry (i j : Fin n) : U i j = (N * E j * (C j)⁻¹) i j := by
    rw [Matrix.mul_assoc]
    simp only [U, Matrix.mul_apply, X, Matrix.of_apply]
  have hU : U.IsUpperTriangular := by
    intro i j hij
    exact (hEntry i j).trans ((h j).2 i hij)
  have hDiag (j : Fin n) : U j j = 1 := by
    have hEq : E j * (N * E j * (C j)⁻¹) = E j := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← projection_mul_padded (projection_sq σ j)]
      exact Matrix.mul_nonsing_inv_cancel_right _ _ (h j).1
    have hj := congrArg (fun A : SquareMatrix R n ↦ A j j) hEq
    rw [hEntry]
    simpa [E, pivotProjection, Matrix.diagonal_mul] using hj
  have hUd : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU]
    simp [hDiag]
  have hXd : IsUnit X.det := by
    have hMul : IsUnit (N.det * X.det) := by simpa only [U, Matrix.det_mul] using hUd
    exact ((Commute.all _ _).isUnit_mul_iff.mp hMul).2
  have hInv : (X⁻¹).BlockTriangular σ := upper_inverse hX hXd
  let V : SquareMatrix R n := (X⁻¹).submatrix σ.symm σ.symm
  have hVd : IsUnit V.det := by
    change IsUnit ((X⁻¹).submatrix σ.symm σ.symm).det
    rw [Matrix.det_submatrix_equiv_self]
    exact Matrix.isUnit_nonsing_inv_det X hXd
  have hV : V.IsUpperTriangular := by
    intro i j hij
    exact hInv (by simpa only [Equiv.apply_symm_apply, id_eq] using hij)
  refine ⟨U, V, (Matrix.isUnit_iff_isUnit_det U).mpr hUd,
    (Matrix.isUnit_iff_isUnit_det V).mpr hVd, hU, hV, ?_⟩
  apply (reindexed_factor_iff M U V σ).mpr
  have hBack : V.submatrix σ σ = X⁻¹ := by
    ext i j
    simp [V]
  rw [hBack]
  exact (Matrix.mul_nonsing_inv_cancel_right X N hXd).symm

end IntegralBruhatProof

theorem OMA.solution : type_of% @OMA.S_mo_498193.main := by
  intro R _ _ _ n M _
  constructor
  · rintro ⟨U, V, σ, hU, hV, hu, hv, hM⟩
    exact ⟨σ, IntegralBruhatProof.test_of_factor hU hV hu hv hM⟩
  · rintro ⟨σ, h⟩
    obtain ⟨U, V, hU, hV, hu, hv, hM⟩ := IntegralBruhatProof.factor_of_test h
    exact ⟨U, V, σ, hU, hV, hu, hv, hM⟩
