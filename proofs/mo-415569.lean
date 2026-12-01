import OMAStatements.S_mo_415569

open OMA.S_mo_415569 Matrix
open scoped MatrixOrder

namespace OMA_mo_415569_Proof

private lemma cof_mul (X Y : Matrix (Fin 3) (Fin 3) ℝ) : cof (X * Y) = cof X * cof Y := by
  rw [cof, cof, cof, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

private lemma cof_transpose (X : Matrix (Fin 3) (Fin 3) ℝ) : cof Xᵀ = (cof X)ᵀ := by
  simp [cof, Matrix.adjugate_transpose]

private lemma cof_one : cof 1 = 1 := by
  simp [cof, Matrix.adjugate_one]

private def cofDiag (d : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => d 1 * d 2
  | 1 => d 0 * d 2
  | 2 => d 0 * d 1

private lemma cof_diagonal (d : Fin 3 → ℝ) :
    cof (Matrix.diagonal d) = Matrix.diagonal (cofDiag d) := by
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cof, cofDiag, h0, h1, h2]

private lemma cofPolar_diagonal_one (d : Fin 3 → ℝ) :
    cofPolar (Matrix.diagonal d) 1 =
      Matrix.diagonal (fun i => match i with
        | 0 => (d 1 + d 2) / 2
        | 1 => (d 0 + d 2) / 2
        | 2 => (d 0 + d 1) / 2) := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ => (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hadd : Matrix.diagonal d + (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => d i + 1) := by
    rw [h1, ← Matrix.diagonal_add]
  simp only [cofPolar, hadd, cof_diagonal, cof_one]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [cofDiag]; try ring)

private lemma cof_det_ne_zero {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.det ≠ 0) :
    (cof P).det ≠ 0 := by
  have hmul : P.adjugate * P = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.adjugate_mul P
  have hdet := congrArg Matrix.det hmul
  simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  have hadj : P.adjugate.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact pow_ne_zero 3 hP hdet.symm
  simpa [cof, Matrix.det_transpose] using hadj

private lemma sqrt_posDef_props {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) :
    CFC.sqrt M * CFC.sqrt M = M ∧ (CFC.sqrt M)ᵀ = CFC.sqrt M ∧ IsUnit (CFC.sqrt M).det := by
  have h0 : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ M := Matrix.nonneg_iff_posSemidef.2 hM.posSemidef
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M h0
  have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)
  have hsymm : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    have h := hpsd.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    intro h0det
    have hdetM : M.det = 0 := by
      rw [← hsq, Matrix.det_mul, h0det, zero_mul]
    linarith [hM.det_pos]
  exact ⟨hsq, hsymm, isUnit_iff_ne_zero.2 hdet⟩

private lemma posDef_mul_transpose_self {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.det ≠ 0) :
    (C * Cᵀ).PosDef := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := Matrix.PosDef.one
  have hunit : IsUnit C.det := isUnit_iff_ne_zero.2 hC
  have hinj : Function.Injective (fun v => v ᵥ* C) := by
    intro x y hxy
    have := congrArg (fun v => v ᵥ* C⁻¹) hxy
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit] using this
  have h := h1.mul_mul_conjTranspose_same hinj
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma simul_diag {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      P.det ≠ 0 ∧ (∀ i, 0 < d i) ∧
      A = P * Matrix.diagonal d * Pᵀ ∧ B = P * Pᵀ := by
  set SB := CFC.sqrt B
  obtain ⟨hSB_sq, hSB_symm, hSB_unit⟩ := sqrt_posDef_props hB
  have hSB_inv_mul : SB⁻¹ * SB = 1 := Matrix.nonsing_inv_mul SB hSB_unit
  have hSB_mul_inv : SB * SB⁻¹ = 1 := Matrix.mul_nonsing_inv SB hSB_unit
  have hSB_inv_symm : (SB⁻¹)ᵀ = SB⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSB_symm]
  have hSB_inv_inj : Function.Injective (fun v => v ᵥ* (SB⁻¹)ᴴ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hSB_inv_symm]
    intro x y hxy
    have := congrArg (fun v => v ᵥ* SB) hxy
    simpa [Matrix.vecMul_vecMul, hSB_inv_mul] using this
  set M := SB⁻¹ * A * SB⁻¹
  have hM_pd : M.PosDef := by
    have h := hA.mul_mul_conjTranspose_same hSB_inv_inj
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial, hSB_inv_symm] using h
  have hM_herm : M.IsHermitian := hM_pd.isHermitian
  set Q : Matrix (Fin 3) (Fin 3) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set d : Fin 3 → ℝ := hM_herm.eigenvalues
  have hQ_mul_T : Q * Qᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ_T_mul : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hM_eq : M = Q * Matrix.diagonal d * Qᵀ := by
    have h := hM_herm.spectral_theorem
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hd_pos : ∀ i, 0 < d i := hM_pd.eigenvalues_pos
  set P := SB * Q
  have hQ_det : Q.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hQ_mul_T
    simp [Matrix.det_mul, h0] at this
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (isUnit_iff_ne_zero.1 hSB_unit) hQ_det
  refine ⟨P, d, hP_det, hd_pos, ?_, ?_⟩
  · calc A = 1 * A * 1 := by simp
      _ = (SB * SB⁻¹) * A * (SB⁻¹ * SB) := by rw [hSB_mul_inv, hSB_inv_mul]
      _ = SB * M * SB := by simp only [M, Matrix.mul_assoc]
      _ = SB * (Q * Matrix.diagonal d * Qᵀ) * SBᵀ := by rw [hM_eq, hSB_symm]
      _ = P * Matrix.diagonal d * Pᵀ := by
        simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
  · calc B = SB * 1 * SBᵀ := by rw [Matrix.mul_one, hSB_symm, hSB_sq]
      _ = SB * (Q * Qᵀ) * SBᵀ := by rw [hQ_mul_T]
      _ = P * Pᵀ := by simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma geomMean_congruence_diag {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.det ≠ 0)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) :
    geomMean (C * Matrix.diagonal v * Cᵀ) (C * Cᵀ) =
      C * Matrix.diagonal (fun i => Real.sqrt (v i)) * Cᵀ := by
  have hCC_pd : (C * Cᵀ).PosDef := posDef_mul_transpose_self hC
  set S := CFC.sqrt (C * Cᵀ)
  obtain ⟨hS_sq, hS_symm, hS_unit⟩ := sqrt_posDef_props hCC_pd
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  set U := S⁻¹ * C
  have hU_mul_T : U * Uᵀ = 1 := by
    calc U * Uᵀ = S⁻¹ * C * Cᵀ * (S⁻¹)ᵀ := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * (C * Cᵀ) * S⁻¹ := by rw [hS_inv_symm]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.mul_one]
  have hU_unit : IsUnit U.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have := congrArg Matrix.det hU_mul_T
    simp [Matrix.det_mul, h0] at this
  have hU_T_mul : Uᵀ * U = 1 := by
    have hU_T_eq : Uᵀ = U⁻¹ := by
      calc Uᵀ = (U⁻¹ * U) * Uᵀ := by rw [Matrix.nonsing_inv_mul U hU_unit, Matrix.one_mul]
        _ = U⁻¹ * (U * Uᵀ) := Matrix.mul_assoc _ _ _
        _ = U⁻¹ := by rw [hU_mul_T, Matrix.mul_one]
    rw [hU_T_eq, Matrix.nonsing_inv_mul U hU_unit]
  set R := Matrix.diagonal (fun i => Real.sqrt (v i))
  have hR_sq : R * R = Matrix.diagonal v := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact Real.mul_self_sqrt (hv i)
  have hR_psd : R.PosSemidef := Matrix.PosSemidef.diagonal fun i => Real.sqrt_nonneg (v i)
  have hX_psd : (Matrix.diagonal v).PosSemidef := Matrix.PosSemidef.diagonal hv
  have hURU_psd : (U * R * Uᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.mul_mul_conjTranspose_same U
  have hUXU_psd : (U * Matrix.diagonal v * Uᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX_psd.mul_mul_conjTranspose_same U
  have hinner_eq : S⁻¹ * (C * Matrix.diagonal v * Cᵀ) * S⁻¹ = U * Matrix.diagonal v * Uᵀ := by
    simp only [U, Matrix.transpose_mul, hS_inv_symm, Matrix.mul_assoc]
  have hsqrt_eq : CFC.sqrt (U * Matrix.diagonal v * Uᵀ) = U * R * Uᵀ := by
    rw [CFC.sqrt_eq_iff (U * Matrix.diagonal v * Uᵀ) (U * R * Uᵀ)
      (Matrix.nonneg_iff_posSemidef.2 hUXU_psd) (Matrix.nonneg_iff_posSemidef.2 hURU_psd)]
    calc U * R * Uᵀ * (U * R * Uᵀ)
        = U * R * (Uᵀ * U) * R * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (R * R) * Uᵀ := by rw [hU_T_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal v * Uᵀ := by rw [hR_sq]
  have hSU : S * U = C := by
    simp only [U, ← Matrix.mul_assoc, hS_mul_inv, Matrix.one_mul]
  have hU_T_S : Uᵀ * S = Cᵀ := by
    calc Uᵀ * S = Uᵀ * Sᵀ := by rw [hS_symm]
      _ = (S * U)ᵀ := (Matrix.transpose_mul S U).symm
      _ = Cᵀ := by rw [hSU]
  simp only [geomMean]
  change S * CFC.sqrt (S⁻¹ * (C * Matrix.diagonal v * Cᵀ) * S⁻¹) * S = C * R * Cᵀ
  rw [hinner_eq, hsqrt_eq]
  calc S * (U * R * Uᵀ) * S = (S * U) * R * (Uᵀ * S) := by simp only [Matrix.mul_assoc]
    _ = C * R * Cᵀ := by rw [hSU, hU_T_S]

private lemma am_gm_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x + y) / 2 - Real.sqrt (x * y) := by
  have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have h3 : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx.le y
  rw [h3]
  nlinarith

end OMA_mo_415569_Proof

open OMA_mo_415569_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_415569.main := by
  intro A B hA hB
  obtain ⟨P, d, hP_det, hd_pos, rfl, rfl⟩ := simul_diag hA hB
  set C := cof P
  have hC_det : C.det ≠ 0 := cof_det_ne_zero hP_det
  set D := Matrix.diagonal d
  have hcofA : cof (P * D * Pᵀ) = C * Matrix.diagonal (cofDiag d) * Cᵀ := by
    rw [cof_mul, cof_mul, cof_transpose, cof_diagonal]
  have hcofB : cof (P * Pᵀ) = C * Cᵀ := by
    rw [cof_mul, cof_transpose]
  have hcofAB : cof (P * D * Pᵀ + P * Pᵀ) = C * cof (D + 1) * Cᵀ := by
    have hfact : P * D * Pᵀ + P * Pᵀ = P * (D + 1) * Pᵀ := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hfact, cof_mul, cof_mul, cof_transpose]
  have hcofPolar : cofPolar (P * D * Pᵀ) (P * Pᵀ) = C * cofPolar D 1 * Cᵀ := by
    have hcofD : cof D = Matrix.diagonal (cofDiag d) := cof_diagonal d
    simp only [cofPolar, hcofAB, hcofA, hcofB, hcofD, cof_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hcofDiag_nonneg : ∀ i, 0 ≤ cofDiag d i := by
    intro i; fin_cases i <;> exact mul_nonneg (hd_pos _).le (hd_pos _).le
  have hgeom : geomMean (cof (P * D * Pᵀ)) (cof (P * Pᵀ)) =
      C * Matrix.diagonal (fun i => Real.sqrt (cofDiag d i)) * Cᵀ := by
    rw [hcofA, hcofB]
    exact geomMean_congruence_diag hC_det hcofDiag_nonneg
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, hcofPolar, hgeom]
  have hdiff_eq : C * cofPolar D 1 * Cᵀ - C * Matrix.diagonal (fun i => Real.sqrt (cofDiag d i)) * Cᵀ =
      C * (cofPolar D 1 - Matrix.diagonal (fun i => Real.sqrt (cofDiag d i))) * Cᵀ := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff_eq]
  have hdiag_psd : (cofPolar D 1 - Matrix.diagonal (fun i => Real.sqrt (cofDiag d i))).PosSemidef := by
    have heq : cofPolar D 1 - Matrix.diagonal (fun i => Real.sqrt (cofDiag d i)) =
        Matrix.diagonal (fun i => match i with
          | 0 => (d 1 + d 2) / 2 - Real.sqrt (d 1 * d 2)
          | 1 => (d 0 + d 2) / 2 - Real.sqrt (d 0 * d 2)
          | 2 => (d 0 + d 1) / 2 - Real.sqrt (d 0 * d 1)) := by
      rw [cofPolar_diagonal_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cofDiag]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact am_gm_sub (hd_pos 1) (hd_pos 2)
    · exact am_gm_sub (hd_pos 0) (hd_pos 2)
    · exact am_gm_sub (hd_pos 0) (hd_pos 1)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag_psd.mul_mul_conjTranspose_same C
