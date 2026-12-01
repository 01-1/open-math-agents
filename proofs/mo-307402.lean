import OMAStatements.S_mo_307402

open Matrix OMA.S_mo_307402

theorem unpack_symm {n : ℕ} (u : Upper n → ℝ) : (unpack u).IsSymm := by
  show (unpack u)ᵀ = unpack u
  ext i j
  change u (upperIndex j i) = u (upperIndex i j)
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · simp [le_antisymm hij hji]
    · simp [upperIndex, hij, hji]
  · simp [upperIndex, hij, le_of_not_ge hij]

theorem pack_unpack {n : ℕ} (u : Upper n → ℝ) : pack (unpack u) = u := by
  funext p
  rcases p with ⟨⟨i, j⟩, hij⟩
  simp [pack, unpack, upperIndex, hij]

theorem unpack_pack {n : ℕ} {X : Mat n} (hX : X.IsSymm) : unpack (pack X) = X := by
  ext i j
  by_cases hij : i ≤ j
  · simp [pack, unpack, upperIndex, hij]
  · have h := congrArg (fun M : Mat n => M i j) hX
    simpa [pack, unpack, upperIndex, hij] using h

theorem applyEquation_symm {n : ℕ} (A B : Mat n) (c : ℝ) {X : Mat n} (hX : X.IsSymm) :
    (applyEquation A B c X).IsSymm := by
  change Xᵀ = X at hX
  show (applyEquation A B c X)ᵀ = applyEquation A B c X
  simp [applyEquation, Matrix.transpose_add, Matrix.transpose_smul, hX, add_comm]

theorem compressed_mulVec {n : ℕ} (A B : Mat n) (c : ℝ) (u : Upper n → ℝ) :
    (compressed A B c).mulVec u = pack (applyEquation A B c (unpack u)) := by
  classical
  have expand : (∑ q : Upper n, u q • unpack (Pi.single q 1)) = unpack u := by
    ext i j
    simp [Matrix.sum_apply, Matrix.smul_apply, unpack, Pi.single_apply, mul_ite]
  have applyExpand :
      applyEquation A B c (∑ q : Upper n, u q • unpack (Pi.single q 1)) =
        ∑ q : Upper n, u q • applyEquation A B c (unpack (Pi.single q 1)) := by
    simp [applyEquation, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.transpose_sum, Matrix.transpose_smul, Finset.smul_sum, Finset.sum_add_distrib,
      smul_add, smul_comm c]
  funext p
  rw [← expand, applyExpand]
  simp [compressed, Matrix.mulVec, dotProduct, pack, Matrix.sum_apply, Matrix.smul_apply,
    mul_comm]

theorem sampleB_posDef : sampleB.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · show sampleB.conjTranspose = sampleB
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sampleB]
  · intro v hv
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      apply hv
      funext i
      fin_cases i <;> simp [h.1, h.2]
    simp [sampleB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hq := sq_nonneg (v 0 + v 1)
    rcases hne with h₀ | h₁
    · nlinarith [sq_pos_of_ne_zero h₀, sq_nonneg (v 1)]
    · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h₁]

theorem OMA.solution : type_of% @OMA.S_mo_307402.main := by
  constructor
  · intro n A B D c hD
    refine ⟨?_, fun X hX => unpack_pack hX⟩
    intro u
    refine ⟨unpack_symm u, pack_unpack u, ?_⟩
    rw [compressed_mulVec]
    constructor
    · intro h
      rw [h]
    · intro h
      have hsymm := applyEquation_symm A B c (unpack_symm u)
      rw [← unpack_pack hsymm, ← unpack_pack hD, h]
  · refine ⟨?_, sampleB_posDef, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sampleA, Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    · intro t
      have h : (sampleA - t • 1).det = (t - 1) * (t - 2) := by
        simp [sampleA, Matrix.det_fin_two]
        ring
      rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro t
      have h : (sampleB - t • 1).det = (t - 4) * (t - 14) := by
        simp [sampleB, Matrix.det_fin_two]
        ring
      rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · show sampleXᵀ = sampleX
      simp [sampleX]
    · intro h
      have he := congrArg (fun X : Mat 2 => X 0 0) h
      norm_num [sampleX] at he
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [applyEquation, sampleA, sampleB, sampleX, Matrix.mul_apply, Fin.sum_univ_two]
