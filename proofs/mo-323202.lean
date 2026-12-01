import OMAStatements.S_mo_323202

open Matrix OMA.S_mo_323202

theorem mo323202_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) (v : ι → ℝ) :
    (A.updateRow i v).det = ∑ j, v j * A.adjugate j i := by
  have hv : (∑ j, v j • (Pi.single j (1 : ℝ) : ι → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hv]
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  change D (Function.update (fun k l : ι => A k l) i (∑ j, v j • Pi.single j (1 : ℝ))) = _
  rw [D.map_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (A.updateRow i (v j • Pi.single j 1)).det = _
  rw [Matrix.det_updateRow_smul, Matrix.adjugate_apply]

theorem mo323202_det_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (A + vecMulVec u v).det = A.det + ∑ i, ∑ j, (u i * v j) * A.adjugate j i := by
  classical
  let W := vecMulVec u v
  let t : Finset (Finset ι) := insert ∅ (Finset.univ.image fun i : ι => {i})
  have hout (s : Finset ι) (hs : s ∉ t) : Matrix.det (s.piecewise W A) = 0 := by
    have hn : s ≠ ∅ := by
      intro he
      subst s
      exact hs (by simp [t])
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hsi : s ≠ {i} := by
      intro he
      subst s
      exact hs (by simp [t])
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
      by_contra! h
      exact hsi (Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, h⟩)
    let M : Matrix ι ι ℝ := s.piecewise (fun _ => v) A
    have he : s.piecewise W A = (fun k => (if k ∈ s then u k else 1) • M k : Matrix ι ι ℝ) := by
      ext k l
      by_cases hk : k ∈ s <;> simp [M, W, hk, Finset.piecewise, Matrix.vecMulVec_apply]
    rw [he]
    let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
    change D (fun k => (if k ∈ s then u k else 1) • (fun l : ι => M k l)) = 0
    rw [D.map_smul_univ]
    have hM : M.det = 0 :=
      Matrix.det_zero_of_row_eq hji (by simp [M, Finset.piecewise, hi, hj])
    change _ • M.det = 0
    rw [hM, smul_zero]
  have hsingle (i : ι) : Matrix.det (({i} : Finset ι).piecewise W A) =
      u i * (A.updateRow i v).det := by
    have he : ({i} : Finset ι).piecewise W A = A.updateRow i (u i • v) := by
      ext k l
      by_cases hk : k = i <;> simp [Finset.piecewise, Matrix.updateRow_apply, W, hk,
        Matrix.vecMulVec_apply]
    rw [he, Matrix.det_updateRow_smul]
  have hinj : Function.Injective (fun i : ι => ({i} : Finset ι)) := by
    intro i j h
    simpa using h
  have ht0 : (∅ : Finset ι) ∉ Finset.univ.image (fun i : ι => ({i} : Finset ι)) := by simp
  rw [add_comm]
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  change D ((fun (i j : ι) => W i j) + (fun (i j : ι) => A i j)) = _
  rw [D.map_add_univ]
  change (∑ s : Finset ι, Matrix.det (s.piecewise W A)) = _
  rw [← Finset.sum_subset (Finset.subset_univ t) (fun s _ hs => hout s hs)]
  rw [show t = insert ∅ (Finset.univ.image fun i : ι => {i}) from rfl, Finset.sum_insert ht0,
    Finset.sum_image (fun i _ j _ h => hinj h)]
  simp only [hsingle, mo323202_update]
  change A.det + _ = A.det + _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mo323202_det_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (A - vecMulVec u v).det = A.det - ∑ i, ∑ j, (u i * v j) * A.adjugate j i := by
  have h : A - vecMulVec u v = A + vecMulVec (-u) v := by
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [h, mo323202_det_add, sub_eq_add_neg]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem mo323202_factor {n : ℕ} (X : Mat n) (h : vanishingTwoMinors X) :
    ∃ b c : Fin n → ℝ, X = vecMulVec b c := by
  classical
  by_cases hz : X = 0
  · exact ⟨0, 0, by simp [hz]⟩
  have hsome : ∃ i j, X i j ≠ 0 := by
    by_contra! hall
    apply hz
    ext i j
    exact hall i j
  obtain ⟨i, j, hij⟩ := hsome
  refine ⟨fun k => X k j, fun l => X i l / X i j, ?_⟩
  ext k l
  rw [Matrix.vecMulVec_apply, ← mul_div_assoc, eq_div_iff hij]
  exact h k i l j

theorem mo323202_equation {n : ℕ} (A : Mat n) (b c : Fin n → ℝ) :
    equalMinors (A - vecMulVec b c) A⁻¹ ↔
      ∀ s : Finset (Fin n),
        cofactorSum A (vecMulVec b c) s = (principal A s).det - (principal A⁻¹ s).det := by
  classical
  unfold equalMinors
  apply forall_congr'
  intro s
  have hs : principal (A - vecMulVec b c) s =
      principal A s - vecMulVec (fun i : s => b i.1) (fun j : s => c j.1) := by
    ext i j
    rfl
  rw [hs, mo323202_det_sub]
  simp only [cofactorSum, Matrix.vecMulVec_apply]
  constructor <;> intro h <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_323202.main := by
  constructor
  · intro n A _
    constructor
    · rintro ⟨b, c, h⟩
      refine ⟨vecMulVec b c, ?_, (mo323202_equation A b c).mp h⟩
      intro i k j l
      simp only [Matrix.vecMulVec_apply]
      ring
    · rintro ⟨X, hX, heq⟩
      obtain ⟨b, c, rfl⟩ := mo323202_factor X hX
      exact ⟨b, c, (mo323202_equation A b c).mpr heq⟩
  · intro n O hO k r hr A
    have hD : diagonal (oneScale k r⁻¹) * diagonal (oneScale k r) = (1 : Mat n) := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      by_cases h : j = k <;> simp [oneScale, h, hr]
    have hI : A⁻¹ = diagonal (oneScale k r⁻¹) * Oᵀ := by
      apply Matrix.inv_eq_left_inv
      dsimp only [A]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, one_mul, hD]
    have hB : A - vecMulVec (fun i => (r - r⁻¹) * O i k)
        (fun j => if j = k then 1 else 0) = (A⁻¹)ᵀ := by
      rw [hI, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      ext i j
      by_cases h : j = k
      · subst j
        simp [A, Matrix.mul_diagonal, oneScale, Matrix.vecMulVec_apply]
        ring
      · simp [A, Matrix.mul_diagonal, oneScale, Matrix.vecMulVec_apply, h]
    rw [hB]
    intro s
    exact Matrix.det_transpose (principal A⁻¹ s)
