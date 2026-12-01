import OMAStatements.S_mo_322204

namespace OMA.S_mo_322204_Proof

open OMA.S_mo_322204 Matrix

section DisproofHelpers

lemma mem_spectrum_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (μ : ℂ) (w : ι → ℂ) (hw : w ≠ 0) (hAw : A *ᵥ w = μ • w) :
    μ ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff]
  intro h_unit
  obtain ⟨u, hu⟩ := h_unit
  have hsub : (algebraMap ℂ (Matrix ι ι ℂ) μ - A) *ᵥ w = 0 := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hAw, sub_self]
  have h_inv : (↑(u⁻¹) : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ) = 1 := u.inv_mul
  have hw0 : w = 0 := by
    calc w = (1 : Matrix ι ι ℂ) *ᵥ w := (one_mulVec w).symm
      _ = ((↑(u⁻¹) : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ)) *ᵥ w := by rw [h_inv]
      _ = (↑(u⁻¹) : Matrix ι ι ℂ) *ᵥ ((u : Matrix ι ι ℂ) *ᵥ w) := by rw [← mulVec_mulVec]
      _ = (↑(u⁻¹) : Matrix ι ι ℂ) *ᵥ ((algebraMap ℂ (Matrix ι ι ℂ) μ - A) *ᵥ w) := by rw [hu]
      _ = (↑(u⁻¹) : Matrix ι ι ℂ) *ᵥ 0 := by rw [hsub]
      _ = 0 := mulVec_zero _
  exact hw hw0

lemma mulVec_dotProduct {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end DisproofHelpers

theorem disproof :
    ¬ (∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∃ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
        (Matrix.fromBlocks A B B.transpose D).PosDef ∧
        ∀ μ ∈ spectrum ℂ ((Matrix.fromBlocks (-A) (-B) B.transpose D).map (algebraMap ℝ ℂ)),
          μ.re < 0) := by
  rintro ⟨m, n, hm, hn, A, B, D, hH, hJ⟩
  let H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks A B B.transpose D
  let J : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks (-A) (-B) B.transpose D
  let S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks (-1) 0 0 1
  have hJ_eq : J = S * H := by
    dsimp [J, S, H]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hS_symm : S.IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [S, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  have hH_herm : H.IsHermitian := hH.isHermitian
  let U : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := hH_herm.eigenvectorUnitary
  let lam : (Fin m ⊕ Fin n) → ℝ := hH_herm.eigenvalues
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  have hH_spec : H = U * diagonal lam * star U := by
    have hs := hH_herm.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hs
  have hlam_pos : ∀ i, 0 < lam i := by
    intro i
    let v : (Fin m ⊕ Fin n) → ℝ := U *ᵥ Pi.single i 1
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : star U *ᵥ v = Pi.single i 1 := by
        dsimp [v]
        rw [mulVec_mulVec, hU_star_mul, one_mulVec]
      rw [hv0, mulVec_zero] at h1
      have := congr_fun h1 i
      simp at this
    have hv_supp_ne : Finsupp.equivFunOnFinite.symm v ≠ 0 := by
      intro h0
      apply hv_ne
      ext j
      have := congr_fun (congrArg (⇑Finsupp.equivFunOnFinite) h0) j
      simpa using this
    have h_qf_raw := hH.2 hv_supp_ne
    have h_qf : 0 < dotProduct v (H *ᵥ v) := by
      have h_eq : (Finsupp.equivFunOnFinite.symm v).sum (fun i xi =>
          (Finsupp.equivFunOnFinite.symm v).sum (fun j xj => star xi * H i j * xj)) =
          dotProduct v (H *ᵥ v) := by
        rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
        simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
      linarith
    have h_eval : dotProduct v (H *ᵥ v) = lam i := by
      rw [hH_spec]
      dsimp [v]
      have hstar : star U *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
        rw [mulVec_mulVec, hU_star_mul, one_mulVec]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hstar]
      have hdiag : diagonal lam *ᵥ Pi.single i (1 : ℝ) = lam i • Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hdiag, mulVec_smul, dotProduct_smul]
      have h_dot : dotProduct (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single i 1) = 1 := by
        calc dotProduct (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single i 1)
            = dotProduct (Pi.single i 1) (Uᵀ *ᵥ (U *ᵥ Pi.single i 1)) :=
                mulVec_dotProduct U (Pi.single i 1) (U *ᵥ Pi.single i 1)
          _ = dotProduct (Pi.single i 1) ((star U * U) *ᵥ Pi.single i 1) := by
                rw [mulVec_mulVec]; rfl
          _ = dotProduct (Pi.single i 1) (Pi.single i 1) := by rw [hU_star_mul, one_mulVec]
          _ = 1 := by simp
      rw [h_dot, smul_eq_mul, mul_one]
    linarith
  let R : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    U * diagonal (fun i => Real.sqrt (lam i)) * star U
  let R_inv : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * star U
  have hR_symm : Rᵀ = R := by
    dsimp [R]
    have hst : star U = Uᵀ := rfl
    rw [Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose,
      hst, Matrix.transpose_transpose, ← hst, Matrix.mul_assoc]
  have hR_sq : R * R = H := by
    dsimp [R]
    calc (U * diagonal (fun i => Real.sqrt (lam i)) * star U) *
          (U * diagonal (fun i => Real.sqrt (lam i)) * star U)
        = U * (diagonal (fun i => Real.sqrt (lam i)) * (star U * U) *
            diagonal (fun i => Real.sqrt (lam i))) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (lam i)) *
            diagonal (fun i => Real.sqrt (lam i))) * star U := by
            rw [hU_star_mul, Matrix.mul_one]
      _ = U * diagonal lam * star U := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; simp [Real.mul_self_sqrt (hlam_pos i).le]
            · simp [hij]
      _ = H := hH_spec.symm
  have hR_mul_inv : R * R_inv = 1 := by
    dsimp [R, R_inv]
    calc (U * diagonal (fun i => Real.sqrt (lam i)) * star U) *
          (U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * star U)
        = U * (diagonal (fun i => Real.sqrt (lam i)) * (star U * U) *
            diagonal (fun i => (Real.sqrt (lam i))⁻¹)) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => Real.sqrt (lam i)) *
            diagonal (fun i => (Real.sqrt (lam i))⁻¹)) * star U := by
            rw [hU_star_mul, Matrix.mul_one]
      _ = U * 1 * star U := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              have hs : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
              simp [mul_inv_cancel₀ hs]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  have hR_inv_mul : R_inv * R = 1 := by
    dsimp [R, R_inv]
    calc (U * diagonal (fun i => (Real.sqrt (lam i))⁻¹) * star U) *
          (U * diagonal (fun i => Real.sqrt (lam i)) * star U)
        = U * (diagonal (fun i => (Real.sqrt (lam i))⁻¹) * (star U * U) *
            diagonal (fun i => Real.sqrt (lam i))) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => (Real.sqrt (lam i))⁻¹) *
            diagonal (fun i => Real.sqrt (lam i))) * star U := by
            rw [hU_star_mul, Matrix.mul_one]
      _ = U * 1 * star U := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              have hs : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
              simp [inv_mul_cancel₀ hs]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := R * S * R
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hST : Sᵀ = S := by simpa [Matrix.IsHermitian] using hS_symm
    change (R * S * R)ᵀ = R * S * R
    calc (R * S * R)ᵀ = Rᵀ * (R * S)ᵀ := Matrix.transpose_mul (R * S) R
      _ = Rᵀ * (Sᵀ * Rᵀ) := by rw [Matrix.transpose_mul R S]
      _ = R * (S * R) := by rw [hST, hR_symm]
      _ = R * S * R := (Matrix.mul_assoc R S R).symm
  have hM_sim : M * R = R * J := by
    dsimp [M]
    rw [hJ_eq, Matrix.mul_assoc, Matrix.mul_assoc, hR_sq]
  let U_M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := hM_herm.eigenvectorUnitary
  let lam_M : (Fin m ⊕ Fin n) → ℝ := hM_herm.eigenvalues
  have hU_M_star_mul : star U_M * U_M = 1 := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hM_spec : M = U_M * diagonal lam_M * star U_M := by
    have hs := hM_herm.spectral_theorem
    simpa [U_M, lam_M, Unitary.conjStarAlgAut_apply] using hs
  let i_pos : Fin m ⊕ Fin n := Sum.inr ⟨0, hn⟩
  let e_pos : (Fin m ⊕ Fin n) → ℝ := Pi.single i_pos 1
  let z : (Fin m ⊕ Fin n) → ℝ := R_inv *ᵥ e_pos
  have hRz : R *ᵥ z = e_pos := by
    dsimp [z]
    rw [mulVec_mulVec, hR_mul_inv, one_mulVec]
  have hzMz_pos : dotProduct z (M *ᵥ z) = 1 := by
    calc dotProduct z (M *ᵥ z)
        = dotProduct z ((R * S * R) *ᵥ z) := rfl
      _ = dotProduct z (R *ᵥ (S *ᵥ (R *ᵥ z))) := by
            simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      _ = dotProduct (Rᵀ *ᵥ z) (S *ᵥ e_pos) := by
            rw [hRz]
            have hmd := (mulVec_dotProduct Rᵀ z (S *ᵥ e_pos)).symm
            simpa [Matrix.transpose_transpose] using hmd
      _ = dotProduct e_pos (S *ᵥ e_pos) := by
            rw [hR_symm, hRz]
      _ = 1 := by
            dsimp [e_pos, i_pos, S]
            simp [Matrix.fromBlocks, dotProduct, Matrix.one_apply]
  have hzMz_sum : dotProduct z (M *ᵥ z) = ∑ i, lam_M i * (star U_M *ᵥ z) i ^ 2 := by
    rw [hM_spec]
    have h1 : dotProduct z ((U_M * diagonal lam_M * star U_M) *ᵥ z) =
        dotProduct (star U_M *ᵥ z) (diagonal lam_M *ᵥ (star U_M *ᵥ z)) := by
      have hUT : U_Mᵀ = star U_M := rfl
      calc dotProduct z ((U_M * diagonal lam_M * star U_M) *ᵥ z)
          = dotProduct z (U_M *ᵥ (diagonal lam_M *ᵥ (star U_M *ᵥ z))) := by
              simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        _ = dotProduct (U_Mᵀ *ᵥ z) (diagonal lam_M *ᵥ (star U_M *ᵥ z)) := by
              have hmd := (mulVec_dotProduct U_Mᵀ z (diagonal lam_M *ᵥ (star U_M *ᵥ z))).symm
              simpa [Matrix.transpose_transpose] using hmd
        _ = dotProduct (star U_M *ᵥ z) (diagonal lam_M *ᵥ (star U_M *ᵥ z)) := by
              rw [hUT]
    rw [h1]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h_exists_pos : ∃ i₀, 0 < lam_M i₀ := by
    by_contra h_all
    push Not at h_all
    have h_le : ∑ i, lam_M i * (star U_M *ᵥ z) i ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h_all i) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := h_exists_pos
  let v₀ : (Fin m ⊕ Fin n) → ℝ := U_M *ᵥ Pi.single i₀ 1
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have h1 : star U_M *ᵥ v₀ = Pi.single i₀ 1 := by
      dsimp [v₀]
      rw [mulVec_mulVec, hU_M_star_mul, one_mulVec]
    rw [hv0, mulVec_zero] at h1
    have := congr_fun h1 i₀
    simp at this
  have hMv₀ : M *ᵥ v₀ = lam_M i₀ • v₀ := by
    rw [hM_spec]
    dsimp [v₀]
    have hstar : star U_M *ᵥ (U_M *ᵥ Pi.single i₀ 1) = Pi.single i₀ 1 := by
      rw [mulVec_mulVec, hU_M_star_mul, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hstar]
    have hdiag : diagonal lam_M *ᵥ Pi.single i₀ (1 : ℝ) = lam_M i₀ • Pi.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
    rw [hdiag, mulVec_smul]
  let w : (Fin m ⊕ Fin n) → ℝ := R_inv *ᵥ v₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hRw : R *ᵥ w = v₀ := by
      dsimp [w]
      rw [mulVec_mulVec, hR_mul_inv, one_mulVec]
    rw [hw0, mulVec_zero] at hRw
    exact hv₀_ne hRw.symm
  have hJw : J *ᵥ w = lam_M i₀ • w := by
    have h1 : R *ᵥ (J *ᵥ w) = R *ᵥ (lam_M i₀ • w) := by
      calc R *ᵥ (J *ᵥ w)
          = (R * J) *ᵥ w := by rw [mulVec_mulVec]
        _ = (M * R) *ᵥ w := by rw [← hM_sim]
        _ = M *ᵥ (R *ᵥ w) := by rw [← mulVec_mulVec]
        _ = M *ᵥ v₀ := by
            congr 1
            dsimp [w]
            rw [mulVec_mulVec, hR_mul_inv, one_mulVec]
        _ = lam_M i₀ • v₀ := hMv₀
        _ = lam_M i₀ • (R *ᵥ w) := by
            congr 1
            dsimp [w]
            rw [mulVec_mulVec, hR_mul_inv, one_mulVec]
        _ = R *ᵥ (lam_M i₀ • w) := (mulVec_smul _ _ _).symm
    calc J *ᵥ w
        = (R_inv * R) *ᵥ (J *ᵥ w) := by rw [hR_inv_mul, one_mulVec]
      _ = R_inv *ᵥ (R *ᵥ (J *ᵥ w)) := by rw [← mulVec_mulVec]
      _ = R_inv *ᵥ (R *ᵥ (lam_M i₀ • w)) := by rw [h1]
      _ = (R_inv * R) *ᵥ (lam_M i₀ • w) := by rw [mulVec_mulVec]
      _ = lam_M i₀ • w := by rw [hR_inv_mul, one_mulVec]
  let wC : (Fin m ⊕ Fin n) → ℂ := fun i => (w i : ℂ)
  have hwC_ne : wC ≠ 0 := by
    intro hwC0
    apply hw_ne
    ext i
    have := congr_fun hwC0 i
    exact Complex.ofReal_eq_zero.mp this
  have hJCw : (J.map (algebraMap ℝ ℂ)) *ᵥ wC = ((lam_M i₀ : ℝ) : ℂ) • wC := by
    ext i
    have hi := congr_fun hJw i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, wC] at hi ⊢
    change ∑ j, (J i j : ℂ) * (w j : ℂ) = ((lam_M i₀ : ℝ) : ℂ) * (w i : ℂ)
    exact_mod_cast hi
  have h_mem_spec : ((lam_M i₀ : ℝ) : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) :=
    mem_spectrum_of_mulVec_eq (J.map (algebraMap ℝ ℂ)) ((lam_M i₀ : ℝ) : ℂ) wC hwC_ne hJCw
  have h_lt := hJ ((lam_M i₀ : ℝ) : ℂ) h_mem_spec
  simp only [Complex.ofReal_re] at h_lt
  linarith

end OMA.S_mo_322204_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) :=
  OMA.S_mo_322204_Proof.disproof
