import OMAStatements.S_mo_431581

open Matrix BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431581.main) := by
  intro h
  let v : Fin 3 → Fin 3 → ℝ := ![ ![4, 3, 0], ![3, 4, 0], ![0, 0, 1] ]
  let u : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
  have hu : ∀ k, dotProduct (u k) (u k) = 1 := by
    intro k
    fin_cases k <;> simp [u, dotProduct, Fin.sum_univ_three]
  obtain ⟨R, θ, hRT, hdet, hRne, -, hobj⟩ := h v u hu
  have hterm : ∀ k i, (v k i - R.mulVec (OMA.S_mo_431581.axisRotate (u k) (θ k) (v k)) i) ^ 2 = 0 := by
    have hsum : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        ∑ i, (v k i - R.mulVec (OMA.S_mo_431581.axisRotate (u k) (θ k) (v k)) i) ^ 2 = 0 := by
      rw [← Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      exact hobj
    intro k i
    have hk := hsum k (Finset.mem_univ k)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at hk
    exact hk i (Finset.mem_univ i)
  have hmul : ∀ k, R.mulVec (OMA.S_mo_431581.axisRotate (u k) (θ k) (v k)) = v k := by
    intro k
    ext i
    have hi := hterm k i
    rw [sq_eq_zero_iff] at hi
    linarith
  set w0 := OMA.S_mo_431581.axisRotate (u 0) (θ 0) (v 0)
  set w1 := OMA.S_mo_431581.axisRotate (u 1) (θ 1) (v 1)
  have hnorm : dotProduct (w0 - w1) (w0 - w1) = dotProduct (v 0 - v 1) (v 0 - v 1) := by
    have hsub : R.mulVec (w0 - w1) = v 0 - v 1 := by
      rw [Matrix.mulVec_sub, hmul 0, hmul 1]
    calc
      dotProduct (w0 - w1) (w0 - w1)
          = dotProduct (w0 - w1) ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (w0 - w1)) := by
            rw [Matrix.one_mulVec]
      _ = dotProduct (w0 - w1) ((Rᵀ * R).mulVec (w0 - w1)) := by rw [hRT]
      _ = dotProduct (w0 - w1) (Rᵀ.mulVec (R.mulVec (w0 - w1))) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (R.mulVec (w0 - w1)) (R.mulVec (w0 - w1)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct (v 0 - v 1) (v 0 - v 1) := by rw [hsub]
  have hw0 : w0 = ![4, 3 * Real.cos (θ 0), 3 * Real.sin (θ 0)] := by
    ext i
    fin_cases i <;>
      simp [w0, OMA.S_mo_431581.axisRotate, u, v, dotProduct, crossProduct, Fin.sum_univ_three] <;>
      ring
  have hw1 : w1 = ![3 * Real.cos (θ 1), 4, -3 * Real.sin (θ 1)] := by
    ext i
    fin_cases i <;>
      simp [w1, OMA.S_mo_431581.axisRotate, u, v, dotProduct, crossProduct, Fin.sum_univ_three] <;>
      ring
  have hnorm_eq : (4 - 3 * Real.cos (θ 1)) ^ 2 + (3 * Real.cos (θ 0) - 4) ^ 2 +
      (3 * Real.sin (θ 0) + 3 * Real.sin (θ 1)) ^ 2 = 2 := by
    have h' := hnorm
    rw [hw0, hw1] at h'
    simp [v, dotProduct, Fin.sum_univ_three] at h'
    linarith
  have hc0 : Real.cos (θ 0) ≤ 1 := Real.cos_le_one (θ 0)
  have hc1 : Real.cos (θ 1) ≤ 1 := Real.cos_le_one (θ 1)
  have hcos0 : Real.cos (θ 0) = 1 := by nlinarith [sq_nonneg (3 * Real.sin (θ 0) + 3 * Real.sin (θ 1))]
  have hcos1 : Real.cos (θ 1) = 1 := by nlinarith [sq_nonneg (3 * Real.sin (θ 0) + 3 * Real.sin (θ 1))]
  have hsin0 : Real.sin (θ 0) = 0 := by nlinarith [Real.cos_sq_add_sin_sq (θ 0)]
  have hsin1 : Real.sin (θ 1) = 0 := by nlinarith [Real.cos_sq_add_sin_sq (θ 1)]
  have hv0 : R.mulVec (v 0) = v 0 := by
    have := hmul 0
    change R.mulVec w0 = v 0 at this
    rw [hw0, hcos0, hsin0] at this
    convert this using 2
    ext i
    fin_cases i <;> simp [v]
  have hv1 : R.mulVec (v 1) = v 1 := by
    have := hmul 1
    change R.mulVec w1 = v 1 at this
    rw [hw1, hcos1, hsin1] at this
    convert this using 2
    ext i
    fin_cases i <;> simp [v]
  have hR00 : R 0 0 = 1 := by
    have a0 := congr_fun hv0 0
    have b0 := congr_fun hv1 0
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a0 b0
    linarith
  have hR01 : R 0 1 = 0 := by
    have a0 := congr_fun hv0 0
    have b0 := congr_fun hv1 0
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a0 b0
    linarith
  have hR10 : R 1 0 = 0 := by
    have a1 := congr_fun hv0 1
    have b1 := congr_fun hv1 1
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a1 b1
    linarith
  have hR11 : R 1 1 = 1 := by
    have a1 := congr_fun hv0 1
    have b1 := congr_fun hv1 1
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a1 b1
    linarith
  have hR20 : R 2 0 = 0 := by
    have a2 := congr_fun hv0 2
    have b2 := congr_fun hv1 2
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a2 b2
    linarith
  have hR21 : R 2 1 = 0 := by
    have a2 := congr_fun hv0 2
    have b2 := congr_fun hv1 2
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a2 b2
    linarith
  have hR02 : R 0 2 = 0 := by
    have e02 := congr_fun (congr_fun hRT 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hR00, hR10, hR20] at e02
    exact e02
  have hR12 : R 1 2 = 0 := by
    have e12 := congr_fun (congr_fun hRT 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hR01, hR11, hR21] at e12
    exact e12
  have hR22 : R 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    simp [hR00, hR01, hR02, hR10, hR11, hR12, hR20, hR21] at hdet
    exact hdet
  apply hRne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hR00, hR01, hR02, hR10, hR11, hR12, hR20, hR21, hR22]
