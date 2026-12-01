import OMAStatements.S_mo_379949

/-!
# Proof of mo-379949: Moore-Penrose inverse of a full-rank factorization

If `B` has full column rank (`det (Bᴴ * B)` is a unit) and `C` has full row rank
(`det (C * Cᴴ)` is a unit), then `X = Cᴴ * (C * Cᴴ)⁻¹ * (Bᴴ * B)⁻¹ * Bᴴ` satisfies all
four Moore-Penrose equations for `A = B * C`:
1. `(B * C) * X * (B * C) = B * C`,
2. `X * (B * C) * X = X`,
3. `((B * C) * X)ᴴ = (B * C) * X`,
4. `(X * (B * C))ᴴ = X * (B * C)`.
-/

namespace OMA.P_mo_379949

open Matrix

private lemma conjTranspose_inv_of_hermitian {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℂ) (hM : M.conjTranspose = M) (hdet : IsUnit M.det) :
    (M⁻¹).conjTranspose = M⁻¹ := by
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h2 : M⁻¹.conjTranspose * M = 1 := by
    calc
      M⁻¹.conjTranspose * M = M⁻¹.conjTranspose * M.conjTranspose := by rw [hM]
      _ = (M * M⁻¹).conjTranspose := by rw [← Matrix.conjTranspose_mul]
      _ = (1 : Matrix r r ℂ).conjTranspose := by rw [h1]
      _ = 1 := Matrix.conjTranspose_one
  calc
    M⁻¹.conjTranspose = M⁻¹.conjTranspose * 1 := by rw [Matrix.mul_one]
    _ = M⁻¹.conjTranspose * (M * M⁻¹) := by rw [h1]
    _ = (M⁻¹.conjTranspose * M) * M⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 * M⁻¹ := by rw [h2]
    _ = M⁻¹ := Matrix.one_mul _

end OMA.P_mo_379949

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  let P : Matrix r r ℂ := B.conjTranspose * B
  let Q : Matrix r r ℂ := C * C.conjTranspose
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hB
  have hPP' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hB
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hC
  have hQQ' : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hC
  have hP_herm : P.conjTranspose = P := by
    simp [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ_herm : Q.conjTranspose = Q := by
    simp [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPinv_herm : (P⁻¹).conjTranspose = P⁻¹ :=
    OMA.P_mo_379949.conjTranspose_inv_of_hermitian P hP_herm hB
  have hQinv_herm : (Q⁻¹).conjTranspose = Q⁻¹ :=
    OMA.P_mo_379949.conjTranspose_inv_of_hermitian Q hQ_herm hC
  have hAX : (B * C) * (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) = B * P⁻¹ * B.conjTranspose := by
    calc
      (B * C) * (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose)
          = B * (Q * Q⁻¹) * P⁻¹ * B.conjTranspose := by
              simp only [Q, Matrix.mul_assoc]
      _ = B * P⁻¹ * B.conjTranspose := by rw [hQQ, Matrix.mul_one]
  have hXA : (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) * (B * C) = C.conjTranspose * Q⁻¹ * C := by
    calc
      (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) * (B * C)
          = C.conjTranspose * Q⁻¹ * (P⁻¹ * P) * C := by
              simp only [P, Matrix.mul_assoc]
      _ = C.conjTranspose * Q⁻¹ * C := by rw [hPP', Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (B * C) * (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) * (B * C) = B * C
    rw [hAX]
    calc
      B * P⁻¹ * B.conjTranspose * (B * C)
          = B * (P⁻¹ * P) * C := by simp only [P, Matrix.mul_assoc]
      _ = B * C := by rw [hPP', Matrix.mul_one]
  · change (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) * (B * C) *
        (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) =
        C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose
    rw [hXA]
    calc
      C.conjTranspose * Q⁻¹ * C * (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose)
          = C.conjTranspose * (Q⁻¹ * Q) * Q⁻¹ * P⁻¹ * B.conjTranspose := by
              simp only [Q, Matrix.mul_assoc]
      _ = C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose := by
              rw [hQQ', Matrix.mul_one]
  · change ((B * C) * (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose)).conjTranspose =
        (B * C) * (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose)
    rw [hAX]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPinv_herm,
      Matrix.mul_assoc]
  · change ((C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) * (B * C)).conjTranspose =
        (C.conjTranspose * Q⁻¹ * P⁻¹ * B.conjTranspose) * (B * C)
    rw [hXA]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQinv_herm,
      Matrix.mul_assoc]
