import OMAStatements.S_mo_139567
import Mathlib

open Matrix

private def L : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,2]
private def M : Matrix (Fin 2) (Fin 2) ℂ := !![2,1;1,-1]

private theorem detL : L.det ≠ 0 := by norm_num [L, Matrix.det_fin_two]
private theorem detM : M.det ≠ 0 := by norm_num [M, Matrix.det_fin_two]
private theorem orthogonal : (L.conjTranspose * M).trace = 0 := by
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, L, M, map_ofNat]

private theorem disjoint_gram_commute (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hp : P.det ≠ 0) (hq : Q.det ≠ 0)
    (h : ∀ i j, P i j = 0 ∨ Q i j = 0) :
    (P * P.conjTranspose) * (Q * Q.conjTranspose) =
      (Q * Q.conjTranspose) * (P * P.conjTranspose) := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [Matrix.det_fin_two] at hp hq
  rcases h00 with h00|h00 <;> rcases h01 with h01|h01 <;>
    rcases h10 with h10|h10 <;> rcases h11 with h11|h11 <;>
    simp_all [Matrix.det_fin_two]
  all_goals ext i j <;> fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem gram_noncommute :
    (L * L.conjTranspose) * (M * M.conjTranspose) ≠
      (M * M.conjTranspose) * (L * L.conjTranspose) := by
  intro h
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, L, M, map_ofNat] at hh

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139567.main) := by
  intro h
  obtain ⟨U,V,hUV⟩ := h 2 2 L M orthogonal
  have hU : U.val.conjTranspose * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  have hV : V.val * V.val.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp V.property)
  have hp : (U.val * L * V.val).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (Matrix.UnitaryGroup.det_isUnit U).ne_zero detL) (Matrix.UnitaryGroup.det_isUnit V).ne_zero
  have hq : (U.val * M * V.val).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (Matrix.UnitaryGroup.det_isUnit U).ne_zero detM) (Matrix.UnitaryGroup.det_isUnit V).ne_zero
  have hcomm := disjoint_gram_commute (U.val * L * V.val) (U.val * M * V.val) hp hq hUV
  have hP : (U.val * L * V.val) * (U.val * L * V.val).conjTranspose =
      U.val * (L * L.conjTranspose) * U.val.conjTranspose := by
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = U.val * L * (V.val * V.val.conjTranspose) * L.conjTranspose * U.val.conjTranspose := by noncomm_ring
      _ = _ := by rw [hV]; simp [Matrix.mul_assoc]
  have hQ : (U.val * M * V.val) * (U.val * M * V.val).conjTranspose =
      U.val * (M * M.conjTranspose) * U.val.conjTranspose := by
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = U.val * M * (V.val * V.val.conjTranspose) * M.conjTranspose * U.val.conjTranspose := by noncomm_ring
      _ = _ := by rw [hV]; simp [Matrix.mul_assoc]
  rw [hP,hQ] at hcomm
  have hconj : U.val * ((L * L.conjTranspose) * (M * M.conjTranspose)) * U.val.conjTranspose =
      U.val * ((M * M.conjTranspose) * (L * L.conjTranspose)) * U.val.conjTranspose := by
    calc
      _ = (U.val * (L * L.conjTranspose) * U.val.conjTranspose) *
          (U.val * (M * M.conjTranspose) * U.val.conjTranspose) := by
        calc
          _ = U.val * (L * L.conjTranspose) * 1 * (M * M.conjTranspose) * U.val.conjTranspose := by noncomm_ring
          _ = U.val * (L * L.conjTranspose) * (U.val.conjTranspose * U.val) * (M * M.conjTranspose) * U.val.conjTranspose := by rw [hU]
          _ = _ := by noncomm_ring
      _ = (U.val * (M * M.conjTranspose) * U.val.conjTranspose) *
          (U.val * (L * L.conjTranspose) * U.val.conjTranspose) := hcomm
      _ = U.val * (M * M.conjTranspose) * (U.val.conjTranspose * U.val) * (L * L.conjTranspose) * U.val.conjTranspose := by noncomm_ring
      _ = _ := by rw [hU]; noncomm_ring
  have hback := congrArg (fun A => U.val.conjTranspose * A * U.val) hconj
  apply gram_noncommute
  have hh : (U.val.conjTranspose * U.val) * ((L * L.conjTranspose) * (M * M.conjTranspose)) * (U.val.conjTranspose * U.val) =
      (U.val.conjTranspose * U.val) * ((M * M.conjTranspose) * (L * L.conjTranspose)) * (U.val.conjTranspose * U.val) := by
    convert hback using 1 <;> noncomm_ring
  simpa [hU] using hh