import OMAStatements.S_mo_411906

namespace OMA.X_mo_411906

open OMA.S_mo_411906

def A0 : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, Complex.I, 0]

def E0 : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, 0]

theorem A0_mem : A0 ∈ proposed := by
  show ((Complex.normSq (A0 0 0) + Complex.normSq (A0 0 1) +
          Complex.normSq (A0 0 2) + Complex.normSq (A0 1 0) : ℝ) : ℂ) +
        (A0 1 1) ^ 2 + (A0 1 2) ^ 2 = 0
  simp [A0]

theorem rank_A0 : 2 ≤ A0.rank := by
  have hM : A0 * E0 = !![1, 0; 0, Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A0, E0, Matrix.mul_apply, Fin.sum_univ_three]
  have hU : IsUnit (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp
  have h1 := Matrix.rank_mul_le_left A0 E0
  rw [hM, Matrix.rank_of_isUnit _ hU, Fintype.card_fin] at h1
  exact h1

end OMA.X_mo_411906

open OMA.X_mo_411906 in
theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  have hA := A0_mem
  rw [h] at hA
  obtain ⟨B, z, hB, hAz⟩ := hA
  have h2 := rank_A0
  rw [hAz, Matrix.smul_eq_diagonal_mul] at h2
  have h3 := Matrix.rank_mul_le_right (Matrix.diagonal fun _ : Fin 2 => z) B
  omega
