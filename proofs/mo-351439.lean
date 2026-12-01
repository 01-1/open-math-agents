import OMAStatements.S_mo_351439

open OMA.S_mo_351439

private lemma single_mul_single_one {K : Type*} [Ring K] (i j k l : Fin 6) :
    Matrix.single i j (1 : K) * Matrix.single k l 1 =
      if j = k then Matrix.single i l 1 else 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases hia : i = a <;> by_cases hlb : l = b <;> simp [hia, hlb]
  · simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hkx : k = x
    · subst hkx; simp [hjk]
    · simp [hkx]

private noncomputable def f1 (K : Type*) [Ring K] : Fin 4 → Matrix (Fin 6) (Fin 6) K
  | 0 => Matrix.single 0 1 1 + Matrix.single 1 2 1
  | 1 => Matrix.single 4 5 1
  | 2 => Matrix.single 3 4 1
  | 3 => Matrix.single 2 3 1

private noncomputable def f2 (K : Type*) [Ring K] : Fin 4 → Matrix (Fin 6) (Fin 6) K
  | 0 => Matrix.single 0 1 1 + Matrix.single 2 3 1
  | 1 => Matrix.single 3 4 1
  | 2 => Matrix.single 4 5 1
  | 3 => Matrix.single 1 2 1

theorem OMA.solution : type_of% @OMA.S_mo_351439.main := by
  intro K _ g
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  let _ : LieRing (Matrix (Fin 6) (Fin 6) K) := LieRing.ofAssociativeRing
  let L1 : FreeLieAlgebra K (Fin 4) →ₗ⁅K⁆ Matrix (Fin 6) (Fin 6) K :=
    FreeLieAlgebra.lift K (f1 K)
  let L2 : FreeLieAlgebra K (Fin 4) →ₗ⁅K⁆ Matrix (Fin 6) (Fin 6) K :=
    FreeLieAlgebra.lift K (f2 K)
  have hL1_u1 : L1 ⁅g 0, ⁅g 1, ⁅g 2, ⁅g 0, g 3⁆⁆⁆⁆ = Matrix.single 0 5 1 := by
    simp only [L1, LieHom.map_lie, g, FreeLieAlgebra.lift_of_apply, f1,
      LieRing.of_associative_ring_bracket, add_mul, mul_add, sub_mul, mul_sub,
      single_mul_single_one]
    simp
  have hL1_u2 : L1 ⁅g 0, ⁅g 3, ⁅g 0, ⁅g 1, g 2⁆⁆⁆⁆ = 0 := by
    simp only [L1, LieHom.map_lie, g, FreeLieAlgebra.lift_of_apply, f1,
      LieRing.of_associative_ring_bracket, add_mul, mul_add, sub_mul, mul_sub,
      single_mul_single_one]
    simp
  have hL2_u2 : L2 ⁅g 0, ⁅g 3, ⁅g 0, ⁅g 1, g 2⁆⁆⁆⁆ = Matrix.single 0 5 1 := by
    simp only [L2, LieHom.map_lie, g, FreeLieAlgebra.lift_of_apply, f2,
      LieRing.of_associative_ring_bracket, add_mul, mul_add, sub_mul, mul_sub,
      single_mul_single_one]
    simp
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun x => L1 x 0 5) hc
    simp only [map_add, map_smul, map_zero, hL1_u1, hL1_u2, smul_zero, add_zero,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Matrix.zero_apply] at h
    simpa using h
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hc
    have h := congrArg (fun x => L2 x 0 5) hc
    simp only [map_smul, map_zero, hL2_u2, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, Matrix.zero_apply] at h
    simpa using h
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
