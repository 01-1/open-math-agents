import OMAStatements.S_mo_476743

open OMA.S_mo_476743

namespace OMA.X_mo_476743

theorem slice_apply (e o : Entries 4) :
    sliceMap e o = ![
      star (e 0) * o 0 + e 1 * star (o 1) + e 2 * star (o 2) + star (e 3) * o 3,
      star (e 0) * o 1 + e 1 * star (o 0) + e 3 * star (o 2) + star (e 2) * o 3,
      star (e 0) * o 2 + e 2 * star (o 0) + e 3 * star (o 1) + star (e 1) * o 3] := rfl

theorem orth_iff (e o : Entries 4) :
    AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  rw [LinearMap.mem_ker, slice_apply]
  simp only [AllOrthogonal, assemble, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have g1 := congrArg star h1
    have g2 := congrArg star h2
    have g3 := congrArg star h3
    simp only [star_add, star_mul, star_star, star_zero, Complex.star_def, Complex.conj_conj] at g1 g2 g3
    ext i; fin_cases i
    · simp [Complex.star_def]; linear_combination g1
    · simp [Complex.star_def]; linear_combination g2
    · simp [Complex.star_def]; linear_combination g3
  · intro h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    simp [Complex.star_def] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩ <;> rw [← star_eq_zero] <;>
      simp only [star_add, star_mul, star_star, Complex.star_def, Complex.conj_conj]
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3

theorem row_bound (a b c x y z : ℂ) (h : star a * x + b * star y + c * star z = 0) :
    ‖a‖ * ‖x‖ ≤ ‖b‖ * ‖y‖ + ‖c‖ * ‖z‖ := by
  have h' : star a * x = -(b * star y + c * star z) := by linear_combination h
  calc ‖a‖ * ‖x‖ = ‖star a * x‖ := by rw [norm_mul, norm_star]
    _ = ‖b * star y + c * star z‖ := by rw [h', norm_neg]
    _ ≤ ‖b * star y‖ + ‖c * star z‖ := norm_add_le _ _
    _ = ‖b‖ * ‖y‖ + ‖c‖ * ‖z‖ := by rw [norm_mul, norm_mul, norm_star, norm_star]

noncomputable def J : Entries 3 →ₗ[ℝ] Entries 4 where
  toFun u := completeOdd u 0
  map_add' u v := by ext i; fin_cases i <;> simp [completeOdd]
  map_smul' c u := by ext i; fin_cases i <;> simp [completeOdd]

theorem split (u : Entries 3) (w : ℂ) : completeOdd u w = J u + completeOdd 0 w := by
  ext i; fin_cases i <;> simp [J, completeOdd]

theorem inj (e : Entries 4) (hlt : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) :
    Function.Injective ((sliceMap e).comp J) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  have h2 := congrFun hu 2
  simp only [LinearMap.comp_apply, slice_apply, J, LinearMap.coe_mk, AddHom.coe_mk, completeOdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, Pi.zero_apply] at h0 h1 h2
  have i0 := row_bound _ _ _ _ _ _ h0
  have i1 := row_bound _ _ _ _ _ _ h1
  have i2 := row_bound _ _ _ _ _ _ h2
  have n0 := norm_nonneg (u 0)
  have n1 := norm_nonneg (u 1)
  have n2 := norm_nonneg (u 2)
  have m1 := norm_nonneg (e 1)
  have m2 := norm_nonneg (e 2)
  have m3 := norm_nonneg (e 3)
  have hs : ‖u 0‖ + ‖u 1‖ + ‖u 2‖ = 0 := by
    nlinarith [mul_nonneg m1 n0, mul_nonneg m1 n1, mul_nonneg m1 n2, mul_nonneg m2 n0,
      mul_nonneg m2 n1, mul_nonneg m2 n2, mul_nonneg m3 n0, mul_nonneg m3 n1, mul_nonneg m3 n2]
  have z0 : ‖u 0‖ = 0 := by linarith
  have z1 : ‖u 1‖ = 0 := by linarith
  have z2 : ‖u 2‖ = 0 := by linarith
  ext i; fin_cases i
  · exact norm_eq_zero.mp z0
  · exact norm_eq_zero.mp z1
  · exact norm_eq_zero.mp z2

end OMA.X_mo_476743

theorem OMA.solution : type_of% @OMA.S_mo_476743.main := by
  refine ⟨?_, OMA.X_mo_476743.orth_iff, ?_, ?_⟩
  · intro T
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro e
    have h := LinearMap.finrank_range_add_finrank_ker (sliceMap e)
    have h1 : Module.finrank ℝ (LinearMap.range (sliceMap e)) ≤ Module.finrank ℝ (Entries 3) :=
      Submodule.finrank_le _
    have h2 : Module.finrank ℝ (Entries 4) = 8 := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    have h3 : Module.finrank ℝ (Entries 3) = 6 := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega
  · intro e hlt w
    have hinj := OMA.X_mo_476743.inj e hlt
    have hsurj := (LinearMap.injective_iff_surjective.mp hinj)
    obtain ⟨u, hu⟩ := hsurj (-(sliceMap e (completeOdd 0 w)))
    have key : ∀ v : Entries 3, AllOrthogonal (assemble e (completeOdd v w)) ↔
        ((sliceMap e).comp OMA.X_mo_476743.J) v + sliceMap e (completeOdd 0 w) = 0 := by
      intro v
      rw [OMA.X_mo_476743.orth_iff, LinearMap.mem_ker, OMA.X_mo_476743.split, map_add,
        LinearMap.comp_apply]
    refine ⟨u, (key u).mpr (by rw [hu, neg_add_cancel]), fun v hv => ?_⟩
    have hv' := (key v).mp hv
    apply hinj
    rw [hu]
    linear_combination (exp := 1) hv'
