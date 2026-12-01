import OMAStatements.S_mo_466954

namespace OMA.X_mo_466954

open Polynomial

theorem no_sqrt_neg_one (w : ZMod 3) : w ^ 2 + 1 ≠ 0 := by
  revert w; decide

/-- In the splitting field of `X^4 - 9` over `ℚ_[3]` there is a square root of `-1`. -/
theorem exists_i (L : Type*) [Field L] [Algebra ℚ_[3] L]
    (hs : Splits ((X ^ (2 * 2) - C ((3 : ℚ_[3]) ^ (2 * (2 - 1)))).map (algebraMap ℚ_[3] L))) :
    ∃ i : L, i ^ 2 = -1 := by
  have hF : ((X ^ (2 * 2) - C ((3 : ℚ_[3]) ^ (2 * (2 - 1)))).map (algebraMap ℚ_[3] L)) =
      (X ^ 2 - C (3 : L)) * (X ^ 2 + C (3 : L)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_pow, map_ofNat]
    norm_num
    ring
  have hne : ((X ^ 2 - C (3 : L)) * (X ^ 2 + C (3 : L))) ≠ 0 := by
    apply mul_ne_zero
    · exact X_pow_sub_C_ne_zero (by norm_num) _
    · intro h
      have := congrArg (fun p => p.natDegree) h
      simp at this
  rw [hF] at hs
  have h1 : Splits (X ^ 2 - C (3 : L)) := hs.of_dvd hne (dvd_mul_right _ _)
  have h2 : Splits (X ^ 2 + C (3 : L)) := hs.of_dvd hne (dvd_mul_left _ _)
  obtain ⟨a, ha⟩ := h1.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨b, hb⟩ := h2.exists_eval_eq_zero (by
    rw [degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C] at ha hb
  have ha' : a ^ 2 = 3 := by linear_combination ha
  have hb' : b ^ 2 = -3 := by linear_combination hb
  refine ⟨b / a, ?_⟩
  have h3 : (3 : L) ≠ 0 := by
    have : (algebraMap ℚ_[3] L 3) ≠ 0 := (_root_.map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  rw [div_pow, ha', hb', neg_div, div_self h3]

theorem key (L : Type*) [Field L] [Algebra ℚ_[3] L] [Fact (Nat.Prime 3)]
    (hs : Splits ((X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1)))).map
      (algebraMap ℚ_[3] L))) :
    ¬ OMA.S_mo_466954.IsTotallyRamified 3 L := by
  intro H
  unfold OMA.S_mo_466954.IsTotallyRamified at H
  let _ : Algebra ℤ_[3] L := ((algebraMap ℚ_[3] L).comp (algebraMap ℤ_[3] ℚ_[3])).toAlgebra
  obtain ⟨P, hP, hsurj⟩ := H
  obtain ⟨i, hi⟩ := exists_i L hs
  have hint : IsIntegral ℤ_[3] i := by
    refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
    simp [hi]
  let ι : integralClosure ℤ_[3] L := ⟨i, hint⟩
  have hι : ι ^ 2 + 1 = 0 := by
    apply Subtype.ext
    simp [ι, hi]
  obtain ⟨z, hz⟩ := hsurj (Ideal.Quotient.mk P ι)
  have hz' : Ideal.Quotient.mk P (algebraMap ℤ_[3] (integralClosure ℤ_[3] L) z) =
      Ideal.Quotient.mk P ι := hz
  have hmem : algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (z ^ 2 + 1) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e : Ideal.Quotient.mk P (algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (z ^ 2 + 1)) =
        (Ideal.Quotient.mk P (algebraMap ℤ_[3] (integralClosure ℤ_[3] L) z)) ^ 2 + 1 := by
      simp only [map_add, map_pow, map_one]
    rw [e, hz', ← map_pow, ← map_one (Ideal.Quotient.mk P), ← map_add, hι, map_zero]
  have hnu : ¬ IsUnit (z ^ 2 + 1) := by
    intro hu
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hu.map _))
  have hker : z ^ 2 + 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) := by
    rw [PadicInt.ker_toZMod]
    exact hnu
  rw [RingHom.mem_ker, map_add, map_pow, map_one] at hker
  exact no_sqrt_neg_one _ hker

end OMA.X_mo_466954

open Polynomial OMA.X_mo_466954 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466954.main) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact key _ (SplittingField.splits _) (h 3 2 le_rfl)
