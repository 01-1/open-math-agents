import OMAStatements.S_mo_157508

/-!
# Proof for mo-157508

Derives the rescaled averaging derivative formula directly from the eigenvector
equation `A *ᵥ v = eig • v` and applies Metzler off-diagonal nonnegativity at
coordinate extrema.
-/

open scoped Matrix BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_157508.main := by
  intro n A eig v hA_off _ hv_pos hv_eig x t hx
  have hv_ne : ∀ i, v i ≠ 0 := fun i => ne_of_gt (hv_pos i)
  have hderiv : ∀ i, HasDerivAt (fun s => OMA.S_mo_157508.scaledProfile eig v x s i)
      (∑ j, OMA.S_mo_157508.mixingRate A v i j *
        (OMA.S_mo_157508.scaledProfile eig v x t j -
          OMA.S_mo_157508.scaledProfile eig v x t i)) t := by
    intro i
    have hexp : HasDerivAt (fun s => Real.exp (-eig * s)) (-eig * Real.exp (-eig * t)) t := by
      have hlin : HasDerivAt (fun s => -eig * s) (-eig) t := by
        simpa using (hasDerivAt_id t).const_mul (-eig)
      simpa [mul_comm] using hlin.exp
    have hmul : HasDerivAt (fun s => Real.exp (-eig * s) * x s i)
        (-eig * Real.exp (-eig * t) * x t i + Real.exp (-eig * t) * (A *ᵥ x t) i) t :=
      hexp.mul (hx i)
    have hdiv : HasDerivAt (fun s => Real.exp (-eig * s) * x s i / v i)
        ((-eig * Real.exp (-eig * t) * x t i + Real.exp (-eig * t) * (A *ᵥ x t) i) / v i) t :=
      hmul.div_const (v i)
    have hv_sum : ∑ j, A i j * v j = eig * v i := by
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig i
    have hval :
        (∑ j, OMA.S_mo_157508.mixingRate A v i j *
            (OMA.S_mo_157508.scaledProfile eig v x t j -
              OMA.S_mo_157508.scaledProfile eig v x t i)) =
          (-eig * Real.exp (-eig * t) * x t i + Real.exp (-eig * t) * (A *ᵥ x t) i) / v i := by
      have hsum_split :
          ∑ j, OMA.S_mo_157508.mixingRate A v i j *
              (OMA.S_mo_157508.scaledProfile eig v x t j -
                OMA.S_mo_157508.scaledProfile eig v x t i) =
            (∑ j, Real.exp (-eig * t) * (A i j * x t j) / v i) -
              (∑ j, A i j * v j) * (Real.exp (-eig * t) * x t i / (v i * v i)) := by
        simp only [OMA.S_mo_157508.mixingRate, OMA.S_mo_157508.scaledProfile, mul_sub,
          Finset.sum_sub_distrib, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hvj : v j ≠ 0 := hv_ne j
          field_simp [hvj, hv_ne i]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hvi : v i ≠ 0 := hv_ne i
          field_simp [hvi]
      rw [hsum_split, hv_sum]
      have hAx : (A *ᵥ x t) i = ∑ j, A i j * x t j := rfl
      rw [hAx, Finset.mul_sum, ← Finset.sum_div]
      have hvi : v i ≠ 0 := hv_ne i
      field_simp [hvi]
      ring
    rw [← hval] at hdiv
    exact hdiv
  refine ⟨hderiv, ?_, ?_⟩
  · intro i hi_max
    rw [(hderiv i).deriv]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · refine mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr (hi_max j))
      exact div_nonneg (mul_nonneg (hA_off i j (Ne.symm hji)) (hv_pos j).le) (hv_pos i).le
  · intro i hi_min
    rw [(hderiv i).deriv]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · refine mul_nonneg ?_ (sub_nonneg.mpr (hi_min j))
      exact div_nonneg (mul_nonneg (hA_off i j (Ne.symm hji)) (hv_pos j).le) (hv_pos i).le
