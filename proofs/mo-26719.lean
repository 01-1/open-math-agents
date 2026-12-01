import OMAStatements.S_mo_26719

open Set Complex Metric

namespace OMA.X_mo_26719

private lemma norm_of_sq (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [pow_two] using h
  nlinarith [norm_nonneg z]

end OMA.X_mo_26719

open OMA.X_mo_26719

theorem OMA.solution : type_of% @OMA.S_mo_26719.main := by
  let ζ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn : ‖ζ‖ = 1 := by
    apply norm_of_sq
    dsimp [ζ]
    nlinarith
  have hh : ‖1 - ζ‖ = 1 := by
    apply norm_of_sq
    simp only [sub_re, sub_im, one_re, one_im]
    dsimp [ζ]
    nlinarith
  let z (t : ℝ) : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖z t‖ = 1 := by
    have hsq : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    exact norm_of_sq _ (by dsimp [z]; rw [Real.sq_sqrt hsq]; ring)
  refine ⟨![2, 0, 0], ![2, 1, 1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp
  · simp
  let tri (t : ℝ) : Fin 3 → ℂ := ![0, z t, ζ * z t]
  have hinj : Function.Injective tri := by
    intro a b h
    exact congrArg (fun f : Fin 3 → ℂ => (f 1).re) h
  apply ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hinj.injOn).mono
  rintro a ⟨t, ht, rfl⟩
  have ht' := hz t ht
  have hs' : ‖z t - ζ * z t‖ = 1 := by
    rw [← one_sub_mul, norm_mul, hh, ht', one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [tri, ht', hn, ← Complex.ofReal_ofNat]
  · simp [tri, dist_eq_norm, ht']
  · simpa [tri, dist_eq_norm] using hs'
  · simp [tri, dist_eq_norm, ht', hn]
