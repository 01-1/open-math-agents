import OMAReductions.R_opg_slice_ribbon_problem_0_R1

-- Credit: @Oceanswave

/-!
Proves `opg-slice-ribbon-problem-0.R1.H1`: constructs an explicit linear isometry equivalence
`U : Euclidean 4 ≃ₗᵢ[ℝ] Euclidean 4` (Householder reflection in `ℝ ∙ (v + e₄)`, or `-id` when
`v = -e₄`) mapping `f e₂` to `e₄`, shows linear isometries preserve `radialHeight`, `IsSliceDisk`,
and `IsRibbonPosition`, discharges disks already in ribbon position, and pulls back the normalized
ribbon disk via `U.symm`.
-/

open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff RealInnerProductSpace

private lemma radialHeight_comp_isometry (U : Euclidean 4 ≃ₗᵢ[ℝ] Euclidean 4)
    (f : Euclidean 2 → Euclidean 4) :
    radialHeight (U ∘ f) = radialHeight f := by
  funext x
  simp only [radialHeight, Function.comp_apply, U.norm_map]

private lemma isSliceDisk_comp_isometry (U : Euclidean 4 ≃ₗᵢ[ℝ] Euclidean 4)
    {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f) :
    IsSliceDisk (U ∘ f) := by
  rcases hf with ⟨hsmooth, hinj, hpts⟩
  have hdiff : Differentiable ℝ f := hsmooth.differentiable (by simp)
  refine ⟨U.toContinuousLinearMap.contDiff.comp hsmooth, ?_, fun x hx => ?_⟩
  · intro x hx y hy hxy
    exact hinj hx hy (U.injective hxy)
  · rcases hpts x hx with ⟨hfinj, hnorm, hsphere, hrad⟩
    have hfderiv : fderiv ℝ (U ∘ f) x = U.toContinuousLinearMap.comp (fderiv ℝ f x) :=
      (U.toContinuousLinearMap.hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfderiv]
      exact U.injective.comp hfinj
    · simpa [U.norm_map] using hnorm
    · simpa [U.norm_map] using hsphere
    · rw [radialHeight_comp_isometry U f]
      exact hrad

private lemma isRibbonPosition_comp_isometry (U : Euclidean 4 ≃ₗᵢ[ℝ] Euclidean 4)
    {f : Euclidean 2 → Euclidean 4} (hf : IsRibbonPosition f) :
    IsRibbonPosition (U ∘ f) := by
  simpa only [IsRibbonPosition, radialHeight_comp_isometry U f] using hf

private lemma exists_isometry_map_unit (v e : Euclidean 4) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) :
    ∃ U : Euclidean 4 ≃ₗᵢ[ℝ] Euclidean 4, U v = e := by
  by_cases hsum : v + e = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    exact (eq_neg_of_add_eq_zero_right hsum).symm
  · refine ⟨Submodule.reflection (Submodule.span ℝ {v + e}), ?_⟩
    rw [Submodule.reflection_singleton_apply]
    have hwnorm : ‖v + e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hsum)
    have hinner : 2 * ⟪v + e, v⟫ = ‖v + e‖ ^ 2 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm v e, norm_add_sq_real,
        hv, he]
      ring
    have hcoeff : (2 : ℕ) • ((⟪v + e, v⟫ / ‖v + e‖ ^ 2) • (v + e)) = v + e := by
      rw [two_smul ℕ, ← add_smul, ← two_mul, ← mul_div_assoc, hinner,
        div_self hwnorm, one_smul]
    change (2 : ℕ) • ((⟪v + e, v⟫ / ‖v + e‖ ^ 2) • (v + e)) - v = e
    rw [hcoeff, add_sub_cancel_left]

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R1.H1 := by
  intro h2 K ⟨f, hf, hK⟩
  by_cases hrib : IsRibbonPosition f
  · exact ⟨f, hf, hK, hrib⟩
  · let e₂ : Euclidean 2 := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
    let e₄ : Euclidean 4 := PiLp.single 2 (0 : Fin 4) (1 : ℝ)
    have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
    have he₄_norm : ‖e₄‖ = 1 := by simp [e₄, PiLp.norm_single]
    have he₂_bdry : e₂ ∈ BoundaryCircle := by
      simp [BoundaryCircle, he₂_norm]
    have he₂_disk : e₂ ∈ UnitDisk := by
      simp [UnitDisk, Metric.mem_closedBall, dist_zero_right, he₂_norm]
    have hfe₂_norm : ‖f e₂‖ = 1 := (hf.2.2 e₂ he₂_disk).2.2.1.mpr he₂_bdry
    obtain ⟨U, hU⟩ := exists_isometry_map_unit (f e₂) e₄ hfe₂_norm he₄_norm
    have hUf_slice : IsSliceDisk (U ∘ f) := isSliceDisk_comp_isometry U hf
    have hUf_not_rib : ¬ IsRibbonPosition (U ∘ f) := by
      intro h
      exact hrib (by simpa only [IsRibbonPosition, radialHeight_comp_isometry U f] using h)
    obtain ⟨g, hg_slice, hg_bdry, hg_rib⟩ := h2 (U ∘ f) hUf_slice hUf_not_rib hU
    refine ⟨U.symm ∘ g, isSliceDisk_comp_isometry U.symm hg_slice, ?_,
      isRibbonPosition_comp_isometry U.symm hg_rib⟩
    rw [Set.image_comp, hg_bdry, ← Set.image_comp, ← hK]
    have hid : (U.symm : Euclidean 4 → Euclidean 4) ∘ (U : Euclidean 4 → Euclidean 4) ∘ f = f := by
      funext x
      simp
    rw [hid]
