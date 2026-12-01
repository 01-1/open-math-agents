import OMAStatements.S_mo_262524

/-!
# Proof for mo-262524

Uses `ContinuousLinearMap.isUnit_iff_bijective` on the Banach spaces `ℓ¹` and
`ℓ²` to reduce equality of nonzero spectra to bijectivity of `z • I - T`, which
follows directly by pulling back elements along `inclusion` when `z ≠ 0`.
-/

private lemma incl_inj : Function.Injective OMA.S_mo_262524.inclusion := by
  intro x₁ x₂ h
  ext i
  exact congrArg (fun u : OMA.S_mo_262524.Seq 2 => u i) h

private lemma res_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (z : ℂ) (x : E) :
    (algebraMap ℂ (E →L[ℂ] E) z - T) x = z • x - T x := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

private lemma res_comm (T₁ : OMA.S_mo_262524.Seq 1 →L[ℂ] OMA.S_mo_262524.Seq 1)
    (T₂ : OMA.S_mo_262524.Seq 2 →L[ℂ] OMA.S_mo_262524.Seq 2)
    (h_ext : ∀ x, T₂ (OMA.S_mo_262524.inclusion x) = OMA.S_mo_262524.inclusion (T₁ x))
    (z : ℂ) (x : OMA.S_mo_262524.Seq 1) :
    (algebraMap ℂ (OMA.S_mo_262524.Seq 2 →L[ℂ] OMA.S_mo_262524.Seq 2) z - T₂)
        (OMA.S_mo_262524.inclusion x) =
      OMA.S_mo_262524.inclusion
        ((algebraMap ℂ (OMA.S_mo_262524.Seq 1 →L[ℂ] OMA.S_mo_262524.Seq 1) z - T₁) x) := by
  rw [res_apply, res_apply, map_sub, map_smul, h_ext]

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ h_ext h_range z hz
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  refine not_congr ⟨fun ⟨hinj₂, hsurj₂⟩ => ⟨?_, ?_⟩, fun ⟨hinj₁, hsurj₁⟩ => ⟨?_, ?_⟩⟩
  · intro x₁ x₂ hx
    apply incl_inj
    apply hinj₂
    rw [res_comm T₁ T₂ h_ext, res_comm T₁ T₂ h_ext, hx]
  · intro x'
    obtain ⟨y, hy⟩ := hsurj₂ (OMA.S_mo_262524.inclusion x')
    obtain ⟨u, hu⟩ := h_range y
    refine ⟨z⁻¹ • (x' + u), ?_⟩
    have hy_eq : OMA.S_mo_262524.inclusion (z⁻¹ • (x' + u)) = y := by
      rw [map_smul, map_add, hu]
      rw [res_apply] at hy
      have hzy : OMA.S_mo_262524.inclusion x' + T₂ y = z • y := by
        rw [← hy]
        abel
      rw [hzy, smul_smul, inv_mul_cancel₀ hz, one_smul]
    apply incl_inj
    rw [← res_comm T₁ T₂ h_ext, hy_eq, hy]
  · intro y₁ y₂ hy
    have hy_diff : (algebraMap ℂ (OMA.S_mo_262524.Seq 2 →L[ℂ] OMA.S_mo_262524.Seq 2) z - T₂)
        (y₁ - y₂) = 0 := by
      rw [map_sub, hy, sub_self]
    obtain ⟨u, hu⟩ := h_range (y₁ - y₂)
    have hyu : OMA.S_mo_262524.inclusion (z⁻¹ • u) = y₁ - y₂ := by
      rw [res_apply] at hy_diff
      have hzy : z • (y₁ - y₂) = T₂ (y₁ - y₂) := sub_eq_zero.mp hy_diff
      rw [map_smul, hu, ← hzy, smul_smul, inv_mul_cancel₀ hz, one_smul]
    have hx_zero : (algebraMap ℂ (OMA.S_mo_262524.Seq 1 →L[ℂ] OMA.S_mo_262524.Seq 1) z - T₁)
        (z⁻¹ • u) = 0 := by
      apply incl_inj
      rw [← res_comm T₁ T₂ h_ext, hyu, hy_diff, map_zero]
    have hzu : z⁻¹ • u = 0 := hinj₁ (by rw [hx_zero, map_zero])
    rw [hzu, map_zero] at hyu
    exact sub_eq_zero.mp hyu.symm
  · intro y'
    obtain ⟨v, hv⟩ := h_range y'
    obtain ⟨w, hw⟩ := hsurj₁ v
    refine ⟨z⁻¹ • (y' + OMA.S_mo_262524.inclusion w), ?_⟩
    rw [res_apply] at hw
    rw [res_apply, map_smul, map_add, h_ext w, smul_smul, mul_inv_cancel₀ hz, one_smul, ← hv]
    have h_diff_incl :
        OMA.S_mo_262524.inclusion w -
            z⁻¹ • (OMA.S_mo_262524.inclusion v + OMA.S_mo_262524.inclusion (T₁ w)) = 0 := by
      rw [← map_add, ← hw, ← map_smul, ← map_sub]
      have h_alg : w - z⁻¹ • (z • w - T₁ w + T₁ w) = 0 := by
        rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul, sub_self]
      rw [h_alg, map_zero]
    calc
      y' + OMA.S_mo_262524.inclusion w -
          z⁻¹ • (OMA.S_mo_262524.inclusion v + OMA.S_mo_262524.inclusion (T₁ w))
        = y' + (OMA.S_mo_262524.inclusion w -
            z⁻¹ • (OMA.S_mo_262524.inclusion v + OMA.S_mo_262524.inclusion (T₁ w))) := by abel
      _ = y' + 0 := by rw [h_diff_incl]
      _ = y' := add_zero y'
