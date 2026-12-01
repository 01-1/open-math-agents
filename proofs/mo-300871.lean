import OMAStatements.S_mo_300871

open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  intro n m hnm E hE
  obtain ⟨g, hg⟩ := (Matrix.toLin' E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hE)
  let F₀ : Matrix (Fin n) (Fin m) ℝ := Matrix.toLin'.symm g
  have hF₀ : F₀ * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    change (Matrix.toLin' (Matrix.toLin'.symm g)).comp (Matrix.toLin' E) = LinearMap.id
    rw [LinearEquiv.apply_symm_apply, hg]
  let A := mulRightLinearMap (Fin n) ℝ E
  have hsurj : Function.Surjective A := by
    intro P
    refine ⟨P * F₀, ?_⟩
    change (P * F₀) * E = P
    rw [Matrix.mul_assoc, hF₀, Matrix.mul_one]
  let K := LinearMap.ker A
  have hdim : Module.finrank ℝ K = n * (m - n) := by
    have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_matrix,
      Module.finrank_matrix] at h
    simp only [Fintype.card_fin, Module.finrank_self, Nat.mul_one] at h
    change n * n + Module.finrank ℝ K = n * m at h
    have hh : n * n + n * (m - n) = n * m := by rw [← Nat.mul_add, Nat.add_sub_of_le hnm]
    omega
  let e := (Module.finBasisOfFinrankEq ℝ K hdim).equivFun
  let embed := K.subtype.comp e.symm.toLinearMap
  let project := e.toLinearMap.comp K.subtype.leftInverse
  have hproject (x : K) : project x = e x := by
    change e (K.subtype.leftInverse (K.subtype x)) = e x
    rw [LinearMap.leftInverse_apply_of_inj K.ker_subtype]
  refine ⟨fun x => embed x + F₀, fun F => project (F - F₀), ?_, ?_, ?_, ?_⟩
  · ext F
    have htrans (hF : F * E = 1) : Function.Injective (Matrix.toLin' F.transpose) := by
      have ht := congrArg Matrix.transpose hF
      rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
      intro x y hxy
      have hh := congrArg (Matrix.toLin' E.transpose) hxy
      simpa only [← Matrix.toLin'_mul_apply, ht, Matrix.toLin'_one, LinearMap.id_apply] using hh
    constructor
    · rintro ⟨x, rfl⟩
      have hK : A (embed x) = 0 := (e.symm x).2
      have hprod : (embed x + F₀) * E = 1 := by
        change A (embed x + F₀) = 1
        rw [map_add, hK, zero_add]
        exact hF₀
      exact ⟨hprod, htrans hprod⟩
    · rintro ⟨hprod, _⟩
      let v : K := ⟨F - F₀, by
        change A (F - F₀) = 0
        rw [map_sub]
        change F * E - F₀ * E = 0
        rw [hprod, hF₀, sub_self]⟩
      refine ⟨e v, ?_⟩
      change (e.symm (e v) : K) + F₀ = F
      rw [LinearEquiv.symm_apply_apply]
      exact sub_add_cancel _ _
  · intro x
    change project ((embed x + F₀) - F₀) = x
    rw [add_sub_cancel_right]
    exact (hproject (e.symm x)).trans (e.apply_symm_apply x)
  · exact embed.toContinuousLinearMap.contDiff.add contDiff_const
  · exact project.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
