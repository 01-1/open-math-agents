import OMAStatements.S_mo_433894

open CategoryTheory AlgebraicGeometry

/-- The conjugation quotient is an instance of Marc Hoyois's finite-group example
(https://mathoverflow.net/questions/433894). Flatness and surjectivity give epicity.
The real point has no Zariski-local lift. -/
theorem OMA.solution : type_of% @OMA.S_mo_433894.main := by
  let f := Spec.map (CommRingCat.ofHom Complex.ofRealHom)
  refine ⟨Spec (.of ℂ), Spec (.of ℝ), f, ?_, ?_⟩
  · have : Flat f := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField ℝ) _)
    have : Surjective f := ⟨fun y ↦ ⟨default, Subsingleton.elim _ y⟩⟩
    exact Flat.epi_of_flat_of_surjective f
  · intro lifts
    obtain ⟨U, j, u, s, _, hj, _, _⟩ :=
      lifts (Spec (.of ℝ)) inferInstance (𝟙 _) default
    have : IsOpenImmersion j := hj
    have : Epi j.base := ConcreteCategory.epi_of_surjective j.base
      (fun y ↦ ⟨u, Subsingleton.elim _ y⟩)
    have : IsIso j := IsOpenImmersion.isIso j
    let φ : ℂ →+* ℝ := (Spec.preimage (inv j ≫ s)).hom
    have h : φ Complex.I ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linarith [sq_nonneg (φ Complex.I)]
