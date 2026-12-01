import OMAStatements.S_mo_286584

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  classical
  intro J _ _ D _ _ _
  refine ⟨?_, ?_⟩
  · have : EnoughInjectives D := IsGrothendieckAbelian.enoughInjectives (C := D)
    refine ⟨fun F => ?_⟩
    let I (j : J) := (evaluationRightAdjoint D j).obj (Injective.under (F.obj j))
    let f (j : J) : F ⟶ I j :=
      (evaluationAdjunctionLeft D j).homEquiv F _ (Injective.ι (F.obj j))
    have : ∀ j : J, Injective (I j) := fun j =>
      (evaluationAdjunctionLeft D j).map_injective _ inferInstance
    let m : F ⟶ ∏ᶜ I := Pi.lift f
    have : ∀ j : J, Mono (m.app j) := by
      intro j
      let a := evaluationAdjunctionLeft D j
      have h : m.app j ≫ ((Pi.π I j).app j ≫ a.counit.app _) = Injective.ι (F.obj j) := by
        rw [← Category.assoc]
        have hπ := congrArg (fun (t : F ⟶ I j) => t.app j) (Pi.lift_π f j)
        change m.app j ≫ (Pi.π I j).app j = (f j).app j at hπ
        rw [hπ]
        have ha := (a.homEquiv F (Injective.under (F.obj j))).symm_apply_apply
          (Injective.ι (F.obj j))
        rw [Adjunction.homEquiv_counit] at ha
        exact ha
      exact mono_of_mono_fac h
    exact ⟨{ J := ∏ᶜ I, f := m, mono := NatTrans.mono_of_mono_app m }⟩
  · constructor
    · intro h
      have : EnoughProjectives (J ⥤ D) := h
      refine ⟨fun X => ?_⟩
      let F := (Functor.const J).obj X
      let a : (colim : (J ⥤ D) ⥤ D) ⊣ Functor.const J := colimConstAdj
      have : Projective (colim.obj (Projective.over F)) :=
        a.map_projective _ inferInstance
      let j : J := Classical.choice inferInstance
      have : Epi (a.counit.app X) := by
        have hι : colimit.ι F j ≫ a.counit.app X = 𝟙 X := by
          change colimit.ι F j ≫ colimit.desc F ⟨X, 𝟙 F⟩ = 𝟙 X
          simp [F]
        exact epi_of_epi_fac (X := X) (h := 𝟙 X) hι
      exact ⟨{ p := colim.obj (Projective.over F)
               f := colim.map (Projective.π F) ≫ a.counit.app X }⟩
    · intro h
      have : EnoughProjectives D := h
      refine ⟨fun F => ?_⟩
      let P (j : J) := (evaluationLeftAdjoint D j).obj (Projective.over (F.obj j))
      let f (j : J) : P j ⟶ F :=
        ((evaluationAdjunctionRight D j).homEquiv _ F).symm (Projective.π (F.obj j))
      have : ∀ j : J, Projective (P j) := fun j =>
        (evaluationAdjunctionRight D j).map_projective _ inferInstance
      -- The library instance requires the index and hom universes to coincide.
      have : Projective (∐ P) := by
        constructor
        intro X Y g q _
        refine ⟨Sigma.desc (fun j => Projective.factorThru (Sigma.ι P j ≫ g) q), ?_⟩
        apply Sigma.hom_ext
        intro j
        simp
      let e : ∐ P ⟶ F := Sigma.desc f
      have : ∀ j : J, Epi (e.app j) := by
        intro j
        let a := evaluationAdjunctionRight D j
        have h : (a.unit.app _ ≫ (Sigma.ι P j).app j) ≫ e.app j = Projective.π (F.obj j) := by
          rw [Category.assoc]
          have hι := congrArg (fun (t : P j ⟶ F) => t.app j) (Sigma.ι_desc f j)
          change (Sigma.ι P j).app j ≫ e.app j = (f j).app j at hι
          rw [hι]
          have ha := (a.homEquiv (Projective.over (F.obj j)) F).apply_symm_apply
            (Projective.π (F.obj j))
          rw [Adjunction.homEquiv_unit] at ha
          exact ha
        exact epi_of_epi_fac h
      exact ⟨{ p := ∐ P, f := e, epi := NatTrans.epi_of_epi_app e }⟩
