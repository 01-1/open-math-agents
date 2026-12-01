import OMAStatements.S_mo_44771

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44771.main := by
  intro C _ _ M N A f g _ _
  let e : M ⊞ N ⟶ Limits.image (biprod.desc f g) := factorThruImage (biprod.desc f g)
  have he_desc : biprod.desc (biprod.inl ≫ e) (biprod.inr ≫ e) = e := by
    apply biprod.hom_ext' <;> simp
  have hw : pullback.fst f g ≫ (biprod.inl ≫ e) = pullback.snd f g ≫ (biprod.inr ≫ e) := by
    rw [← cancel_mono (Limits.image.ι (biprod.desc f g))]
    simp [e, Category.assoc, Limits.image.fac, pullback.condition]
  let sq : CommSq (pullback.fst f g) (pullback.snd f g) (biprod.inl ≫ e) (biprod.inr ≫ e) :=
    ⟨hw⟩
  refine ⟨sq, ⟨sq.isColimitEquivIsColimitCokernelCofork.symm ?_⟩⟩
  have hk_comp (s : CokernelCofork (biprod.lift (pullback.fst f g) (-pullback.snd f g))) :
      kernel.ι e ≫ s.π = 0 := by
    let k := kernel.ι e
    have h0 : k ≫ biprod.desc f g = 0 := by
      calc k ≫ biprod.desc f g
          = k ≫ e ≫ Limits.image.ι (biprod.desc f g) := by
            simp [e, Limits.image.fac]
        _ = (k ≫ e) ≫ Limits.image.ι (biprod.desc f g) := (Category.assoc _ _ _).symm
        _ = 0 ≫ Limits.image.ι (biprod.desc f g) := by rw [kernel.condition]
        _ = 0 := Limits.zero_comp
    have hcond : (k ≫ biprod.fst) ≫ f = (-(k ≫ biprod.snd)) ≫ g := by
      have h0' : k ≫ (biprod.fst ≫ f + biprod.snd ≫ g) = 0 := by
        rw [← biprod.desc_eq]
        exact h0
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at h0'
      rw [Preadditive.neg_comp, eq_neg_iff_add_eq_zero]
      exact h0'
    let u := pullback.lift (k ≫ biprod.fst) (-(k ≫ biprod.snd)) hcond
    have hu : u ≫ biprod.lift (pullback.fst f g) (-pullback.snd f g) = k := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd, neg_neg]
    calc k ≫ s.π
        = u ≫ biprod.lift (pullback.fst f g) (-pullback.snd f g) ≫ s.π := by
          rw [← hu, Category.assoc]
      _ = u ≫ 0 := by rw [CokernelCofork.condition]
      _ = 0 := Limits.comp_zero
  refine Cofork.IsColimit.mk _
    (fun s => Abelian.epiDesc e s.π (hk_comp s))
    (fun s => by
      dsimp
      rw [he_desc, Abelian.comp_epiDesc])
    (fun s m hm => by
      dsimp at hm ⊢
      rw [← cancel_epi e, Abelian.comp_epiDesc]
      simpa [he_desc] using hm)
