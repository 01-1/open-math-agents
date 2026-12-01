import OMAStatements.S_mo_442242

open CategoryTheory Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_442242.main := by
  intro k _ K _ _ _ X Y p q f h
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let m : pullback p g ⟶ pullback q g :=
    pullback.map p g q g f (𝟙 _) (𝟙 _) (by simp [h]) (by simp)
  change Smooth m ↔ Smooth f
  have hm : IsPullback m (pullback.fst p g) (pullback.fst q g) f := by
    have hf : m ≫ pullback.fst q g = pullback.fst p g ≫ f := pullback.lift_fst _ _ _
    have hs : m ≫ pullback.snd q g = pullback.snd p g := by
      exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    refine IsPullback.of_right ?_ hf (IsPullback.of_hasPullback q g).flip
    rw [hs, h]
    exact (IsPullback.of_hasPullback p g).flip
  have hflat : Flat g ∧ Surjective g := by
    apply (flat_and_surjective_SpecMap_iff _).2
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  let Q : MorphismProperty Scheme := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  letI : Flat g := hflat.1
  letI : Surjective g := hflat.2
  letI : QuasiCompact g := by dsimp [g]; infer_instance
  have hfst : Q (pullback.fst q g) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.iff_of_isPullback (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hm hfst
