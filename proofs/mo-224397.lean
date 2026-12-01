import OMAStatements.S_mo_224397

open Function Set MeasureTheory ProbabilityTheory OMA.S_mo_224397

namespace OMA.S_mo_224397

private theorem preserving_of_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {f : A → B} {i : B → C} {α : Measure A} {β : Measure B}
    {γ : Measure C} (hi : MeasurableEmbedding i) (hi' : MeasurePreserving i β γ)
    (h : MeasurePreserving (i ∘ f) α γ) : MeasurePreserving f α β := by
  have hf := hi.measurable_comp_iff.mp h.measurable
  refine ⟨hf, hi.map_injective ?_⟩
  rw [Measure.map_map hi.measurable hf, h.map_eq, hi'.map_eq]

private theorem embedding_of_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {f : A → B} {j : B → C} (hf : Measurable f) (hj : Measurable j)
    (hj' : Injective j) (h : MeasurableEmbedding (j ∘ f)) : MeasurableEmbedding f := by
  refine ⟨fun _ _ hxy => h.injective (congrArg j hxy), hf, ?_⟩
  intro t ht
  rw [← hj'.preimage_image (f '' t), image_image]
  exact hj (h.measurableSet_image.mpr ht)

private theorem ae_mem_range_of_preserving {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {f : A → B} {α : Measure A} {β : Measure B}
    (hf : MeasurableEmbedding f) (hp : MeasurePreserving f α β) :
    ∀ᵐ x ∂β, x ∈ range f := by
  rw [← hp.map_eq, hf.ae_map_iff]
  exact Filter.Eventually.of_forall fun x => mem_range_self x

universe u v

variable {G : Type v} [Group G] {X : Type u} [MeasurableSpace X] [MulAction G X]
  {ν : Measure X}

private theorem independentFlip_of_root (h : HasCartesianRoot (G := G) ν) :
    HasIndependentFlip (G := G) ν := by
  classical
  rcases h with ⟨Y, mY, aY, μ, hμ, hY, W, mW, aW, ρ, i, f, hi, hf⟩
  let _ := mY
  let _ := aY
  let _ := hμ
  let _ := mW
  let _ := aW
  let V : Set (Y × Y) := range f
  have hV : MeasurableSet V := hf.1.measurableSet_range
  have hVae : ∀ᵐ z ∂μ.prod μ, z ∈ V := ae_mem_range_of_preserving hf.1 hf.2.1
  have hswap : MeasurePreserving (Prod.swap : Y × Y → Y × Y) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  -- Intersect with the flipped range so that the flip is everywhere defined on the chart.
  let C : SubMulAction G (Y × Y) :=
    { carrier := V ∩ Prod.swap ⁻¹' V
      smul_mem' := by
        intro g z hz
        change z ∈ V ∧ z.swap ∈ V at hz
        change g • z ∈ V ∧ g • z.swap ∈ V
        constructor
        · obtain ⟨w, hw⟩ := hz.1
          exact ⟨g • w, (hf.2.2 g w).trans (congrArg (g • ·) hw)⟩
        · obtain ⟨w, hw⟩ := hz.2
          exact ⟨g • w, (hf.2.2 g w).trans (congrArg (g • ·) hw)⟩ }
  have hC : MeasurableSet (C : Set (Y × Y)) := hV.inter (hswap.measurable hV)
  have hCae : ∀ᵐ z ∂μ.prod μ, z ∈ (C : Set (Y × Y)) :=
    hVae.and (hswap.quasiMeasurePreserving.ae hVae)
  let ρ' : Measure C := (μ.prod μ).comap (Subtype.val : C → Y × Y)
  let k : C → Y × Y := Subtype.val
  have hk : MeasurableEmbedding k := MeasurableEmbedding.subtype_coe hC
  have hkp : MeasurePreserving k ρ' (μ.prod μ) := by
    refine ⟨hk.measurable, ?_⟩
    change Measure.map k ((μ.prod μ).comap k) = μ.prod μ
    rw [hk.map_comap, show range k = (C : Set (Y × Y)) from Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem hCae]
  let j : C → W := hf.1.equivRange.symm ∘ Set.inclusion (show (C : Set (Y × Y)) ⊆ V from
    fun _ hz => hz.1)
  have hfj : f ∘ j = k := by
    funext z
    change f (hf.1.equivRange.symm (⟨z.val, z.property.1⟩ : V)) = z.val
    have hz := hf.1.equivRange.apply_symm_apply (⟨z.val, z.property.1⟩ : V)
    simpa only [MeasurableEmbedding.equivRange_apply] using congrArg Subtype.val hz
  have hj : Measurable j :=
    hf.1.equivRange.symm.measurable.comp (measurable_inclusion fun _ hz => hz.1)
  have hjemb : MeasurableEmbedding j := by
    apply embedding_of_comp hj hf.1.measurable hf.1.injective
    rwa [hfj]
  have hjp : MeasurePreserving j ρ' ρ := by
    apply preserving_of_comp hf.1 hf.2.1
    rwa [hfj]
  have hjg (g : G) (z : C) : j (g • z) = g • j z := by
    apply hf.1.injective
    have heq (w : C) : f (j w) = k w := congrFun hfj w
    rw [heq, hf.2.2, heq]
    rfl
  have hchart : IsConullChart (G := G) ρ' ν (i ∘ j) :=
    ⟨hi.1.comp hjemb, hi.2.1.comp hjp, fun g z => by
      exact (congrArg i (hjg g z)).trans (hi.2.2 g (j z))⟩
  let s : C → C := fun z => ⟨z.val.swap, ⟨z.property.2, z.property.1⟩⟩
  have hks : k ∘ s = Prod.swap ∘ k := rfl
  have hsp : MeasurePreserving s ρ' ρ' := by
    apply preserving_of_comp hk hkp
    rw [hks]
    exact hswap.comp hkp
  refine ⟨C, inferInstance, inferInstance, ρ', i ∘ j, hchart, s, fun _ => rfl, hsp,
    fun _ _ => rfl, ?_⟩
  let p : C → Y := fun z => z.val.1
  let r : Setoid C := Setoid.ker p
  have hr (g : G) ⦃x y : C⦄ (hxy : r x y) : r (g • x) (g • y) :=
    congrArg (fun y : Y => g • y) hxy
  let q : C → Quotient r := Quotient.mk r
  let l : Quotient r → Y := Quotient.lift p fun _ _ hxy => hxy
  have hl : Injective l := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound (s := r) (show r a b from h)
  let mQ : MeasurableSpace (Quotient r) := mY.comap l
  let _ := mQ
  have hlm : Measurable l := comap_measurable l
  have hq : Measurable q :=
    measurable_comap_iff.mpr (measurable_fst.comp hk.measurable)
  have hqg (g : G) : Measurable (quotientTranslate r hr g) := by
    apply measurable_comap_iff.mpr
    have he : l ∘ quotientTranslate r hr g = (g • · : Y → Y) ∘ l := by
      funext a
      induction a using Quotient.inductionOn
      rfl
    rw [he]
    exact (hY g).measurable.comp hlm
  refine ⟨r, hr, mQ, hq, hqg, ?_, ?_⟩
  · apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B hA hB
    obtain ⟨A', hA', rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hB
    change ρ' (k ⁻¹' (A' ×ˢ B')) =
      ρ' (k ⁻¹' (Prod.fst ⁻¹' A')) * ρ' (k ⁻¹' (Prod.snd ⁻¹' B'))
    rw [hkp.measure_preimage (hA'.prod hB').nullMeasurableSet,
      hkp.measure_preimage (measurable_fst hA').nullMeasurableSet,
      hkp.measure_preimage (measurable_snd hB').nullMeasurableSet,
      Measure.prod_prod, measurePreserving_fst.measure_preimage hA'.nullMeasurableSet,
      measurePreserving_snd.measure_preimage hB'.nullMeasurableSet]
  · exact embedding_of_comp (hq.prodMk (hq.comp hsp.measurable)) (hlm.prodMap hlm)
      (hl.prodMap hl) hk

private theorem root_of_independentFlip [IsProbabilityMeasure ν]
    (hν : PreservesMeasure (G := G) ν)
    (h : HasIndependentFlip (G := G) ν) : HasCartesianRoot (G := G) ν := by
  rcases h with ⟨W, mW, aW, ρ, i, hi, s, _, hs, hsg, r, hr, mQ, hq, hqg, hind, hemb⟩
  let _ := mW
  let _ := aW
  let _ := mQ
  let q : W → Quotient r := Quotient.mk r
  let aQ : MulAction G (Quotient r) :=
    { smul := quotientTranslate r hr
      one_smul := fun z => Quotient.inductionOn z fun x =>
        congrArg q (one_smul G x)
      mul_smul := fun g h z => Quotient.inductionOn z fun x =>
        congrArg q (mul_smul g h x) }
  let _ := aQ
  let μ := ρ.map q
  have hqp : MeasurePreserving q ρ μ := ⟨hq, rfl⟩
  have hW (g : G) : MeasurePreserving (g • · : W → W) ρ ρ := by
    apply preserving_of_comp hi.1 hi.2.1
    have he : i ∘ (g • · : W → W) = (g • · : X → X) ∘ i := funext (hi.2.2 g)
    rw [he]
    exact (hν g).comp hi.2.1
  have hQ (g : G) : MeasurePreserving (g • · : Quotient r → Quotient r) μ μ := by
    exact hqp.of_semiconj (hW g) (fun _ => rfl) (hqg g)
  have : IsProbabilityMeasure (ρ.map i) := by
    rw [hi.2.1.map_eq]
    infer_instance
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_of_map i
  have hμ : IsProbabilityMeasure μ := by
    exact Measure.isProbabilityMeasure_map hq.aemeasurable
  have hp : MeasurePreserving (fun x => (q x, q (s x))) ρ (μ.prod μ) := by
    refine ⟨hemb.measurable, ?_⟩
    have hpair := hind.map_prod_eq_prod_map_map hq.aemeasurable (hq.comp hs.measurable).aemeasurable
    change ρ.map (fun x => (q x, q (s x))) = μ.prod (ρ.map (q ∘ s)) at hpair
    rw [hpair, ← Measure.map_map hq hs.measurable, hs.map_eq]
  refine ⟨Quotient r, mQ, aQ, μ, hμ, hQ, W, mW, aW, ρ, i, _, hi, hemb, hp, ?_⟩
  intro g x
  exact Prod.ext rfl (congrArg q (hsg g x))

end OMA.S_mo_224397

theorem OMA.solution : type_of% @OMA.S_mo_224397.main := by
  intro G _ _ X _ _ ν _ hν
  exact ⟨independentFlip_of_root, root_of_independentFlip hν⟩
