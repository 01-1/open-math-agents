import OMAStatements.S_mo_343887
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_mo_343887

private lemma measurableSet_diagonal_of_standardBorel {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] : MeasurableSet (Set.diagonal Y) := by
  obtain ⟨t, ht1, ht2⟩ := StandardBorelSpace.polish (α := Y)
  let : TopologicalSpace Y := t
  have : BorelSpace Y := ht1
  have : PolishSpace Y := ht2
  exact isClosed_diagonal.measurableSet

private lemma measurableSingletonClass_of_standardBorel {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] : MeasurableSingletonClass Y := by
  obtain ⟨t, ht1, ht2⟩ := StandardBorelSpace.polish (α := Y)
  let : TopologicalSpace Y := t
  have : BorelSpace Y := ht1
  have : PolishSpace Y := ht2
  infer_instance

private lemma compProd_eq_of_isDisintegration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h)
    (κ : Kernel Y X) (hκ : IsDisintegration μ h κ) :
    (μ.map h) ⊗ₘ κ = μ.map (fun x => (h x, x)) := by
  obtain ⟨hMarkov, hconc, hint⟩ := hκ
  have : IsMarkovKernel κ := hMarkov
  have hfun : Measurable (fun x => (h x, x)) := hh.prodMk measurable_id
  have : IsProbabilityMeasure (μ.map h) := Measure.isProbabilityMeasure_map hh.aemeasurable
  have : IsProbabilityMeasure (μ.map (fun x => (h x, x))) :=
    Measure.isProbabilityMeasure_map hfun.aemeasurable
  refine Measure.ext_prod fun {B A} hB hA => ?_
  rw [Measure.compProd_apply_prod hB hA, Measure.map_apply hfun (hB.prod hA)]
  have hpre : (fun x => (h x, x)) ⁻¹' (B ×ˢ A) = h ⁻¹' B ∩ A := rfl
  rw [hpre, ← hint (h ⁻¹' B ∩ A) ((hh hB).inter hA), ← lintegral_indicator hB]
  refine lintegral_congr_ae ?_
  filter_upwards [hconc] with y hy
  by_cases hyB : y ∈ B
  · rw [Set.indicator_of_mem hyB]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
    have hsub : A ⊆ (h ⁻¹' B ∩ A) ∪ (h ⁻¹' {y})ᶜ := by
      intro x hx
      by_cases hxy : h x = y
      · left; exact ⟨by simp [hxy, hyB], hx⟩
      · right; exact hxy
    calc κ y A ≤ κ y ((h ⁻¹' B ∩ A) ∪ (h ⁻¹' {y})ᶜ) := measure_mono hsub
      _ ≤ κ y (h ⁻¹' B ∩ A) + κ y (h ⁻¹' {y})ᶜ := measure_union_le _ _
      _ = κ y (h ⁻¹' B ∩ A) := by rw [hy, add_zero]
  · rw [Set.indicator_of_notMem hyB]
    have hsub : h ⁻¹' B ∩ A ⊆ (h ⁻¹' {y})ᶜ := by
      intro x ⟨hxB, _⟩ hxy
      exact hyB (hxy ▸ hxB)
    exact (le_antisymm ((measure_mono hsub).trans (le_of_eq hy)) bot_le).symm

private lemma exists_isDisintegration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (h : X → Y) (hh : Measurable h) :
    ∃ κ : Kernel Y X, IsDisintegration μ h κ := by
  have : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h1
    exact zero_ne_one h1
  have hfun : Measurable (fun x => (h x, x)) := hh.prodMk measurable_id
  let ρ : Measure (Y × X) := μ.map (fun x => (h x, x))
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hfun.aemeasurable
  have hfst : ρ.fst = μ.map h := by
    change (μ.map (fun x => (h x, x))).map Prod.fst = μ.map h
    rw [Measure.map_map measurable_fst hfun]
    rfl
  have hcomp : (μ.map h) ⊗ₘ ρ.condKernel = ρ := by
    rw [← hfst]
    exact ρ.disintegrate ρ.condKernel
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  · have hdiag : MeasurableSet (Set.diagonal Y) := measurableSet_diagonal_of_standardBorel
    let S : Set (Y × X) := (fun p : Y × X => (p.1, h p.2)) ⁻¹' (Set.diagonal Y)ᶜ
    have hS : MeasurableSet S := (measurable_fst.prodMk (hh.comp measurable_snd)) hdiag.compl
    have hρS : ρ S = 0 := by
      change (μ.map (fun x => (h x, x))) S = 0
      rw [Measure.map_apply hfun hS]
      have hemp : (fun x => (h x, x)) ⁻¹' S = ∅ := by
        ext x; simp [S, Set.diagonal]
      rw [hemp, measure_empty]
    have hlint : ∫⁻ y, ρ.condKernel y (Prod.mk y ⁻¹' S) ∂(μ.map h) = 0 := by
      rw [← Measure.compProd_apply hS, hcomp, hρS]
    have hae := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).mp hlint
    filter_upwards [hae] with y hy
    have hsec : Prod.mk y ⁻¹' S = (h ⁻¹' {y})ᶜ := by
      ext x; simp [S, Set.diagonal, eq_comm]
    rwa [← hsec]
  · intro A hA
    have h1 := Measure.compProd_apply_prod (μ := μ.map h) (κ := ρ.condKernel) MeasurableSet.univ hA
    rw [Measure.restrict_univ, hcomp] at h1
    rw [← h1]
    change (μ.map (fun x => (h x, x))) (Set.univ ×ˢ A) = μ A
    rw [Measure.map_apply hfun (MeasurableSet.univ.prod hA)]
    congr 1
    ext x
    simp

private lemma isDisintegration_map {X Z Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) (f : X → Z) (hf : Measurable f) (h : Z → Y) (hh : Measurable h)
    (ω : Kernel Y X) (hω : IsDisintegration μ (h ∘ f) ω) :
    IsDisintegration (μ.map f) h (ω.map f) := by
  have : MeasurableSingletonClass Y := measurableSingletonClass_of_standardBorel
  obtain ⟨hMarkov, hconc, hint⟩ := hω
  have : IsMarkovKernel ω := hMarkov
  have hmap : (μ.map f).map h = μ.map (h ∘ f) := Measure.map_map hh hf
  refine ⟨⟨fun y => by rw [Kernel.map_apply _ hf]; exact Measure.isProbabilityMeasure_map hf.aemeasurable⟩, ?_, ?_⟩
  · rw [hmap]
    filter_upwards [hconc] with y hy
    rw [Kernel.map_apply' _ hf _ (hh (measurableSet_singleton y)).compl]
    exact hy
  · intro A hA
    rw [hmap, Measure.map_apply hf hA]
    have hfn : (fun y => (ω.map f) y A) = (fun y => ω y (f ⁻¹' A)) := by
      ext y; exact Kernel.map_apply' _ hf _ hA
    rw [hfn]
    exact hint (f ⁻¹' A) (hf hA)

private lemma main_general
    {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Z] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → Z) (hf : Measurable f)
    (h : Z → Y) (hh : Measurable h) :
    (∃ ω : Kernel Y X, IsDisintegration μ (h ∘ f) ω) ∧
    (∀ ω : Kernel Y X, IsDisintegration μ (h ∘ f) ω →
      IsDisintegration (μ.map f) h (ω.map f)) ∧
    (∀ (κ : Kernel Y Z) (ω : Kernel Y X),
      IsDisintegration (μ.map f) h κ →
      IsDisintegration μ (h ∘ f) ω →
      ∀ᵐ y ∂((μ.map f).map h), κ y = (ω y).map f) := by
  refine ⟨exists_isDisintegration μ (h ∘ f) (hh.comp hf),
    fun ω hω => isDisintegration_map μ f hf h hh ω hω, ?_⟩
  intro κ ω hκ hω
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have : IsProbabilityMeasure ((μ.map f).map h) :=
    Measure.isProbabilityMeasure_map hh.aemeasurable
  have hω' := isDisintegration_map μ f hf h hh ω hω
  have : IsMarkovKernel κ := hκ.1
  have : IsMarkovKernel (ω.map f) := hω'.1
  have hcomp1 := compProd_eq_of_isDisintegration (μ.map f) h hh κ hκ
  have hcomp2 := compProd_eq_of_isDisintegration (μ.map f) h hh (ω.map f) hω'
  have heq : ∀ᵐ y ∂((μ.map f).map h), κ y = (ω.map f) y :=
    Kernel.ae_eq_of_compProd_eq (hcomp1.trans hcomp2.symm)
  filter_upwards [heq] with y hy
  rw [hy, Kernel.map_apply _ hf]

theorem OMA.solution : type_of% @OMA.S_mo_343887.main := by
  refine ⟨fun {_ _ _} _ _ _ _ _ _ μ _ f hf h hh => main_general μ f hf h hh, ?_⟩
  intro d Y _ _ μ ν _ _ T hT _ h hh κ γ hκ
  have hf : Measurable (fun x : Fin d → ℝ => (x, T x)) := measurable_id.prodMk hT
  obtain ⟨⟨ω, hω⟩, _, huniq⟩ := main_general μ (fun x => (x, T x)) hf h hh
  exact ⟨ω, hω, huniq κ ω hκ hω⟩
