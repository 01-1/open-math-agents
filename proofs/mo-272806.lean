import OMAStatements.S_mo_272806
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V inst p H
  classical
  letI : MeasurableSingletonClass (SimpleGraph V) := by
    constructor
    intro K
    have h : SimpleGraph.Adj ⁻¹' ({K.Adj} : Set (V → V → Prop)) = {K} := by
      ext G
      change G.Adj = K.Adj ↔ G = K
      exact SimpleGraph.adj_injective.eq_iff
    rw [← h]
    exact SimpleGraph.measurable_adj (measurableSet_singleton _)
  let ν := SimpleGraph.binomialRandom V p
  let f := fun G : SimpleGraph V => G ⊔ H
  let g := fun G : SimpleGraph V => G ⊓ Hᶜ
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  refine ⟨ν.map f, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply hf MeasurableSet.of_discrete]
    have h : f ⁻¹' {G | H ≤ G} = Set.univ := Set.eq_univ_of_forall (fun G => by
      change H ≤ f G
      exact le_sup_right)
    rw [h, measure_univ]
  · change (ν.map f).map g = ν.map g
    rw [Measure.map_map hg hf]
    congr 1
    funext G
    simp [f, g, inf_sup_right]
