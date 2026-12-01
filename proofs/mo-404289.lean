import OMAStatements.S_mo_404289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 _ μ _ X ℱ hX hM
  have hle : ∀ i, MeasureTheory.Filtration.natural X hX i ≤ ℱ i := by
    intro i
    refine iSup₂_le ?_
    intro j hj
    exact (hM.stronglyAdapted j).measurable.comap_le.trans (ℱ.mono hj)
  refine ⟨MeasureTheory.Filtration.stronglyAdapted_natural hX, ?_⟩
  intro i j hij
  have h1 : MeasureTheory.condExp (MeasureTheory.Filtration.natural X hX i) μ
      (MeasureTheory.condExp (ℱ i) μ (X j)) =ᵐ[μ]
      MeasureTheory.condExp (MeasureTheory.Filtration.natural X hX i) μ (X j) :=
    MeasureTheory.condExp_condExp_of_le (hle i) (ℱ.le i)
  have h2 : MeasureTheory.condExp (MeasureTheory.Filtration.natural X hX i) μ (X i) = X i :=
    MeasureTheory.condExp_of_stronglyMeasurable
      ((MeasureTheory.Filtration.natural X hX).le i)
      ((MeasureTheory.Filtration.stronglyAdapted_natural hX) i) (hM.integrable i)
  have h3 : MeasureTheory.condExp (MeasureTheory.Filtration.natural X hX i) μ
      (MeasureTheory.condExp (ℱ i) μ (X j)) =ᵐ[μ]
      MeasureTheory.condExp (MeasureTheory.Filtration.natural X hX i) μ (X i) :=
    MeasureTheory.condExp_congr_ae (hM.2 i j hij)
  filter_upwards [h1, h3] with ω a b
  rw [← a, b, h2]
