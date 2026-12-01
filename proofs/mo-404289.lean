import OMAStatements.S_mo_404289

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι _ _ μ _ X ℱ hX hmart
  refine ⟨Filtration.stronglyAdapted_natural hX, fun i j hij => ?_⟩
  have hle : Filtration.natural X hX i ≤ ℱ i := by
    refine iSup₂_le fun k hk => ?_
    exact ((hmart.stronglyMeasurable k).mono (ℱ.mono hk)).measurable.comap_le
  have h1 : μ[μ[X j | ℱ i] | Filtration.natural X hX i] =ᵐ[μ] μ[X j | Filtration.natural X hX i] :=
    condExp_condExp_of_le hle (ℱ.le i)
  have h2 : μ[μ[X j | ℱ i] | Filtration.natural X hX i] =ᵐ[μ] μ[X i | Filtration.natural X hX i] :=
    condExp_congr_ae (hmart.2 i j hij)
  have h3 : μ[X i | Filtration.natural X hX i] = X i :=
    condExp_of_stronglyMeasurable ((Filtration.natural X hX).le i)
      (Filtration.stronglyAdapted_natural hX i) (hmart.integrable i)
  rw [← h3]
  exact h1.symm.trans h2
