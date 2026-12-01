import OMAStatements.S_mo_280422

namespace OMA.X_mo_280422

open MeasureTheory OMA.S_mo_280422

instance probSq : IsProbabilityMeasure square := by
  unfold square
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  infer_instance

lemma cont_dist (red : Point) : Continuous (fun y => distance red y) := by
  unfold distance
  fun_prop

lemma cont_nearest (n : ℕ) (red : Point) : Continuous (fun blue : Fin (n+1) → Point => nearest red blue) := by
  unfold nearest
  apply Continuous.finset_inf'_apply
  intro i _
  exact (cont_dist red).comp (continuous_apply i)

lemma inner_eq (n : ℕ) (red : Point) :
    ∫⁻ blue : Fin (n+1) → Point, ENNReal.ofReal (nearest red blue) ∂Measure.pi (fun _ => square) =
    ∫⁻ r in Set.Ioi (0 : ℝ), (1 - square {y | distance red y ≤ r})^(n+1) := by
  rw [lintegral_eq_lintegral_meas_lt]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp only []
    have hset : {blue : Fin (n+1) → Point | r < nearest red blue} =
        Set.pi Set.univ (fun _ => {y | r < distance red y}) := by
      ext blue
      simp [nearest, Finset.lt_inf'_iff]
    rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hc : {y | r < distance red y} = {y | distance red y ≤ r}ᶜ := by
      ext y; simp
    rw [hc, prob_compl_eq_one_sub]
    exact measurableSet_le (cont_dist red).measurable measurable_const
  · exact Filter.Eventually.of_forall (fun blue => by
      unfold nearest
      apply Finset.le_inf'
      intro i _
      exact Real.sqrt_nonneg _)
  · exact (cont_nearest n red).measurable.aemeasurable

end OMA.X_mo_280422

theorem OMA.solution : type_of% @OMA.S_mo_280422.main := by
  intro n
  congr 1
  funext red
  exact OMA.X_mo_280422.inner_eq n red
