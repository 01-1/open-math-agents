import OMAStatements.S_mo_297917
import Mathlib
open MeasureTheory Metric Filter Set Topology
private theorem qn : ¬ LocallyCompactSpace ℚ := by
  intro h
  have H := dense_iInter_of_isOpen (f := fun q : ℚ => ({q} : Set ℚ)ᶜ) (fun _ => isOpen_compl_singleton) (fun q => dense_compl_singleton q)
  obtain ⟨q, hq⟩ := H.nonempty
  exact (mem_iInter.mp hq q) rfl
private theorem shrink (μ : Measure ℚ) [IsLocallyFiniteMeasure μ] (s : Set ℚ) (hs : MeasurableSet s) (x : ℚ) (hx : x ∈ s) : Tendsto (fun r : ℝ => μ (s ∩ ball x r)) (𝓝[>] 0) (𝓝 (μ {x})) := by
  obtain ⟨u, hu, hf⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  have H := tendsto_measure_biInter_gt (μ := μ) (a := (0 : ℝ)) (s := fun t => s ∩ ball x t) (fun t _ => (hs.inter isOpen_ball.measurableSet).nullMeasurableSet) (fun i j _ hij => inter_subset_inter_right _ (ball_subset_ball hij)) ⟨r, hr, ne_of_lt (lt_of_le_of_lt (measure_mono (inter_subset_right.trans hru)) hf)⟩
  have he : (⋂ r : ℝ, ⋂ (_ : r > 0), s ∩ ball x r) = {x} := by
    ext y
    simp only [mem_iInter, mem_inter_iff, mem_singleton_iff, mem_ball]
    constructor
    · intro h
      by_contra hn
      exact lt_irrefl _ (h _ (dist_pos.mpr hn)).2
    · rintro rfl r hr
      exact ⟨hx, by simpa using hr⟩
  rwa [he] at H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297917.main) := by
  intro h
  obtain ⟨μ, hμ, s, hs, bad⟩ := h ℚ qn
  letI := hμ
  apply bad
  have pos : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
    have aux : ∀ y : ℚ, ∀ᵐ x ∂μ, μ {y} = 0 → x ≠ y := by
      intro y
      by_cases hy : μ {y} = 0
      · filter_upwards [show ∀ᵐ x ∂μ, x ∉ ({y} : Set ℚ) from ae_iff.mpr (by simpa using hy)] with x hx using fun _ => hx
      · exact Eventually.of_forall (fun _ hh => (hy hh).elim)
    filter_upwards [ae_all_iff.mpr aux] with x hx using fun hz => hx x hz rfl
  filter_upwards [pos] with x hx
  intro hxs
  have den := shrink μ univ MeasurableSet.univ x (mem_univ x)
  simp only [univ_inter] at den
  have hf : μ {x} ≠ ⊤ := measure_singleton_lt_top.ne
  have lim := ENNReal.Tendsto.div (shrink μ s hs x hxs) (Or.inl hx) den (Or.inl hf)
  simpa [ENNReal.div_self hx hf] using lim
