import OMAStatements.S_mo_68908
import Mathlib

open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff

open OMA.S_mo_68908 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68908.main) := by
  intro h
  have hd := h ∅ Bornology.isBounded_empty
  have hbot : complexFourierSpan (∅ : Set Plane) = ⊥ := by
    unfold complexFourierSpan
    rw [Submodule.span_eq_bot]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, b, -, -, hb, hfe⟩ := hf
    have hb0 : ∀ y, b y = 0 := fun y => by
      by_contra hne
      exact hb (subset_tsupport b hne)
    have hf0 : f = 0 := by
      refine Lp.ext (hfe.trans ?_)
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with x hx
      rw [hx, hb0]
      simp
    rw [hf0]
    exact FourierTransform.fourier_zero
  rw [hbot, Submodule.bot_coe] at hd
  have huniv := hd.closure_eq
  rw [closure_singleton] at huniv
  have hs : MeasurableSet (Metric.ball (0 : Space) 1) := measurableSet_ball
  have hsfin : volume (Metric.ball (0 : Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hspos : 0 < volume (Metric.ball (0 : Space) 1) := Metric.measure_ball_pos volume 0 one_pos
  set g : L2Space := indicatorConstLp 2 hs hsfin (1 : ℂ) with hg
  have hg0 : g = 0 := by
    have : g ∈ ({0} : Set L2Space) := huniv ▸ Set.mem_univ g
    exact this
  have hn : ‖g‖ = ‖(1 : ℂ)‖ * volume.real (Metric.ball (0 : Space) 1) ^ (1 / (2 : ENNReal).toReal) :=
    norm_indicatorConstLp (by norm_num) (by norm_num)
  rw [hg0, norm_zero, norm_one, one_mul] at hn
  have hpos : 0 < volume.real (Metric.ball (0 : Space) 1) := ENNReal.toReal_pos hspos.ne' hsfin
  have := Real.rpow_pos_of_pos hpos (1 / (2 : ENNReal).toReal)
  linarith
