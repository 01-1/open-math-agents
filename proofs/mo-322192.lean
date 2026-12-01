import OMAStatements.S_mo_322192
import Mathlib

/-!
# MathOverflow 322192: no polynomial-in-`ε` concentration bound for small blowups

Take `μ = (δ₀ + δ₁)/2` on `ℝ` and `B = {0}`, so `μ(B) = 1/2`. For `0 < ε < 1` the closed
`ε`-blowup of `B` contains `0` but not `1`, so `1 - μ(B^ε) = 1/2`, while `ε · p(ε) → 0` as
`ε → 0` for every polynomial `p`. Hence no positive cutoff `δ` and polynomial `p` can work.
-/

open MeasureTheory Filter OMA.S_mo_322192
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  intro h
  set μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1) with hμ
  have hμv : ∀ s : Set ℝ, μ s = 2⁻¹ * (s.indicator 1 (0 : ℝ) + s.indicator 1 (1 : ℝ)) := by
    intro s
    simp [hμ, Measure.dirac_apply, mul_add]
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμv]; simp only [Set.indicator_univ, Pi.one_apply, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have half : ((2 : ℝ≥0∞)⁻¹ * (1 + 0)).toReal = 1 / 2 := by simp
  have hB : μ.real {0} = 1 / 2 := by
    rw [measureReal_def, hμv]
    rw [Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ))]
    simpa using half
  have hblow : ∀ ε : ℝ, 0 < ε → ε < 1 → μ.real (blowup {0} ε) = 1 / 2 := by
    intro ε hε hε1
    have h0 : (0 : ℝ) ∈ blowup {0} ε := by
      show Metric.infDist (0 : ℝ) {0} ≤ ε
      rw [Metric.infDist_singleton, dist_self]; exact hε.le
    have h1 : (1 : ℝ) ∉ blowup {0} ε := by
      show ¬ Metric.infDist (1 : ℝ) {0} ≤ ε
      rw [Metric.infDist_singleton, Real.dist_eq]; norm_num; linarith
    rw [measureReal_def, hμv, Set.indicator_of_mem h0, Set.indicator_of_notMem h1]
    simpa using half
  obtain ⟨δ, hδ, -, p, hp⟩ := h ℝ μ {0} (measurableSet_singleton _) (by rw [hB]; norm_num)
    (by rw [hB]; norm_num)
  have hcont : Tendsto (fun ε : ℝ => ε * p.eval ε) (𝓝 0) (𝓝 0) :=
    (continuous_id.mul (Polynomial.continuous p)).tendsto' 0 0 (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set ε := min (r / 2) (min δ (1 / 2)) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min hδ (by norm_num))
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hεr : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 := hp ε hε0 hεδ
  rw [hblow ε hε0 hε1] at h1
  have h2 := hr' hεr
  linarith
