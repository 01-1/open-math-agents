import OMAStatements.S_mo_89801
import Mathlib

open OMA.S_mo_89801
open Set Filter Function MeasureTheory
open scoped Topology ENNReal

private lemma abs_chi_le_one (ξ v : ℝ) : |chi ξ v| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

private lemma measurable_chi : Measurable (Function.uncurry chi) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ 0} :=
    (measurableSet_le measurable_snd measurable_fst).inter (measurableSet_le measurable_fst measurable_const)
  show Measurable (fun p : ℝ × ℝ =>
    if 0 ≤ p.1 ∧ p.1 ≤ p.2 then (1 : ℝ) else if p.2 ≤ p.1 ∧ p.1 ≤ 0 then -1 else 0)
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

private lemma lintegral_chi_sub (v₁ v₂ : ℝ) :
    (∫⁻ ξ : ℝ, ‖chi ξ v₁ - chi ξ v₂‖ₑ) = ‖v₁ - v₂‖ₑ := by
  wlog hv : v₁ ≤ v₂ generalizing v₁ v₂
  · have h := this v₂ v₁ (le_of_not_ge hv)
    simpa only [enorm_sub_rev] using h
  have h_eq : ∀ ξ ∉ ({0, v₁, v₂} : Set ℝ),
      ‖chi ξ v₁ - chi ξ v₂‖ₑ = (Set.Ioo v₁ v₂).indicator (fun _ => (1 : ℝ≥0∞)) ξ := by
    intro ξ hξ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hξ
    rcases hξ with ⟨h0, h1, h2⟩
    by_cases hI : ξ ∈ Set.Ioo v₁ v₂
    · rw [Set.indicator_of_mem hI]
      rcases hI with ⟨hξ1, hξ2⟩
      unfold chi
      rcases lt_trichotomy ξ 0 with hξ0 | rfl | hξ0
      · have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v₁) := fun ⟨h, _⟩ => by linarith
        have a2 : ¬ (0 ≤ ξ ∧ ξ ≤ v₂) := fun ⟨h, _⟩ => by linarith
        have b1 : v₁ ≤ ξ ∧ ξ ≤ 0 := ⟨hξ1.le, hξ0.le⟩
        have b2 : ¬ (v₂ ≤ ξ ∧ ξ ≤ 0) := fun ⟨h, _⟩ => by linarith
        rw [if_neg a1, if_neg a2, if_pos b1, if_neg b2]
        norm_num
      · exact absurd rfl h0
      · have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v₁) := fun ⟨_, h⟩ => by linarith
        have a2 : 0 ≤ ξ ∧ ξ ≤ v₂ := ⟨hξ0.le, hξ2.le⟩
        have b1 : ¬ (v₁ ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
        rw [if_neg a1, if_pos a2, if_neg b1]
        norm_num
    · rw [Set.indicator_of_notMem hI]
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hI
      have hξ_out : ξ < v₁ ∨ v₂ < ξ := by
        rcases hI with hle | hge
        · left; exact lt_of_le_of_ne hle h1
        · right; exact lt_of_le_of_ne hge (Ne.symm h2)
      unfold chi
      rcases hξ_out with hlt | hgt
      · rcases lt_trichotomy ξ 0 with hξ0 | rfl | hξ0
        · have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v₁) := fun ⟨h, _⟩ => by linarith
          have a2 : ¬ (0 ≤ ξ ∧ ξ ≤ v₂) := fun ⟨h, _⟩ => by linarith
          have b1 : ¬ (v₁ ≤ ξ ∧ ξ ≤ 0) := fun ⟨h, _⟩ => by linarith
          have b2 : ¬ (v₂ ≤ ξ ∧ ξ ≤ 0) := fun ⟨h, _⟩ => by linarith
          simp [a1, a2, b1, b2]
        · exact absurd rfl h0
        · have a1 : 0 ≤ ξ ∧ ξ ≤ v₁ := ⟨hξ0.le, hlt.le⟩
          have a2 : 0 ≤ ξ ∧ ξ ≤ v₂ := ⟨hξ0.le, hlt.le.trans hv⟩
          simp [a1, a2]
      · rcases lt_trichotomy ξ 0 with hξ0 | rfl | hξ0
        · have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v₁) := fun ⟨h, _⟩ => by linarith
          have a2 : ¬ (0 ≤ ξ ∧ ξ ≤ v₂) := fun ⟨h, _⟩ => by linarith
          have b1 : v₁ ≤ ξ ∧ ξ ≤ 0 := ⟨(hv.trans hgt.le), hξ0.le⟩
          have b2 : v₂ ≤ ξ ∧ ξ ≤ 0 := ⟨hgt.le, hξ0.le⟩
          simp [a1, a2, b1, b2]
        · exact absurd rfl h0
        · have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v₁) := fun ⟨_, h⟩ => by linarith
          have a2 : ¬ (0 ≤ ξ ∧ ξ ≤ v₂) := fun ⟨_, h⟩ => by linarith
          have b1 : ¬ (v₁ ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
          have b2 : ¬ (v₂ ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
          simp [a1, a2, b1, b2]
  have hae : (fun ξ : ℝ => ‖chi ξ v₁ - chi ξ v₂‖ₑ) =ᵐ[volume]
      (Set.Ioo v₁ v₂).indicator (fun _ => (1 : ℝ≥0∞)) := by
    have hnull : volume ({0, v₁, v₂} : Set ℝ) = 0 :=
      (Set.toFinite ({0, v₁, v₂} : Set ℝ)).measure_zero volume
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ξ hξ => ?_) hnull
    by_contra hnot
    exact hξ (h_eq ξ hnot)
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo, setLIntegral_one,
    Real.volume_Ioo, Real.enorm_eq_ofReal_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv)]

private lemma integral_chi_sq (v : ℝ) : (∫ ξ : ℝ, (chi ξ v) ^ 2) = |v| := by
  have h_eq : ∀ ξ ∉ ({0, v} : Set ℝ), (chi ξ v) ^ 2 =
      (Set.Ioo (min 0 v) (max 0 v)).indicator (fun _ => (1 : ℝ)) ξ := by
    intro ξ hξ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hξ
    rcases hξ with ⟨h0, hv⟩
    by_cases hI : ξ ∈ Set.Ioo (min 0 v) (max 0 v)
    · rw [Set.indicator_of_mem hI]
      rw [Set.mem_Ioo, min_lt_iff, lt_max_iff] at hI
      unfold chi
      rcases hI with ⟨h_or1, h_or2⟩
      rcases lt_trichotomy ξ 0 with hξ0 | rfl | hξ0
      · have hv_lt : v < ξ := by
          rcases h_or1 with h | h
          · exact absurd h (not_lt.mpr hξ0.le)
          · exact h
        have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v) := fun ⟨h, _⟩ => by linarith
        have b1 : v ≤ ξ ∧ ξ ≤ 0 := ⟨hv_lt.le, hξ0.le⟩
        simp [a1, b1]
      · exact absurd rfl h0
      · have hξ_lt : ξ < v := by
          rcases h_or2 with h | h
          · exact absurd h (not_lt.mpr hξ0.le)
          · exact h
        have a1 : 0 ≤ ξ ∧ ξ ≤ v := ⟨hξ0.le, hξ_lt.le⟩
        simp [a1]
    · rw [Set.indicator_of_notMem hI]
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hI
      have h_out : ξ < min 0 v ∨ max 0 v < ξ := by
        rcases hI with hle | hge
        · left
          refine lt_of_le_of_ne hle ?_
          rcases min_cases 0 v with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> assumption
        · right
          refine lt_of_le_of_ne hge ?_
          rcases max_cases 0 v with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> exact Ne.symm (by assumption)
      unfold chi
      rcases h_out with hlt | hgt
      · have : ξ < 0 ∧ ξ < v := by simpa [lt_min_iff] using hlt
        have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v) := fun ⟨h, _⟩ => by linarith
        have b1 : ¬ (v ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
        simp [a1, b1]
      · have : 0 < ξ ∧ v < ξ := by simpa [max_lt_iff] using hgt
        have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v) := fun ⟨_, h⟩ => by linarith
        have b1 : ¬ (v ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
        simp [a1, b1]
  have hae : (fun ξ : ℝ => (chi ξ v) ^ 2) =ᵐ[volume]
      (Set.Ioo (min 0 v) (max 0 v)).indicator (fun _ => (1 : ℝ)) := by
    have hnull : volume ({0, v} : Set ℝ) = 0 :=
      (Set.toFinite ({0, v} : Set ℝ)).measure_zero volume
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ξ hξ => ?_) hnull
    by_contra hnot
    exact hξ (h_eq ξ hnot)
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_one_eq_measureReal,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max : min 0 v ≤ max 0 v))]
  rcases le_total 0 v with hv | hv
  · simp [min_eq_left hv, max_eq_right hv, abs_of_nonneg hv]
  · simp [min_eq_right hv, max_eq_left hv, abs_of_nonpos hv]

private lemma integrable_chi_sq (v : ℝ) : Integrable (fun ξ : ℝ => (chi ξ v) ^ 2) volume := by
  have hae : (fun ξ : ℝ => (chi ξ v) ^ 2) =ᵐ[volume]
      (Set.Ioo (min 0 v) (max 0 v)).indicator (fun _ => (1 : ℝ)) := by
    have h_eq : ∀ ξ ∉ ({0, v} : Set ℝ), (chi ξ v) ^ 2 =
        (Set.Ioo (min 0 v) (max 0 v)).indicator (fun _ => (1 : ℝ)) ξ := by
      intro ξ hξ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hξ
      rcases hξ with ⟨h0, hv⟩
      by_cases hI : ξ ∈ Set.Ioo (min 0 v) (max 0 v)
      · rw [Set.indicator_of_mem hI]
        rw [Set.mem_Ioo, min_lt_iff, lt_max_iff] at hI
        unfold chi
        rcases hI with ⟨h_or1, h_or2⟩
        rcases lt_trichotomy ξ 0 with hξ0 | rfl | hξ0
        · have hv_lt : v < ξ := by
            rcases h_or1 with h | h
            · exact absurd h (not_lt.mpr hξ0.le)
            · exact h
          have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v) := fun ⟨h, _⟩ => by linarith
          have b1 : v ≤ ξ ∧ ξ ≤ 0 := ⟨hv_lt.le, hξ0.le⟩
          simp [a1, b1]
        · exact absurd rfl h0
        · have hξ_lt : ξ < v := by
            rcases h_or2 with h | h
            · exact absurd h (not_lt.mpr hξ0.le)
            · exact h
          simp [show 0 ≤ ξ ∧ ξ ≤ v from ⟨hξ0.le, hξ_lt.le⟩]
      · rw [Set.indicator_of_notMem hI]
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hI
        have h_out : ξ < min 0 v ∨ max 0 v < ξ := by
          rcases hI with hle | hge
          · left; refine lt_of_le_of_ne hle ?_
            rcases min_cases 0 v with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> assumption
          · right; refine lt_of_le_of_ne hge ?_
            rcases max_cases 0 v with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> exact Ne.symm (by assumption)
        unfold chi
        rcases h_out with hlt | hgt
        · have : ξ < 0 ∧ ξ < v := by simpa [lt_min_iff] using hlt
          have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v) := fun ⟨h, _⟩ => by linarith
          have b1 : ¬ (v ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
          simp [a1, b1]
        · have : 0 < ξ ∧ v < ξ := by simpa [max_lt_iff] using hgt
          have a1 : ¬ (0 ≤ ξ ∧ ξ ≤ v) := fun ⟨_, h⟩ => by linarith
          have b1 : ¬ (v ≤ ξ ∧ ξ ≤ 0) := fun ⟨_, h⟩ => by linarith
          simp [a1, b1]
    have hnull : volume ({0, v} : Set ℝ) = 0 :=
      (Set.toFinite ({0, v} : Set ℝ)).measure_zero volume
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ξ hξ => ?_) hnull
    by_contra hnot
    exact hξ (h_eq ξ hnot)
  refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).congr hae.symm
  exact integrableOn_const (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_89801.main := by
  intro d u A hu_loc _hA_loc _hpde ρ hρ_props hρ_supp K hK_comp hK_sub
  by_cases hK_empty : K = ∅
  · subst hK_empty
    simp
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨zmin, hzmin_mem, hzmin_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_fst.continuousOn
  have hm_pos : 0 < zmin.1 := hK_sub hzmin_mem
  let r₀ : ℝ := zmin.1 / 2
  have hr₀_pos : 0 < r₀ := half_pos hm_pos
  let K' : Set (SpaceTime d) :=
    (fun p : SpaceTime d × SpaceTime d => p.1 - p.2) '' (K ×ˢ Metric.closedBall 0 r₀)
  have hK'_comp : IsCompact K' :=
    (hK_comp.prod (isCompact_closedBall 0 r₀)).image (continuous_fst.sub continuous_snd)
  have hK'_sub : K' ⊆ future d := by
    rintro z' ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    change 0 < (z - w).1
    have hw_norm : |w.1| ≤ r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact (norm_fst_le w).trans hw
    have hz_ge : zmin.1 ≤ z.1 := hzmin_min hz
    have hw1 : w.1 ≤ r₀ := (le_abs_self w.1).trans hw_norm
    change 0 < z.1 - w.1
    dsimp only [r₀] at hw1
    linarith
  have hK_sub_K' : K ⊆ K' := fun z hz =>
    ⟨(z, 0), ⟨hz, Metric.mem_closedBall_self hr₀_pos.le⟩, sub_zero z⟩
  have hsub_mem_K' : ∀ z ∈ K, ∀ w ∈ Metric.ball (0 : SpaceTime d) r₀, z - w ∈ K' :=
    fun z hz w hw => ⟨(z, w), ⟨hz, Metric.ball_subset_closedBall hw⟩, rfl⟩
  let u' : SpaceTime d → ℝ := K'.indicator u
  have hu'_int : Integrable u' volume := by
    rw [integrable_indicator_iff hK'_comp.measurableSet]
    exact hu_loc K' hK'_comp hK'_sub
  let u'' : SpaceTime d → ℝ := hu'_int.1.mk u'
  have hu''_meas : Measurable u'' := hu'_int.1.stronglyMeasurable_mk.measurable
  have hu'_ae : u' =ᵐ[volume] u'' := hu'_int.1.ae_eq_mk
  have hu''_int : Integrable u'' volume := hu'_int.congr hu'_ae
  have hu''_memLp : MemLp u'' 1 volume := memLp_one_iff_integrable.mpr hu''_int
  let gMap : C(SpaceTime d, C(SpaceTime d, SpaceTime d)) :=
    (ContinuousMap.mk (fun p : SpaceTime d × SpaceTime d => p.2 - p.1)
      (continuous_snd.sub continuous_fst)).curry
  have hmp : ∀ w : SpaceTime d, MeasurePreserving (gMap w) volume volume := fun w => by
    rw [Measure.volume_eq_prod]
    have h1 : MeasurePreserving (fun x : ℝ => x - w.1) volume volume :=
      measurePreserving_sub_right volume w.1
    have h2 : MeasurePreserving (fun x : Fin d → ℝ => x - w.2) volume volume :=
      measurePreserving_sub_right volume w.2
    have h_eq : (gMap w : SpaceTime d → SpaceTime d) =
        Prod.map (fun x : ℝ => x - w.1) (fun x : Fin d → ℝ => x - w.2) := by
      ext z <;> rfl
    rw [h_eq]
    exact h1.prod h2
  have h_ae_sub : ∀ᵐ z : SpaceTime d ∂volume, ∀ᵐ w : SpaceTime d ∂volume, u' (z - w) = u'' (z - w) := by
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hu'_ae)
    let P : Set (SpaceTime d × SpaceTime d) := (fun p => p.1 - p.2) ⁻¹' N
    have hP_meas : MeasurableSet P := hN_meas.preimage (continuous_fst.sub continuous_snd).measurable
    have hP_zero : (volume.prod volume) P = 0 := by
      rw [Measure.prod_apply_symm hP_meas]
      calc (∫⁻ w : SpaceTime d, volume {z : SpaceTime d | (z, w) ∈ P})
          = ∫⁻ _ : SpaceTime d, (0 : ℝ≥0∞) := by
              refine lintegral_congr fun w => ?_
              change volume ((gMap w) ⁻¹' N) = 0
              rw [(hmp w).measure_preimage hN_meas.nullMeasurableSet, hN_zero]
        _ = 0 := lintegral_zero
    have hprod : (fun p : SpaceTime d × SpaceTime d => u' (p.1 - p.2)) =ᵐ[volume.prod volume]
        (fun p : SpaceTime d × SpaceTime d => u'' (p.1 - p.2)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun p hp => ?_) hP_zero
      exact hN_sub hp
    exact Measure.ae_ae_of_ae_prod hprod
  have h_trans : Tendsto (fun w : SpaceTime d => ∫⁻ z : SpaceTime d, ‖u'' (z - w) - u'' z‖ₑ)
      (𝓝 0) (𝓝 0) := by
    let f₀ : Lp ℝ 1 volume := hu''_memLp.toLp u''
    have hg_cont : Continuous (fun w : SpaceTime d =>
        Lp.compMeasurePreserving (gMap w) (hmp w) f₀) :=
      Continuous.compMeasurePreservingLp continuous_const gMap.continuous hmp (by simp)
    have hg0 : Lp.compMeasurePreserving (gMap 0) (hmp 0) f₀ = f₀ := by
      ext1
      filter_upwards [Lp.coeFn_compMeasurePreserving f₀ (hmp 0)] with z hz
      rw [hz]
      simp [gMap]
    have htend_norm : Tendsto (fun w : SpaceTime d =>
        ‖Lp.compMeasurePreserving (gMap w) (hmp w) f₀ - f₀‖) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun w : SpaceTime d =>
          Lp.compMeasurePreserving (gMap w) (hmp w) f₀) (𝓝 0) (𝓝 f₀) := by
        simpa [hg0] using hg_cont.tendsto 0
      have h1 : Tendsto (fun w : SpaceTime d =>
          Lp.compMeasurePreserving (gMap w) (hmp w) f₀ - f₀) (𝓝 0) (𝓝 (f₀ - f₀)) :=
        h0.sub tendsto_const_nhds
      simpa [sub_self] using h1.norm
    have htend_ofReal : Tendsto (fun w : SpaceTime d =>
        ENNReal.ofReal ‖Lp.compMeasurePreserving (gMap w) (hmp w) f₀ - f₀‖) (𝓝 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp htend_norm
    refine htend_ofReal.congr' (Eventually.of_forall fun w => ?_)
    have hnorm_eq : ENNReal.ofReal ‖Lp.compMeasurePreserving (gMap w) (hmp w) f₀ - f₀‖ =
        ∫⁻ z : SpaceTime d, ‖(Lp.compMeasurePreserving (gMap w) (hmp w) f₀ - f₀) z‖ₑ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_one_eq_lintegral_enorm]
    rw [hnorm_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (gMap w) (hmp w) f₀) f₀,
      Lp.coeFn_compMeasurePreserving f₀ (hmp w), hu''_memLp.coeFn_toLp,
      (hmp w).quasiMeasurePreserving.ae_eq_comp hu''_memLp.coeFn_toLp] with z hz1 hz2 hz3 hz4
    rw [hz1, Pi.sub_apply, hz2]
    change ‖f₀ (z - w) - f₀ z‖ₑ = ‖u'' (z - w) - u'' z‖ₑ
    change f₀ (z - w) = u'' (z - w) at hz4
    rw [hz4, hz3]
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη_pos
  let η' : ℝ≥0∞ := min η 1
  have hη'_pos : 0 < η' := lt_min hη_pos zero_lt_one
  have hη'_top : η' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right η 1)
  have hη4 : (0 : ℝ≥0∞) < η' / 4 := ENNReal.div_pos hη'_pos.ne' (by simp)
  have h_w_ball : ∀ᶠ w in 𝓝 (0 : SpaceTime d),
      ∫⁻ z : SpaceTime d, ‖u'' (z - w) - u'' z‖ₑ ≤ η' / 4 := by
    have := (ENNReal.tendsto_nhds_zero.mp h_trans) (η' / 4) hη4
    exact this
  rcases Metric.eventually_nhds_iff.mp h_w_ball with ⟨r₁, hr₁_pos, hr₁⟩
  let r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  have h_ev_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ support (ρ ε) ⊆ Metric.ball (0 : SpaceTime d) r :=
    eventually_nhdsWithin_iff.mpr (by
      have h1 := hρ_supp r hr_pos
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with ε hε hε_pos
      exact ⟨hε_pos, hε hε_pos⟩)
  filter_upwards [h_ev_eps] with ε ⟨hε_pos, hε_supp⟩
  obtain ⟨hρ_diff, hρ_supp_comp, hρ_nonneg, hρ_int⟩ := hρ_props ε hε_pos
  have h_rho_meas : Measurable (ρ ε) := hρ_diff.continuous.measurable
  have h_rho_int : Integrable (ρ ε) volume :=
    hρ_diff.continuous.integrable_of_hasCompactSupport hρ_supp_comp
  have h_rho_lint : (∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ) = 1 := by
    have hnn : 0 ≤ᵐ[volume] ρ ε := ae_of_all _ hρ_nonneg
    have h1 := ofReal_integral_eq_lintegral_ofReal h_rho_int hnn
    rw [hρ_int, ENNReal.ofReal_one] at h1
    calc (∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ)
        = ∫⁻ w : SpaceTime d, ENNReal.ofReal (ρ ε w) := by
            refine lintegral_congr_ae (ae_of_all _ fun w => ?_)
            dsimp only
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hρ_nonneg w)]
      _ = 1 := h1.symm
  have h_u_eq_smooth : ∀ z ∈ K, ∀ ξ : ℝ, smoothChi (ρ ε) u z ξ = smoothChi (ρ ε) u' z ξ := by
    intro z hz ξ
    unfold smoothChi
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ support (ρ ε)
    · have hw_ball : w ∈ Metric.ball (0 : SpaceTime d) r₀ :=
        Metric.ball_subset_ball (min_le_left r₀ r₁) (hε_supp hw)
      have hzw : z - w ∈ K' := hsub_mem_K' z hz w hw_ball
      simp [u', Set.indicator_of_mem hzw]
    · have hw0 : ρ ε w = 0 := notMem_support.mp hw
      simp [hw0]
  have h_ae_z : ∀ᵐ z : SpaceTime d ∂volume.restrict K,
      ‖(∫ ξ : ℝ, (smoothChi (ρ ε) u z ξ) ^ 2) - |u z|‖ₑ ≤
      2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖u'' (z - w) - u'' z‖ₑ := by
    have h_ae_sub_K : ∀ᵐ z : SpaceTime d ∂volume.restrict K,
        ∀ᵐ w : SpaceTime d ∂volume, u' (z - w) = u'' (z - w) :=
      ae_restrict_of_ae h_ae_sub
    have hu_ae_K : ∀ᵐ z : SpaceTime d ∂volume.restrict K, u' z = u'' z :=
      ae_restrict_of_ae hu'_ae
    filter_upwards [ae_restrict_mem hK_comp.measurableSet, h_ae_sub_K, hu_ae_K] with z hzK hzw hzu
    have huz : u z = u'' z := by
      rw [← hzu]
      simp [u', Set.indicator_of_mem (hK_sub_K' hzK)]
    have h_sc_eq : ∀ ξ : ℝ, smoothChi (ρ ε) u z ξ = smoothChi (ρ ε) u'' z ξ := by
      intro ξ
      rw [h_u_eq_smooth z hzK ξ]
      unfold smoothChi
      refine integral_congr_ae ?_
      filter_upwards [hzw] with w hw
      rw [hw]
    simp_rw [h_sc_eq]
    rw [huz, ← integral_chi_sq (u'' z)]
    have h_sc_bound : ∀ ξ : ℝ, |smoothChi (ρ ε) u'' z ξ| ≤ 1 := by
      intro ξ
      unfold smoothChi
      have h_int_w : Integrable (fun w => ρ ε w * chi ξ (u'' (z - w))) volume := by
        have h_meas_w : AEStronglyMeasurable (fun w => ρ ε w * chi ξ (u'' (z - w))) volume := by
          refine h_rho_meas.aestronglyMeasurable.mul ?_
          exact (measurable_chi.comp (measurable_const.prodMk
            (hu''_meas.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable
        refine h_rho_int.mono h_meas_w (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hρ_nonneg w)]
        exact mul_le_of_le_one_right (hρ_nonneg w) (abs_chi_le_one ξ _)
      calc |∫ w, ρ ε w * chi ξ (u'' (z - w))|
          ≤ ∫ w, |ρ ε w * chi ξ (u'' (z - w))| := abs_integral_le_integral_abs
        _ ≤ ∫ w, ρ ε w := by
            refine integral_mono h_int_w.abs h_rho_int fun w => ?_
            rw [abs_mul, abs_of_nonneg (hρ_nonneg w)]
            exact mul_le_of_le_one_right (hρ_nonneg w) (abs_chi_le_one ξ _)
        _ = 1 := hρ_int
    have h_sc_int : Integrable (fun ξ : ℝ => smoothChi (ρ ε) u'' z ξ) volume := by
      have h_meas_prod : Measurable (fun p : ℝ × SpaceTime d => ρ ε p.2 * chi p.1 (u'' (z - p.2))) := by
        refine (h_rho_meas.comp measurable_snd).mul ?_
        exact measurable_chi.comp (measurable_fst.prodMk
          (hu''_meas.comp (measurable_const.sub measurable_snd)))
      have h_meas_xi : AEStronglyMeasurable (fun ξ : ℝ => smoothChi (ρ ε) u'' z ξ) volume :=
        h_meas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine ⟨h_meas_xi, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have h_le_prod : ∀ ξ : ℝ, ‖smoothChi (ρ ε) u'' z ξ‖ₑ ≤
          ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖chi ξ (u'' (z - w))‖ₑ := by
        intro ξ
        unfold smoothChi
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
        rw [enorm_mul]
      refine (lintegral_mono h_le_prod).trans_lt ?_
      have h_swap : (∫⁻ ξ : ℝ, ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖chi ξ (u'' (z - w))‖ₑ) =
          ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ∫⁻ ξ : ℝ, ‖chi ξ (u'' (z - w))‖ₑ := by
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr_ae (ae_of_all _ fun w => ?_)
          exact lintegral_const_mul _
            (measurable_chi.comp (measurable_id.prodMk measurable_const)).enorm
        · exact ((h_rho_meas.comp measurable_snd).enorm.mul
            (measurable_chi.comp (measurable_fst.prodMk
              (hu''_meas.comp (measurable_const.sub measurable_snd)))).enorm).aemeasurable
      rw [h_swap]
      have h_chi_norm : ∀ w : SpaceTime d, (∫⁻ ξ : ℝ, ‖chi ξ (u'' (z - w))‖ₑ) = ‖u'' (z - w)‖ₑ := by
        intro w
        have h0 : ∀ ξ : ℝ, ξ ≠ 0 → chi ξ 0 = 0 := by
          intro ξ hξ0
          by_cases h1 : 0 ≤ ξ ∧ ξ ≤ 0
          · exact absurd (le_antisymm h1.2 h1.1) hξ0
          · unfold chi; simp [h1]
        have hae0 : (fun ξ : ℝ => ‖chi ξ (u'' (z - w))‖ₑ) =ᵐ[volume]
            fun ξ : ℝ => ‖chi ξ (u'' (z - w)) - chi ξ 0‖ₑ := by
          have hnull : volume ({0} : Set ℝ) = 0 := (Set.finite_singleton 0).measure_zero volume
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun ξ hξ => ?_) hnull
          by_contra hnot
          have hξ0 : ξ ≠ 0 := by simpa using hnot
          exact hξ (by simp [h0 ξ hξ0])
        rw [lintegral_congr_ae hae0]
        simpa using lintegral_chi_sub (u'' (z - w)) 0
      simp_rw [h_chi_norm]
      obtain ⟨M, hM⟩ := hρ_supp_comp.bddAbove_image hρ_diff.continuous.norm.continuousOn
      let C : ℝ≥0∞ := ENNReal.ofReal (max M 0)
      have h_le_M : ∀ w : SpaceTime d, ‖ρ ε w‖ₑ ≤ C := by
        intro w
        by_cases hw : w ∈ tsupport (ρ ε)
        · have hMw : ‖ρ ε w‖ ≤ max M 0 := (hM ⟨w, hw, rfl⟩).trans (le_max_left _ _)
          rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal hMw
        · have hw0 : ρ ε w = 0 := image_eq_zero_of_notMem_tsupport hw
          simp [hw0]
      have h_bound_w : ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖u'' (z - w)‖ₑ ≤
          C * ∫⁻ w : SpaceTime d, ‖u'' (z - w)‖ₑ := by
        have hm_w : Measurable (fun w : SpaceTime d => ‖u'' (z - w)‖ₑ) :=
          (hu''_meas.comp (measurable_const.sub measurable_id)).enorm
        rw [← lintegral_const_mul C hm_w]
        exact lintegral_mono fun w => mul_le_mul_of_nonneg_right (h_le_M w) (by positivity)
      refine h_bound_w.trans_lt (ENNReal.mul_lt_top (by simp [C]) ?_)
      have h_pres : (∫⁻ w : SpaceTime d, ‖u'' (z - w)‖ₑ) = ∫⁻ y : SpaceTime d, ‖u'' y‖ₑ := by
        have hmp_sub : MeasurePreserving (fun w : SpaceTime d => z - w) volume volume := by
          rw [Measure.volume_eq_prod]
          have h1 : MeasurePreserving (fun x : ℝ => z.1 - x) volume volume := by
            have h_eq1 : (fun x : ℝ => z.1 - x) = (fun y => -y) ∘ (fun x => x - z.1) := by
              ext x; dsimp only [Function.comp_apply]; ring
            rw [h_eq1]
            exact (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume z.1)
          have h2 : MeasurePreserving (fun x : Fin d → ℝ => z.2 - x) volume volume := by
            have h_eq2 : (fun x : Fin d → ℝ => z.2 - x) = (fun y => -y) ∘ (fun x => x - z.2) := by
              ext x i; dsimp only [Function.comp_apply]; simp [sub_eq_add_neg, add_comm]
            rw [h_eq2]
            exact (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume z.2)
          have h_eq : (fun w : SpaceTime d => z - w) =
              Prod.map (fun x : ℝ => z.1 - x) (fun x : Fin d → ℝ => z.2 - x) := by
            ext w <;> rfl
          rw [h_eq]
          exact h1.prod h2
        exact hmp_sub.lintegral_comp hu''_meas.enorm
      rw [h_pres]
      exact hu''_int.2
    have h_sc_sq_int : Integrable (fun ξ : ℝ => (smoothChi (ρ ε) u'' z ξ) ^ 2) volume := by
      refine h_sc_int.mono (h_sc_int.1.pow 2) (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (h_sc_bound ξ)
    rw [← integral_sub h_sc_sq_int (integrable_chi_sq (u'' z))]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have h_pw_le : ∀ ξ : ℝ, ‖(smoothChi (ρ ε) u'' z ξ) ^ 2 - (chi ξ (u'' z)) ^ 2‖ₑ ≤
        2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖chi ξ (u'' (z - w)) - chi ξ (u'' z)‖ₑ := by
      intro ξ
      have h_sq_diff : |(smoothChi (ρ ε) u'' z ξ) ^ 2 - (chi ξ (u'' z)) ^ 2| ≤
          2 * |smoothChi (ρ ε) u'' z ξ - chi ξ (u'' z)| := by
        have hsum : |smoothChi (ρ ε) u'' z ξ + chi ξ (u'' z)| ≤ 2 := by
          calc |smoothChi (ρ ε) u'' z ξ + chi ξ (u'' z)|
              ≤ |smoothChi (ρ ε) u'' z ξ| + |chi ξ (u'' z)| := abs_add_le _ _
            _ ≤ 1 + 1 := add_le_add (h_sc_bound ξ) (abs_chi_le_one ξ _)
            _ = 2 := by norm_num
        rw [show (smoothChi (ρ ε) u'' z ξ) ^ 2 - (chi ξ (u'' z)) ^ 2 =
          (smoothChi (ρ ε) u'' z ξ + chi ξ (u'' z)) * (smoothChi (ρ ε) u'' z ξ - chi ξ (u'' z)) by ring]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      have h_diff_int : smoothChi (ρ ε) u'' z ξ - chi ξ (u'' z) =
          ∫ w : SpaceTime d, ρ ε w * (chi ξ (u'' (z - w)) - chi ξ (u'' z)) := by
        unfold smoothChi
        have h_int1 : Integrable (fun w => ρ ε w * chi ξ (u'' (z - w))) volume := by
          refine h_rho_int.mono (h_rho_meas.aestronglyMeasurable.mul
            (measurable_chi.comp (measurable_const.prodMk
              (hu''_meas.comp (measurable_const.sub measurable_id)))).aestronglyMeasurable)
            (ae_of_all _ fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hρ_nonneg w)]
          exact mul_le_of_le_one_right (hρ_nonneg w) (abs_chi_le_one ξ _)
        have h_int2 : Integrable (fun w => ρ ε w * chi ξ (u'' z)) volume :=
          h_rho_int.mul_const _
        have h_eq2 : (∫ w : SpaceTime d, ρ ε w * chi ξ (u'' z)) = chi ξ (u'' z) := by
          rw [integral_mul_const, hρ_int, one_mul]
        calc smoothChi (ρ ε) u'' z ξ - chi ξ (u'' z)
            = (∫ w : SpaceTime d, ρ ε w * chi ξ (u'' (z - w))) -
                ∫ w : SpaceTime d, ρ ε w * chi ξ (u'' z) := by rw [h_eq2]; rfl
          _ = ∫ w : SpaceTime d, (ρ ε w * chi ξ (u'' (z - w)) - ρ ε w * chi ξ (u'' z)) :=
                (integral_sub h_int1 h_int2).symm
          _ = ∫ w : SpaceTime d, ρ ε w * (chi ξ (u'' (z - w)) - chi ξ (u'' z)) :=
                integral_congr_ae (ae_of_all _ fun w => by ring)
      calc ‖(smoothChi (ρ ε) u'' z ξ) ^ 2 - (chi ξ (u'' z)) ^ 2‖ₑ
          ≤ ‖2 * (smoothChi (ρ ε) u'' z ξ - chi ξ (u'' z))‖ₑ := by
              simp only [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              exact ENNReal.ofReal_le_ofReal h_sq_diff
        _ = 2 * ‖smoothChi (ρ ε) u'' z ξ - chi ξ (u'' z)‖ₑ := by
              rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                ENNReal.ofReal_ofNat]
        _ ≤ 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w * (chi ξ (u'' (z - w)) - chi ξ (u'' z))‖ₑ := by
              gcongr
              rw [h_diff_int]
              exact enorm_integral_le_lintegral_enorm _
        _ = 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖chi ξ (u'' (z - w)) - chi ξ (u'' z)‖ₑ := by
              simp_rw [enorm_mul]
    have h_meas_prod_sub : Measurable (fun p : ℝ × SpaceTime d =>
        ‖ρ ε p.2‖ₑ * ‖chi p.1 (u'' (z - p.2)) - chi p.1 (u'' z)‖ₑ) :=
      (h_rho_meas.comp measurable_snd).enorm.mul
        ((measurable_chi.comp (measurable_fst.prodMk
          (hu''_meas.comp (measurable_const.sub measurable_snd)))).sub
          (measurable_chi.comp (measurable_fst.prodMk
            (hu''_meas.comp measurable_const)))).enorm
    calc (∫⁻ ξ : ℝ, ‖(smoothChi (ρ ε) u'' z ξ) ^ 2 - (chi ξ (u'' z)) ^ 2‖ₑ)
        ≤ ∫⁻ ξ : ℝ, 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖chi ξ (u'' (z - w)) - chi ξ (u'' z)‖ₑ :=
            lintegral_mono h_pw_le
      _ = 2 * ∫⁻ ξ : ℝ, ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖chi ξ (u'' (z - w)) - chi ξ (u'' z)‖ₑ := by
            rw [lintegral_const_mul _ h_meas_prod_sub.lintegral_prod_right']
      _ = 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ∫⁻ ξ : ℝ, ‖chi ξ (u'' (z - w)) - chi ξ (u'' z)‖ₑ := by
            congr 1
            rw [lintegral_lintegral_swap]
            · refine lintegral_congr_ae (ae_of_all _ fun w => ?_)
              have h_meas_xi : Measurable (fun ξ : ℝ => ‖chi ξ (u'' (z - w)) - chi ξ (u'' z)‖ₑ) :=
                ((measurable_chi.comp (measurable_id.prodMk measurable_const)).sub
                  (measurable_chi.comp (measurable_id.prodMk measurable_const))).enorm
              exact lintegral_const_mul _ h_meas_xi
            · exact h_meas_prod_sub.aemeasurable
      _ = 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖u'' (z - w) - u'' z‖ₑ := by
            simp_rw [lintegral_chi_sub]
  calc ∫⁻ z in K, ‖(∫ ξ : ℝ, (smoothChi (ρ ε) u z ξ) ^ 2) - |u z|‖ₑ
      ≤ ∫⁻ z in K, 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖u'' (z - w) - u'' z‖ₑ :=
          lintegral_mono_ae h_ae_z
    _ ≤ ∫⁻ z : SpaceTime d, 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖u'' (z - w) - u'' z‖ₑ := by
          exact setLIntegral_le_lintegral K _
    _ = 2 * ∫⁻ z : SpaceTime d, ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ‖u'' (z - w) - u'' z‖ₑ := by
          rw [lintegral_const_mul _ (by fun_prop)]
    _ = 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * ∫⁻ z : SpaceTime d, ‖u'' (z - w) - u'' z‖ₑ := by
          congr 1
          rw [lintegral_lintegral_swap]
          · refine lintegral_congr_ae (ae_of_all _ fun w => ?_)
            exact lintegral_const_mul _ (by fun_prop)
          · exact ((h_rho_meas.comp measurable_snd).enorm.mul
              ((hu''_meas.comp (measurable_fst.sub measurable_snd)).sub
                (hu''_meas.comp measurable_fst)).enorm).aemeasurable
    _ ≤ 2 * ∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ * (η' / 4) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono fun w => ?_) (by positivity)
          by_cases hw : w ∈ support (ρ ε)
          · have hw_ball : w ∈ Metric.ball (0 : SpaceTime d) r₁ :=
              Metric.ball_subset_ball (min_le_right r₀ r₁) (hε_supp hw)
            exact mul_le_mul_of_nonneg_left (hr₁ hw_ball) (by positivity)
          · have hw0 : ρ ε w = 0 := notMem_support.mp hw
            rw [hw0]; simp
    _ = 2 * ((∫⁻ w : SpaceTime d, ‖ρ ε w‖ₑ) * (η' / 4)) := by
          rw [lintegral_mul_const _ h_rho_meas.enorm]
    _ = 2 * (η' / 4) := by rw [h_rho_lint, one_mul]
    _ ≤ η' := by
          have h2 : (2 : ℝ≥0∞) * (η' / 4) = η' / 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv,
              show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            calc (2 : ℝ≥0∞) * (η' * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹))
                = (η' * (2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) := by ring
              _ = η' * (2 : ℝ≥0∞)⁻¹ := by
                  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
          rw [h2]
          exact ENNReal.half_le_self
    _ ≤ η := min_le_left η 1
