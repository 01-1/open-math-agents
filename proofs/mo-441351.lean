import OMAStatements.S_mo_441351
import Mathlib

open MeasureTheory OMA.S_mo_441351

private lemma not_exists_disintegration
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (η : Measure G) [η.IsHaarMeasure] (hη : η Set.univ = ⊤) :
    ¬ (∃ ν : G → Measure G, IsDisintegration η (k (fun x : G => x⁻¹) (1 : G)) ν) := by
  rintro ⟨ν, hmeas, -, hdis⟩
  have hk : k (fun x : G => x⁻¹) (1 : G) = fun _ : G => (1 : G) := by
    ext g
    simp [k]
  rw [hk] at hdis
  have hmap : η.map (fun _ : G => (1 : G)) = (⊤ : ENNReal) • Measure.dirac (1 : G) := by
    rw [Measure.map_const, hη]
  obtain ⟨K, hK_compact, hK_mem⟩ := exists_compact_mem_nhds (1 : G)
  have hB_open : IsOpen (interior K) := isOpen_interior
  have hB_meas : MeasurableSet (interior K) := hB_open.measurableSet
  have hB_nonempty : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hK_mem⟩
  have hB_pos : 0 < η (interior K) := hB_open.measure_pos η hB_nonempty
  have hB_lt_top : η (interior K) < ⊤ :=
    (measure_mono interior_subset).trans_lt hK_compact.measure_lt_top
  have h_eq := hdis (interior K) hB_meas
  rw [hmap, lintegral_smul_measure, lintegral_dirac' _ (hmeas (interior K) hB_meas),
    smul_eq_mul] at h_eq
  rcases eq_or_ne (ν 1 (interior K)) 0 with h0 | hne
  · rw [h0, mul_zero] at h_eq
    exact hB_pos.ne' h_eq
  · rw [ENNReal.top_mul hne] at h_eq
    exact hB_lt_top.ne h_eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441351.main) := by
  intro h
  let _ : TopologicalSpace (Multiplicative ℝ) := inferInstanceAs (TopologicalSpace ℝ)
  let _ : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  let _ : LocallyCompactSpace (Multiplicative ℝ) := inferInstanceAs (LocallyCompactSpace ℝ)
  let _ : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  let _ : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)
  let _ : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)
  let _ : ContinuousMul (Multiplicative ℝ) := ⟨by
    change Continuous (fun p : ℝ × ℝ => p.1 + p.2)
    exact continuous_add⟩
  let _ : ContinuousInv (Multiplicative ℝ) := ⟨by
    change Continuous (fun x : ℝ => -x)
    exact continuous_neg⟩
  let _ : IsTopologicalGroup (Multiplicative ℝ) := {}
  let η : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have _ : η.IsMulLeftInvariant := ⟨fun g => by
    change Measure.map (fun x : ℝ => Multiplicative.toAdd g + x) (volume : Measure ℝ) = volume
    exact MeasureTheory.map_add_left_eq_self volume (Multiplicative.toAdd g)⟩
  have _ : η.IsOpenPosMeasure := inferInstanceAs ((volume : Measure ℝ).IsOpenPosMeasure)
  have _ : IsFiniteMeasureOnCompacts η := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
  have _ : η.Regular := inferInstanceAs ((volume : Measure ℝ).Regular)
  have _ : η.IsHaarMeasure := {}
  have hη : η Set.univ = ⊤ := Real.volume_univ
  have hact : Measurable (fun p : Multiplicative ℝ × Multiplicative ℝ => p.1 • p.2) :=
    continuous_mul.measurable
  have hγ : Measurable (fun x : Multiplicative ℝ => x⁻¹) := continuous_inv.measurable
  exact not_exists_disintegration η hη (h (Multiplicative ℝ) η hη (Multiplicative ℝ) hact _ hγ 1)
