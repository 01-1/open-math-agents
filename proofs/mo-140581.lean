import OMAStatements.S_mo_140581
import Mathlib
open OMA.S_mo_140581 Set MeasureTheory

private abbrev seg : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
private noncomputable def coords : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod Complex.reCLM
private theorem smoothSeg : SmoothHypersurface seg := by
  refine ⟨isCompact_Icc.image Complex.continuous_ofReal, fun x _ => ⟨univ, coords, isOpen_univ, mem_univ _, coords.contDiff.contDiffOn, ?_, ?_⟩⟩
  · rw [coords.hasFDerivAt.fderiv]
    intro p
    exact ⟨⟨p.2,p.1⟩, rfl⟩
  · intro z _
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨rfl,ht⟩
    · rintro ⟨h,hi⟩
      exact ⟨z.re, hi, Complex.ext rfl h.symm⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140581.main) := by
  intro H
  have ha := H ℂ (by simp [Complex.finrank_real_complex]) seg seg smoothSeg smoothSeg
  let L : Set ℂ := {z | z.im = 0}
  have hm : MeasurableSet L := (isClosed_singleton.preimage Complex.continuous_im).measurableSet
  have hn : (volume : Measure ℂ) L = 0 := by
    change volume (LinearMap.ker Complex.imCLM.toLinearMap : Set ℂ) = 0
    apply Measure.addHaar_submodule
    intro h
    have hi : Complex.I ∈ LinearMap.ker Complex.imCLM.toLinearMap := by rw [h]; trivial
    change Complex.I.im = 0 at hi
    norm_num at hi
  have hs : MeasurableSet seg := smoothSeg.1.measurableSet
  have hv : Measure.hausdorffMeasure ((Module.finrank ℝ ℂ : ℝ) - 1) seg = 1 := by
    rw [Complex.finrank_real_complex]
    norm_num only [Nat.cast_ofNat, show (2:ℝ) - 1 = 1 by norm_num]
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num)), hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  have hv' : surface seg seg = 1 := by rw [surface, Measure.restrict_apply hs, inter_self, hv]
  let : IsFiniteMeasure (surface seg) := ⟨by rw [surface, Measure.restrict_apply_univ, hv]; simp⟩
  have hz := ha hn
  rw [Measure.map_apply measurable_add hm] at hz
  have hsub : seg ×ˢ seg ⊆ (fun p : ℂ × ℂ => p.1 + p.2) ⁻¹' L := by
    rintro ⟨a,b⟩ ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩⟩
    simp [L]
  have hle := measure_mono (μ := (surface seg).prod (surface seg)) hsub
  rw [Measure.prod_prod, hv', hz] at hle
  norm_num at hle
