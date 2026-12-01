import OMAStatements.S_mo_376513
import Mathlib

open MeasureTheory OMA.S_mo_376513
open scoped ENNReal

private theorem criterion (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ t, charFun μ t ≠ 0) ↔ ∃! f, IsExponent μ f := by
  constructor
  · intro h
    let p := fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})
    let g : C(ℝ, {w : ℂ // w ≠ 0}) := ⟨fun t => ⟨charFun μ t, h t⟩, continuous_charFun.subtype_mk _⟩
    have h0 : p 0 = g 0 := by
      apply Subtype.ext
      simp [p, g, charFun_zero, measureReal_def]
    obtain ⟨F, hF, hu⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 h0
    refine ⟨F, ⟨hF.1, fun t => ?_⟩, ?_⟩
    · exact congrArg Subtype.val (congrFun hF.2 t)
    · intro f hf
      apply hu f
      refine ⟨hf.1, funext fun t => Subtype.ext (hf.2 t)⟩
  · rintro ⟨f, hf, -⟩ t
    rw [← hf.2 t]
    exact Complex.exp_ne_zero _

theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  constructor
  · intro μ hμ
    refine ⟨criterion μ, fun P => ⟨?_, ?_⟩⟩
    · rintro ⟨f, hf, hp⟩
      have hn : ∀ t, charFun μ t ≠ 0 := fun t => hf.2 t ▸ Complex.exp_ne_zero _
      obtain ⟨g, hg, hu⟩ := (criterion μ).mp hn
      refine ⟨hn, fun k hk => ?_⟩
      rwa [hu k hk, ← hu f hf]
    · rintro ⟨hn, hp⟩
      obtain ⟨f, hf, -⟩ := (criterion μ).mp hn
      exact ⟨f, hf, hp f hf⟩
  · let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
    refine ⟨μ, ⟨?_⟩, ?_⟩
    · simpa [μ, Measure.smul_apply, Measure.add_apply, smul_eq_mul] using ENNReal.inv_two_add_inv_two
    · rintro ⟨f, hf⟩
      have hz : charFun μ Real.pi = 0 := by
        rw [charFun_apply, show μ = _ from rfl, integral_smul_measure,
          integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
        simp [Complex.exp_pi_mul_I]
      exact Complex.exp_ne_zero _ ((hf.2 _).trans hz)
