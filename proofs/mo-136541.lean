import OMAStatements.S_mo_136541
import Mathlib

open OMA.S_mo_136541 MeasureTheory Set
open scoped ENNReal NNReal

namespace HarmonicMeasures

lemma proportional {T : Type} [MeasurableSpace T] (μ ν : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : T → ℝ, Integrable f ν → (∫ x, f x ∂ν) = 0 → (∫ x, f x ∂μ) = 0) :
    ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν := by
  by_cases hz : ν univ = 0
  · have hμ := h (fun _ => 1) (integrable_const _) (by simp [Measure.real, hz])
    have hmass : μ univ = 0 := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by simp)).mp
      simpa [Measure.real] using hμ
    exact ⟨0, by simp [Measure.measure_univ_eq_zero.mp hmass]⟩
  · have hν : (ν univ).toReal ≠ 0 :=
      (ENNReal.toReal_pos hz (measure_ne_top ν _)).ne'
    let c : ℝ≥0 := ⟨(μ univ).toReal / (ν univ).toReal,
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩
    refine ⟨c, ?_⟩
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top ν _))).mp
    rw [ENNReal.toReal_mul]
    change (μ A).toReal = (μ univ).toReal / (ν univ).toReal * (ν A).toReal
    let d := (ν A).toReal / (ν univ).toReal
    let g : T → ℝ := fun x => A.indicator (fun _ => 1) x - d
    have formula (ρ : Measure T) [IsFiniteMeasure ρ] :
        Integrable g ρ ∧ (∫ x, g x ∂ρ) = (ρ A).toReal - (ρ univ).toReal * d := by
      have hi : Integrable (A.indicator (fun _ => (1 : ℝ))) ρ :=
        (integrable_const _).indicator hA
      have hd : Integrable (fun _ : T => d) ρ := integrable_const _
      exact ⟨hi.sub hd, by
        simp [g, integral_sub hi hd, integral_indicator_const (1 : ℝ) hA, Measure.real, smul_eq_mul]⟩
    have hzero : (∫ x, g x ∂ν) = 0 := by
      rw [(formula ν).2]
      dsimp [d]
      field_simp
      <;> ring
    have hμ := h g (formula ν).1 hzero
    rw [(formula μ).2] at hμ
    rw [sub_eq_zero.mp hμ]
    dsimp [d]
    ring

lemma centered {T : Type} (p : PMF T) (t : T) (f : T → ℝ) :
    letI : MeasurableSpace T := ⊤
    locallyHarmonic p t f ↔
      IntegrableOn (fun x => f x - f t) ({t}ᶜ : Set T) p.toMeasure ∧
      (∫ x in ({t}ᶜ : Set T), (f x - f t) ∂p.toMeasure) = 0 := by
  classical
  letI : MeasurableSpace T := ⊤
  let U : Set T := {t}ᶜ
  have hU : MeasurableSet U := by trivial
  let g : T → ℝ := fun x => f x - f t
  have he : U.indicator g = g := by
    funext x
    by_cases hx : x = t
    · subst x
      simp [U, g]
    · simp [U, g, hx]
  have hic : Integrable (fun _ : T => f t) p.toMeasure := integrable_const _
  have hic' : (∫ _ : T, f t ∂p.toMeasure) = f t := by simp
  change (Integrable f p.toMeasure ∧ (∫ x, f x ∂p.toMeasure) = f t) ↔
    IntegrableOn g U p.toMeasure ∧ (∫ x in U, g x ∂p.toMeasure) = 0
  rw [← integrable_indicator_iff hU, ← integral_indicator hU, he]
  constructor
  · rintro ⟨hi, hv⟩
    exact ⟨hi.sub hic, by simp only [g, integral_sub hi hic, hic', hv, sub_self]⟩
  · rintro ⟨hi, hv⟩
    have hf : Integrable f p.toMeasure := by
      exact (hi.add hic).congr (Filter.Eventually.of_forall fun x => by
        change f x - f t + f t = f x
        ring)
    rw [show (∫ x, g x ∂p.toMeasure) = (∫ x, f x ∂p.toMeasure) - f t from
      (integral_sub hf hic).trans (by rw [hic'])] at hv
    exact ⟨hf, sub_eq_zero.mp hv⟩

lemma single {T : Type} (p q : PMF T) (t : T) :
    (∀ f, locallyHarmonic q t f → locallyHarmonic p t f) ↔ proportionalAway p q t := by
  classical
  letI : MeasurableSpace T := ⊤
  let U : Set T := {t}ᶜ
  let μ := p.toMeasure.restrict U
  let ν := q.toMeasure.restrict U
  have hU : MeasurableSet U := by trivial
  change (∀ f, locallyHarmonic q t f → locallyHarmonic p t f) ↔
    ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν
  constructor
  · intro h
    apply proportional μ ν
    intro g hg hnil
    let f := U.indicator g
    have hft : f t = 0 := by simp [f, U]
    have hν : f =ᵐ[ν] g := indicator_ae_eq_restrict hU
    have hμ : f =ᵐ[μ] g := indicator_ae_eq_restrict hU
    have hq : locallyHarmonic q t f := (centered q t f).mpr (by
      change Integrable (fun x => f x - f t) ν ∧ _ = 0
      simp only [hft, sub_zero]
      exact ⟨hg.congr hν.symm, (integral_congr_ae hν).trans hnil⟩)
    have hp := ((centered p t f).mp (h f hq)).2
    change (∫ x, (f x - f t) ∂μ) = 0 at hp
    simpa only [hft, sub_zero, integral_congr_ae hμ] using hp
  · rintro ⟨c, hc⟩ f hf
    have ⟨hi, hv⟩ := (centered q t f).mp hf
    apply (centered p t f).mpr
    change Integrable (fun x => f x - f t) μ ∧ (∫ x, (f x - f t) ∂μ) = 0
    change Integrable (fun x => f x - f t) ν at hi
    change (∫ x, (f x - f t) ∂ν) = 0 at hv
    rw [hc]
    exact ⟨hi.smul_measure (by simp), by rw [integral_smul_measure, hv, smul_zero]⟩

lemma push {S T : Type} (p : PMF S) (s : S) (φ : S → T) (f : T → ℝ) :
    locallyHarmonic (p.map φ) (φ s) f ↔ locallyHarmonic p s (f ∘ φ) := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace T := ⊤
  have hφ : Measurable φ := by intro A hA; trivial
  have hf : Measurable f := by intro A hA; trivial
  change (Integrable f (p.map φ).toMeasure ∧
    (∫ x, f x ∂(p.map φ).toMeasure) = f (φ s)) ↔
    Integrable (f ∘ φ) p.toMeasure ∧ (∫ x, f (φ x) ∂p.toMeasure) = f (φ s)
  rw [← PMF.toMeasure_map φ p hφ, integrable_map_measure
    hf.stronglyMeasurable.aestronglyMeasurable hφ.aemeasurable,
    integral_map hφ.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]

end HarmonicMeasures

theorem OMA.solution : type_of% @OMA.S_mo_136541.main := by
  open HarmonicMeasures in
  intro S T P Q φ
  constructor
  · intro h s
    exact (single ((P s).map φ) (Q (φ s)) (φ s)).mp
      (fun f hf => (push (P s) s φ f).mpr (h s f hf))
  · intro h s f hf
    exact (push (P s) s φ f).mp
      ((single ((P s).map φ) (Q (φ s)) (φ s)).mpr (h s) f hf)