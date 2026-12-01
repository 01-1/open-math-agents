import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Disintegration of a push forward measure

Source: https://mathoverflow.net/questions/343887

Let `μ` and `ν` be two probability measures on `ℝ^d`, and let `T : ℝ^d → ℝ^d` be a measurable map
such that `T_* μ = ν`. Consider the pushforward `γ := (id, T)_* μ` and its disintegration `γ_y`
with respect to `(h, h_* γ)`, as well as the general case `γ := f_* μ` disintegrated with respect
to `(h, h_* γ)`.

We formalize and answer both the general question and the specific question from the edit:
1. For any standard Borel spaces `X, Z, Y`, probability measure `μ` on `X`, measurable `f : X → Z`,
   and measurable `h : Z → Y` (with `γ := f_* μ`):
   - `μ` admits a disintegration `ω` with respect to `h ∘ f`;
   - for every disintegration `ω` of `μ` with respect to `h ∘ f`, the pushforward kernel
     `y ↦ f_* (ω y)` is a disintegration of `γ` with respect to `h`;
   - for every disintegration `γ_•` of `γ` with respect to `h` and every disintegration `ω` of `μ`
     with respect to `h ∘ f`, we have `γ_• y = f_* (ω y)` for `(h_* γ)`-almost every `y`.
2. In the specific case `X = ℝ^d`, `T_* μ = ν`, `γ = (id, T)_* μ`, every disintegration `γ_•` of
   `γ` with respect to `h` satisfies `γ_• y = (id, T)_* (ω y)` for `(h_* γ)`-almost every `y`,
   where `ω` is a disintegration of `μ` with respect to `h ∘ (id, T)` (so `S = T`).
-/

namespace OMA.S_mo_343887

open MeasureTheory ProbabilityTheory

/-- A Markov kernel `κ : Kernel Y X` is a disintegration of a measure `μ` on `X` with respect to
a measurable map `h : X → Y` if `κ` is a Markov kernel, `κ y` is concentrated on `h ⁻¹' {y}` for
`(μ.map h)`-almost every `y`, and `∫⁻ y, κ y A ∂(μ.map h) = μ A` for every measurable set `A`. -/
def IsDisintegration {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (h : X → Y) (κ : Kernel Y X) : Prop :=
  IsMarkovKernel κ ∧
  (∀ᵐ y ∂(μ.map h), κ y (h ⁻¹' {y})ᶜ = 0) ∧
  (∀ A : Set X, MeasurableSet A → ∫⁻ y, κ y A ∂(μ.map h) = μ A)

/-- General and specific characterization of the disintegration of a pushforward measure. -/
theorem main :
    (∀ {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
        [StandardBorelSpace X] [StandardBorelSpace Z] [StandardBorelSpace Y]
        (μ : Measure X) [IsProbabilityMeasure μ]
        (f : X → Z) (hf : Measurable f)
        (h : Z → Y) (hh : Measurable h),
      (∃ ω : Kernel Y X, IsDisintegration μ (h ∘ f) ω) ∧
      (∀ ω : Kernel Y X, IsDisintegration μ (h ∘ f) ω →
        IsDisintegration (μ.map f) h (ω.map f)) ∧
      (∀ (κ : Kernel Y Z) (ω : Kernel Y X),
        IsDisintegration (μ.map f) h κ →
        IsDisintegration μ (h ∘ f) ω →
        ∀ᵐ y ∂((μ.map f).map h), κ y = (ω y).map f)) ∧
    (∀ (d : ℕ) {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
        (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (T : (Fin d → ℝ) → (Fin d → ℝ)) (hT : Measurable T) (_hTμ : μ.map T = ν)
        (h : (Fin d → ℝ) × (Fin d → ℝ) → Y) (hh : Measurable h)
        (κ : Kernel Y ((Fin d → ℝ) × (Fin d → ℝ))),
      let γ := μ.map (fun x => (x, T x))
      IsDisintegration γ h κ →
      ∃ ω : Kernel Y (Fin d → ℝ),
        IsDisintegration μ (fun x => h (x, T x)) ω ∧
        ∀ᵐ y ∂(γ.map h), κ y = (ω y).map (fun x => (x, T x))) := by
  sorry

end OMA.S_mo_343887
