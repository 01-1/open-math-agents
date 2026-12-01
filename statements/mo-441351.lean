import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Existence of disintegrations for improper priors on locally-compact groups

Source: https://mathoverflow.net/questions/441351 (Tom LaGatta, 22 February 2023).

Let `η` be an infinite Haar measure on a locally compact (Hausdorff, second-countable)
topological group `G` with its Borel σ-algebra. Let `Θ` be a measurable space on which `G`
acts measurably, and let `γ : Θ → G` be a measurable map. For each `θ : Θ`, define
`k_γ^θ(g) := γ(g⁻¹ • θ)⁻¹ * g` and its push-forward measure `κ_γ^θ := η.map (k_γ^θ)`.

The question asks whether a disintegration of the infinite measure `η` through `k_γ^θ`
(with respect to the push-forward measure `κ_γ^θ`) always exists, as it does for finite
weighted versions `α η`. Here we formalize that universal existence claim; a disintegration
is a measurable family of measures `ν : G → Measure G` concentrated on the fibers of `k_γ^θ`
such that `η B = ∫⁻ g', ν g' B ∂(η.map (k_γ^θ))` for every measurable set `B`.
-/

namespace OMA.S_mo_441351

open MeasureTheory

/-- The map `k_γ^θ(g) = γ(g⁻¹ • θ)⁻¹ * g` from `G` to `G`. -/
def k {G Θ : Type*} [Group G] [MulAction G Θ] (γ : Θ → G) (θ : Θ) (g : G) : G :=
  (γ (g⁻¹ • θ))⁻¹ * g

/-- The push-forward measure `κ_γ^θ = η ∘ (k_γ^θ)⁻¹` on `G`. -/
noncomputable def κ {G Θ : Type*} [Group G] [MulAction G Θ] [MeasurableSpace G]
    (η : Measure G) (γ : Θ → G) (θ : Θ) : Measure G :=
  η.map (k γ θ)

/-- A disintegration of `η` through a map `f : G → G` with respect to the push-forward
measure `η.map f`: a measurable family of measures `ν : G → Measure G`, concentrated on the
fibers `f⁻¹({g'})` for `(η.map f)`-almost every `g'`, satisfying the disintegration identity
`η B = ∫⁻ g', ν g' B ∂(η.map f)` for every measurable set `B`. -/
def IsDisintegration {G : Type*} [MeasurableSpace G]
    (η : Measure G) (f : G → G) (ν : G → Measure G) : Prop :=
  (∀ B : Set G, MeasurableSet B → Measurable (fun g' => ν g' B)) ∧
  (∀ᵐ g' ∂(η.map f), ν g' (f ⁻¹' {g'})ᶜ = 0) ∧
  (∀ B : Set G, MeasurableSet B → η B = ∫⁻ g', ν g' B ∂(η.map f))

/-- Does a disintegration of an infinite Haar measure `η` on a locally compact group `G`
through `k_γ^θ` (with respect to the push-forward measure `κ_γ^θ`) always exist? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (η : Measure G) [η.IsHaarMeasure],
      η Set.univ = ⊤ →
    ∀ (Θ : Type) [MeasurableSpace Θ] [MulAction G Θ],
      Measurable (fun p : G × Θ => p.1 • p.2) →
    ∀ (γ : Θ → G), Measurable γ →
    ∀ (θ : Θ),
      ∃ ν : G → Measure G, IsDisintegration η (k γ θ) ν := by
  sorry

end OMA.S_mo_441351
