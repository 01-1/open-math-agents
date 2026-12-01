import Mathlib

/-!
# Fenchel-Moreau biconjugation for convex lower semicontinuous functionals on finite signed measures

Source: https://mathoverflow.net/questions/314024

Question (MathOverflow 314024, 2018, titled `Legendre transform on signed measure space`).
Let `X` be an open set in `R^n` and `M(X)` the space of finite signed measures defined on `X`.
`L(p)` is a lower-semicontinuous convex functional defined on `M(X)`. (1) What is the dual space of
`M(X)`? (2) Suppose `E*` is the dual space of `M(X)`; is the identity
`L(p) = sup_{f in E*} <f, p> - L*(f)` true, where `L*(f) = sup_{p in M(X)} <p, f> - L(p)` is the
Legendre transform of `L`?

`main` is the affirmative form of part (2), the only precise yes/no claim of the post: for every `n`,
every open `X ⊆ R^n`, every convex lower semicontinuous `L : M(X) → (-∞, +∞]` and every finite signed
measure `p` on `X`, `L(p)` equals the supremum over the dual space `E*` of `M(X)` of `<f, p> - L*(f)`.
Part (1) asks for a description of the dual space and is not a claim; it is not formalized. Its
content enters the statement only through the definition of `E*` below.

Conventions and reading choices.
* `R^n` is `EuclideanSpace ℝ (Fin n)`, with `n : ℕ` arbitrary (no restriction such as `n ≥ 1`). `X` is
  an open subset, regarded as a type with its Borel σ-algebra (the subtype measurable space), and
  `M(X)` is Mathlib's `SignedMeasure X`: real-valued countably additive set functions on the
  measurable sets of `X`, that is, finite signed measures.
* The norm on `M(X)` is the total variation norm `‖p‖ = |p|(X) = p⁺(X) + p⁻(X)`, computed from
  Mathlib's `SignedMeasure.totalVariation` (Hahn-Jordan decomposition). With it `M(X)` is the usual
  Banach space of finite signed measures. Its topology is the one meant by `lower semicontinuous`
  and by `dual space`; no other topology is used (see the next two items).
* `E*` is the dual space of this normed space: the real linear functionals `f : M(X) → ℝ` that are
  bounded, `|f(p)| ≤ C ‖p‖` for some `C` (equivalently, continuous). The pairing is `<f, p> = f p`.
  Nothing is assumed about how `E*` can be described (for instance as `C_0(X)**`); the claim is about
  the full dual space.
* `L` takes values in the extended reals `EReal`, and `L p ≠ ⊥` for all `p`: `L` is a functional
  with values in `(-∞, +∞]`, the usual convention in convex analysis for functionals that may take the
  value `+∞`. Real-valued functionals and `L ≡ +∞` are included; `L` is not assumed proper. The value
  `-∞` is excluded because the identity is false for it for a trivial reason: `L(0) = -∞` and
  `L = +∞` elsewhere is convex and lower semicontinuous, but then `L*` is `+∞` and the right-hand
  side is `-∞` everywhere.
* Convex means `L(t p + (1 - t) q) ≤ t L(p) + (1 - t) L(q)` for all `p, q` and `0 < t < 1`. With
  values in `(-∞, +∞]` and `0 < t < 1` no undefined products occur (`t * ⊤ = ⊤`).
* Lower semicontinuous means lower semicontinuous for the total variation norm: for every `p` and
  every real `c < L(p)` there is `δ > 0` with `c < L(q)` whenever `‖q - p‖ < δ`. For convex
  functionals this is the same as weak lower semicontinuity (Mazur), and a functional that is lower
  semicontinuous for a weaker topology (for instance weak-*) is in particular norm lower
  semicontinuous, so the statement covers those readings too.
* `L*(f) = sup_{p in M(X)} (f p - L p)` is taken in `EReal` (`f p` real, `L p ∈ (-∞, +∞]`, so
  `f p - L p ∈ [-∞, +∞)` and `real - ⊤ = ⊥`); it is `-∞` exactly when `L ≡ +∞`. The right-hand side
  `sup_{f in E*} (f p - L*(f))` is also taken in `EReal`, where `real - ⊤ = ⊥` and `real - ⊥ = ⊤`.
-/

namespace OMA.S_mo_314024

open MeasureTheory

section Defs

variable {α : Type*} [MeasurableSpace α]

/-- The total variation norm of a finite signed measure `p`: `‖p‖ = |p|(α) = p⁺(α) + p⁻(α)`,
where `|p|` is Mathlib's `SignedMeasure.totalVariation` (a finite measure). -/
noncomputable def tvNorm (p : SignedMeasure α) : ℝ :=
  (p.totalVariation Set.univ).toReal

/-- A real linear functional on `M(α)` is bounded for the total variation norm, `|f p| ≤ C ‖p‖`
for some constant `C`. The bounded linear functionals form the dual space `E*` of `M(α)`. -/
def IsBoundedLinear (f : SignedMeasure α →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, ∀ p : SignedMeasure α, |f p| ≤ C * tvNorm p

/-- The Legendre transform `L*(f) = sup_{p in M(α)} (<p, f> - L(p))`, with `<p, f> = f p`,
as an element of `EReal`. -/
noncomputable def legendre (L : SignedMeasure α → EReal) (f : SignedMeasure α →ₗ[ℝ] ℝ) : EReal :=
  ⨆ p : SignedMeasure α, ((f p : ℝ) : EReal) - L p

/-- `L : M(α) → (-∞, +∞]` is convex: `L(t p + (1 - t) q) ≤ t L(p) + (1 - t) L(q)` for `0 < t < 1`. -/
def IsConvexFunctional (L : SignedMeasure α → EReal) : Prop :=
  ∀ (p q : SignedMeasure α) (t : ℝ), 0 < t → t < 1 →
    L (t • p + (1 - t) • q) ≤ (t : EReal) * L p + ((1 - t : ℝ) : EReal) * L q

/-- `L` is lower semicontinuous for the total variation norm: for every `p` and every real
`c < L p` there is `δ > 0` such that `c < L q` whenever `‖q - p‖ < δ`. -/
def IsLowerSemicontinuousTV (L : SignedMeasure α → EReal) : Prop :=
  ∀ (p : SignedMeasure α) (c : ℝ), (c : EReal) < L p →
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : SignedMeasure α, tvNorm (q - p) < δ → (c : EReal) < L q

end Defs

/-- For every `n` and every open set `X ⊆ R^n`, every convex, norm lower semicontinuous functional
`L : M(X) → (-∞, +∞]` on the finite signed measures on `X` satisfies, for every `p ∈ M(X)`,
`L(p) = sup_{f in E*} (<f, p> - L*(f))`, where `E*` is the dual space of `M(X)` (bounded linear
functionals for the total variation norm) and `L*` is the Legendre transform of `L`. -/
theorem main :
    ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsOpen X →
      ∀ L : SignedMeasure X → EReal,
        (∀ p, L p ≠ ⊥) → IsConvexFunctional L → IsLowerSemicontinuousTV L →
        ∀ p : SignedMeasure X,
          L p = ⨆ f : {f : SignedMeasure X →ₗ[ℝ] ℝ // IsBoundedLinear f},
            (((f : SignedMeasure X →ₗ[ℝ] ℝ) p : ℝ) : EReal) - legendre L f := by
  sorry

end OMA.S_mo_314024
