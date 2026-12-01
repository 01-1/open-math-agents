import Mathlib

/-!
# Bergman Projection Identity with Involutive Ball Automorphisms and Berezin Transform

Source: https://mathoverflow.net/questions/472830
Answer: https://mathoverflow.net/a/473110
Problem on MathOverflow (CC BY-SA 4.0).

Let `Ω = 𝔹_n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` be the open unit
ball in `ℂ^n`, endowed with normalized volume probability measure `ν`, and let
`L²_a(Ω) ⊆ L²(Ω, ν)` be the Bergman space of holomorphic `L²`-functions on `Ω`.
Let `P : L²(Ω, ν) → L²(Ω, ν)` be the Bergman orthogonal projection onto `L²_a(Ω)`.

For any involutive holomorphic automorphism `φ_λ` of `Ω` (`φ_λ(λ) = 0` and
`φ_λ ∘ φ_λ = id` on `Ω`) and any `f` with `f ∘ φ_λ ∈ L^∞(Ω, ν)`, the Berezin
transform satisfies `f̃(λ) = ∫ z, f (φ_λ z) ∂ν`. We formalize both:
1. Existence and uniqueness of the Bergman orthogonal projection `P` onto `L²_a(Ω)`.
2. For this projection `P`, the exact `L²`-identity
   `P (f ∘ φ_λ) - f̃(λ) • 1 = P (f ∘ φ_λ - conj (P (conj f ∘ φ_λ)))`
   and hence the `L^p`-norm identity
   `‖P (f ∘ φ_λ) - f̃(λ)‖_p = ‖P (f ∘ φ_λ - conj (P (conj f ∘ φ_λ)))‖_p`
   for every `p ∈ [0, ∞]`.
-/

open MeasureTheory

namespace OMA.S_mo_472830

/-- The open unit ball `𝔹_n` in `ℂ^n`. -/
def unitBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  Metric.ball 0 1

/-- Normalized volume probability measure on `𝔹_n`. -/
noncomputable def ballMeasure (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (volume (unitBall n))⁻¹ • volume.restrict (unitBall n)

/-- The Bergman space `L²_a(𝔹_n)` as a `ℂ`-submodule of `L²(𝔹_n, ν)`: classes
admitting a representative holomorphic on `𝔹_n`. -/
def bergmanSubspace (n : ℕ) : Submodule ℂ (Lp ℂ 2 (ballMeasure n)) where
  carrier := {g | ∃ F : EuclideanSpace ℂ (Fin n) → ℂ,
    DifferentiableOn ℂ F (unitBall n) ∧ g =ᵐ[ballMeasure n] F}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 (ballMeasure n)⟩
  add_mem' := by
    rintro g₁ g₂ ⟨F₁, hF₁, hg₁⟩ ⟨F₂, hF₂, hg₂⟩
    refine ⟨fun z => F₁ z + F₂ z, hF₁.add hF₂, ?_⟩
    filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with z hadd h1 h2
    simp only [Pi.add_apply] at hadd
    rw [hadd, h1, h2]
  smul_mem' := by
    rintro c g ⟨F, hF, hg⟩
    refine ⟨fun z => c * F z, hF.const_mul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c g, hg] with z hsmul h1
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, h1]

/-- Predicate characterizing the Bergman orthogonal projection `P` onto `L²_a(𝔹_n)`. -/
def IsBergmanProjection {n : ℕ}
    (P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n)) : Prop :=
  (∀ g, P g ∈ bergmanSubspace n) ∧
  (∀ g, ∀ u ∈ bergmanSubspace n, @inner ℂ _ _ u (g - P g) = 0)

/-- Pointwise complex conjugation on `L²(𝔹_n, ν)`. -/
noncomputable def conjLp {n : ℕ} (g : Lp ℂ 2 (ballMeasure n)) : Lp ℂ 2 (ballMeasure n) :=
  (MemLp.mono' (Lp.memLp g).norm
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun z => by simp)).toLp (fun z => starRingEnd ℂ (g z))

/-- Constant function `c` viewed as an element of `L²(𝔹_n, ν)`. -/
noncomputable def constLp (n : ℕ) (c : ℂ) : Lp ℂ 2 (ballMeasure n) :=
  letI : IsFiniteMeasure (ballMeasure n) :=
    ⟨by
      simp only [ballMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top⟩
  (memLp_const c).toLp (fun _ => c)

/-- An involutive holomorphic automorphism `φ` of `𝔹_n` sending `a` to `0`. -/
def IsBallInvolution {n : ℕ} (a : EuclideanSpace ℂ (Fin n))
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  DifferentiableOn ℂ φ (unitBall n) ∧
  Set.MapsTo φ (unitBall n) (unitBall n) ∧
  φ a = 0 ∧
  ∀ z ∈ unitBall n, φ (φ z) = z

theorem main :
    ∀ (n : ℕ), 0 < n →
      (∃! P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n),
        IsBergmanProjection P) ∧
      (∀ (P : Lp ℂ 2 (ballMeasure n) →L[ℂ] Lp ℂ 2 (ballMeasure n)),
        IsBergmanProjection P →
        ∀ (a : EuclideanSpace ℂ (Fin n))
          (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)),
          a ∈ unitBall n → IsBallInvolution a φ →
          ∀ (f : EuclideanSpace ℂ (Fin n) → ℂ)
            (hf : MemLp (f ∘ φ) ⊤ (ballMeasure n)),
            letI : IsFiniteMeasure (ballMeasure n) :=
              ⟨by
                simp only [ballMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
                exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top⟩
            let g : Lp ℂ 2 (ballMeasure n) :=
              (hf.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).toLp (f ∘ φ)
            let berezin : ℂ := ∫ z, f (φ z) ∂(ballMeasure n)
            P g - constLp n berezin = P (g - conjLp (P (conjLp g))) ∧
            ∀ p : ENNReal,
              eLpNorm (fun z => P g z - berezin) p (ballMeasure n) =
                eLpNorm (P (g - conjLp (P (conjLp g)))) p (ballMeasure n)) := by
  sorry

end OMA.S_mo_472830
