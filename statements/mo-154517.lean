import Mathlib

/-!
# Population dynamics for fish arriving via a Poisson process with general lifetime law

Source: https://mathoverflow.net/questions/154517 (MS26, 14 January 2014; CC BY-SA 3.0)

Non-reproducing fish arrive in a pond according to a rate-`λ` Poisson process and survive for
i.i.d. lifetimes with survival function `Ḡ(s) = P(L > s)` (possibly bimodal, e.g. under infant
mortality), starting from `N` initial fish. The question asks what summary statistics of `G`
(mean, median, or the full distribution) determine the equilibrium versus transient population
dynamics.

This models the classical `M/G/∞` queue. We formalize the complete answer across five parts:

1. **Exact `M/G/∞` transient law, Poisson thinning/convolution, and equilibrium insensitivity
   (`MGIInsensitivityAndTransientLaw`):**
   For any continuous integrable survival law `G` on `[0, ∞)` with finite mean
   `μ = ∫₀^∞ Ḡ(s) ds > 0`, the transient arrival mean `m(t) = λ ∫₀^t Ḡ(s) ds` is non-negative,
   monotone non-decreasing, concave on `[0, ∞)`, differentiable on `(0, ∞)` with
   `m'(t) = λ Ḡ(t)`, and converges to `λ μ` with exact tail error
   `λ μ - m(t) = λ ∫_t^∞ Ḡ(s) ds`. We prove exact Poisson normalization, convolution, and
   thinning, establishing total-variation convergence
   `TV(Poisson(m(t)), Poisson(λ μ)) ≤ 1 - exp(-λ ∫_t^∞ Ḡ(s) ds) ≤ λ ∫_t^∞ Ḡ(s) ds → 0`,
   hence **exact insensitivity**: equilibrium depends *only* on the mean `μ`, not on the median,
   variance, or bimodality of `G`.

2. **Exact transient dynamics from `N` initial fish and equilibrium residual-life stationarity
   (`TransientDynamicsAndStationarity`):**
   Starting from `N` initial fish with remaining-lifetime survival `H̄`, the transient population
   law `Binom(N, H̄(t)) * Poisson(m(t))` is a normalized PMF with exact expectation
   `E(t) = N H̄(t) + m(t)` and derivative `E'(t) = N H̄'(t) + λ Ḡ(t)`. Defining the equilibrium
   residual-life survival function `Ḡ_e(t) = (1/μ) ∫_t^∞ Ḡ(s) ds`, starting from
   `Poisson(λ μ)` initial fish with remaining lifetimes `Ḡ_e` yields an identically stationary
   `Poisson(λ μ)` population for all `t ≥ 0`.

3. **Exact uniqueness / necessity of the full survival function for transient dynamics
   (`TransientUniqueness`):**
   For `λ > 0`, `m₁(t) = m₂(t)` for all `t ≥ 0` if and only if `Ḡ₁(t) = Ḡ₂(t)` for all `t ≥ 0`.
   Thus no finite summary statistic (neither mean nor median) determines the transient trajectory.

4. **Explicit bimodal infant-mortality counterexamples (`BimodalInfantMortalityCounterexamples`):**
   - There exist smooth survival laws `G₁, G₂` with the **same mean (`1`) and the same median
     (`log 2`)**, yet strictly different transient means `m₁(t) ≠ m₂(t)` and opposite population
     behavior starting from `N = λ μ` newborn fish (`E₁(t) = N` identically whereas `E₂` has
     strictly negative initial drift and drops below `N`), together with a same-mean Erlang-2 law
     `G₃` having strictly positive initial drift `N` and `E₃(t) > N` for all `t > 0`.
   - For the explicit bimodal two-exponential infant-mortality law
     `Ḡ(t) = (6/11) exp(-6 t) + (5/11) exp(-t/2)` (mean `1`), starting from `N = λ` newborn fish,
     `E(0) = N`, `E(t) < N` for all `t > 0`, `E` is non-monotone (strictly dips and then strictly
     recovers), and `E(t) → N` as `t → ∞`.

5. **Quantitative convergence-rate bounds (`QuantitativeConvergenceRates`):**
   When the second moment `M₂ = 2 ∫₀^∞ s Ḡ(s) ds` is finite, both the mean error and the total
   variation distance satisfy the `O(1/t)` bound `≤ λ (∫₀^∞ s Ḡ(s) ds) / t`. For pure exponential
   and two-exponential mixture laws, we prove the exact exponential tail formulas and the sharp
   rate bound governed by the slowest component `min a b`.
-/

namespace OMA.S_mo_154517

/-- A continuous, integrable survival function `Ḡ(t) = P(L > t)` on `[0, ∞)` representing a
non-negative lifetime distribution with finite mean. -/
structure SurvivalLaw where
  surv : ℝ → ℝ
  surv_zero : surv 0 = 1
  nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ surv t
  le_one : ∀ t : ℝ, 0 ≤ t → surv t ≤ 1
  antitone : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → surv t ≤ surv s
  continuousOn : ContinuousOn surv (Set.Ici 0)
  integrableOn : MeasureTheory.IntegrableOn surv (Set.Ioi 0)

/-- Mean lifetime `μ = ∫₀^∞ Ḡ(s) ds`. -/
noncomputable def mean (G : SurvivalLaw) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), G.surv s

/-- Transient Poisson arrival mean `m(t) = λ ∫₀^t Ḡ(s) ds`. -/
noncomputable def transientMean (lam : ℝ) (G : SurvivalLaw) (t : ℝ) : ℝ :=
  lam * ∫ s in (0 : ℝ)..t, G.surv s

/-- Tail integral `∫_t^∞ Ḡ(s) ds`. -/
noncomputable def tailIntegral (G : SurvivalLaw) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi t, G.surv s

/-- Poisson probability mass function `e^(-r) r^k / k!`. -/
noncomputable def poissonPMF (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r ^ k / (Nat.factorial k : ℝ)

/-- Binomial probability mass function `C(N, k) p^k (1 - p)^(N - k)`. -/
noncomputable def binomPMF (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Discrete convolution of two sequences on `ℕ`: `(f * g)(k) = ∑_{j=0}^k f(j) g(k - j)`. -/
def pmfConv (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), f j * g (k - j)

/-- Expected transient population starting from `N` initial fish with remaining-lifetime survival
`H` and Poisson arrivals at rate `lam` with lifetime law `G`. -/
noncomputable def expectedPop (N : ℕ) (H G : SurvivalLaw) (lam t : ℝ) : ℝ :=
  (N : ℝ) * H.surv t + transientMean lam G t

/-- Equilibrium residual-life survival function `Ḡ_e(t) = (1 / μ) ∫_t^∞ Ḡ(s) ds`. -/
noncomputable def residualSurv (G : SurvivalLaw) (t : ℝ) : ℝ :=
  tailIntegral G t / mean G

/-- Total variation distance `(1/2) ∑_{k=0}^∞ |p(k) - q(k)|` between discrete distributions on `ℕ`. -/
noncomputable def tvDist (p q : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' k : ℕ, |p k - q k|

/-- Part 1: Exact `M/G/∞` transient mean properties, Poisson thinning/convolution identities,
total-variation convergence, and equilibrium insensitivity. -/
def MGIInsensitivityAndTransientLaw : Prop :=
  (∀ (G : SurvivalLaw) (lam : ℝ), 0 < lam →
      0 < mean G ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ transientMean lam G t) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → transientMean lam G s ≤ transientMean lam G t) ∧
      ConcaveOn ℝ (Set.Ici 0) (transientMean lam G) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (transientMean lam G) (lam * G.surv t) t) ∧
      (∀ t : ℝ, 0 ≤ t → lam * mean G - transientMean lam G t = lam * tailIntegral G t) ∧
      Filter.Tendsto (transientMean lam G) Filter.atTop (nhds (lam * mean G))) ∧
  (∀ r : ℝ, HasSum (poissonPMF r) 1) ∧
  (∀ (r₁ r₂ : ℝ) (k : ℕ),
      pmfConv (poissonPMF r₁) (poissonPMF r₂) k = poissonPMF (r₁ + r₂) k) ∧
  (∀ (Λ p : ℝ) (k : ℕ),
      HasSum (fun n : ℕ => poissonPMF Λ n * binomPMF n p k) (poissonPMF (Λ * p) k)) ∧
  (∀ (G : SurvivalLaw) (lam : ℝ), 0 < lam →
      (∀ t : ℝ, 0 ≤ t →
          tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)) ≤
            1 - Real.exp (-(lam * tailIntegral G t)) ∧
          1 - Real.exp (-(lam * tailIntegral G t)) ≤ lam * tailIntegral G t) ∧
      Filter.Tendsto
        (fun t => tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)))
        Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
          Filter.Tendsto (fun t => poissonPMF (transientMean lam G t) k)
            Filter.atTop (nhds (poissonPMF (lam * mean G) k)))) ∧
  (∀ (G₁ G₂ : SurvivalLaw) (lam : ℝ), 0 < lam → mean G₁ = mean G₂ →
      (∀ k : ℕ, poissonPMF (lam * mean G₁) k = poissonPMF (lam * mean G₂) k) ∧
      Filter.Tendsto
        (fun t => tvDist (poissonPMF (transientMean lam G₁ t)) (poissonPMF (transientMean lam G₂ t)))
        Filter.atTop (nhds 0))

/-- Part 2: Exact transient dynamics from `N` initial fish and equilibrium residual-life
stationarity for all `t ≥ 0`. -/
def TransientDynamicsAndStationarity : Prop :=
  (∀ (N : ℕ) (H G : SurvivalLaw) (lam t : ℝ), 0 < lam → 0 ≤ t →
      let P : ℕ → ℝ := pmfConv (binomPMF N (H.surv t)) (poissonPMF (transientMean lam G t))
      HasSum P 1 ∧
      HasSum (fun k : ℕ => (k : ℝ) * P k) (expectedPop N H G lam t)) ∧
  (∀ (N : ℕ) (H G : SurvivalLaw) (lam t h' : ℝ),
      0 < t → HasDerivAt H.surv h' t →
      HasDerivAt (expectedPop N H G lam) ((N : ℝ) * h' + lam * G.surv t) t) ∧
  (∀ (G : SurvivalLaw),
      residualSurv G 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ residualSurv G t ∧ residualSurv G t ≤ 1) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → residualSurv G t ≤ residualSurv G s) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (residualSurv G) (-G.surv t / mean G) t)) ∧
  (∀ (G : SurvivalLaw) (lam t : ℝ), 0 < lam → 0 ≤ t →
      lam * mean G * residualSurv G t + transientMean lam G t = lam * mean G ∧
      ∀ k : ℕ,
        pmfConv (poissonPMF (lam * mean G * residualSurv G t))
          (poissonPMF (transientMean lam G t)) k = poissonPMF (lam * mean G) k)

/-- Part 3: Exact uniqueness / necessity of the full survival function for transient dynamics. -/
def TransientUniqueness : Prop :=
  ∀ (G₁ G₂ : SurvivalLaw) (lam : ℝ), 0 < lam →
    ((∀ t : ℝ, 0 ≤ t → transientMean lam G₁ t = transientMean lam G₂ t) ↔
      (∀ t : ℝ, 0 ≤ t → G₁.surv t = G₂.surv t))

/-- Part 4: Explicit smooth same-mean, same-median counterexamples and an explicit bimodal
infant-mortality law exhibiting a non-monotone population dip below equilibrium. -/
def BimodalInfantMortalityCounterexamples : Prop :=
  (∃ G₁ G₂ G₃ : SurvivalLaw,
      mean G₁ = 1 ∧ mean G₂ = 1 ∧ mean G₃ = 1 ∧
      G₁.surv (Real.log 2) = 1 / 2 ∧ G₂.surv (Real.log 2) = 1 / 2 ∧
      (∀ t : ℝ, 0 ≤ t → G₁.surv t = Real.exp (-t)) ∧
      (∀ lam : ℝ, 0 < lam → ∃ t : ℝ, 0 < t ∧ transientMean lam G₁ t ≠ transientMean lam G₂ t) ∧
      (∀ N : ℕ, 0 < N →
          (∀ t : ℝ, 0 ≤ t → expectedPop N G₁ G₁ (N : ℝ) t = (N : ℝ)) ∧
          (∃ v : ℝ, v < 0 ∧ HasDerivWithinAt (expectedPop N G₂ G₂ (N : ℝ)) v (Set.Ici 0) 0) ∧
          (∃ t : ℝ, 0 < t ∧ expectedPop N G₂ G₂ (N : ℝ) t < (N : ℝ)) ∧
          HasDerivWithinAt (expectedPop N G₃ G₃ (N : ℝ)) (N : ℝ) (Set.Ici 0) 0 ∧
          (∀ t : ℝ, 0 < t → (N : ℝ) < expectedPop N G₃ G₃ (N : ℝ) t))) ∧
  (∃ G : SurvivalLaw,
      (∀ t : ℝ, 0 ≤ t →
          G.surv t = (6 / 11 : ℝ) * Real.exp (-6 * t) + (5 / 11 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) ∧
      mean G = 1 ∧
      ∀ N : ℕ, 0 < N →
        expectedPop N G G (N : ℝ) 0 = (N : ℝ) ∧
        (∀ t : ℝ, 0 < t → expectedPop N G G (N : ℝ) t < (N : ℝ)) ∧
        (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
            expectedPop N G G (N : ℝ) t₁ < expectedPop N G G (N : ℝ) t₂) ∧
        Filter.Tendsto (expectedPop N G G (N : ℝ)) Filter.atTop (nhds (N : ℝ)))

/-- Part 5: Quantitative convergence-rate bounds — second-moment `O(1/t)` bound and exact
exponential convergence rates for exponential and two-exponential mixture laws. -/
def QuantitativeConvergenceRates : Prop :=
  (∀ (G : SurvivalLaw) (lam : ℝ), 0 < lam →
      MeasureTheory.IntegrableOn (fun s : ℝ => s * G.surv s) (Set.Ioi 0) →
      ∀ t : ℝ, 0 < t →
        lam * mean G - transientMean lam G t ≤
          lam * (∫ s in Set.Ioi (0 : ℝ), s * G.surv s) / t ∧
        tvDist (poissonPMF (transientMean lam G t)) (poissonPMF (lam * mean G)) ≤
          lam * (∫ s in Set.Ioi (0 : ℝ), s * G.surv s) / t) ∧
  (∀ (r lam : ℝ), 0 < r → 0 < lam →
      ∀ G : SurvivalLaw, (∀ t : ℝ, 0 ≤ t → G.surv t = Real.exp (-r * t)) →
        mean G = 1 / r ∧
        ∀ t : ℝ, 0 ≤ t →
          lam * mean G - transientMean lam G t = (lam / r) * Real.exp (-r * t)) ∧
  (∀ (w a b lam : ℝ), 0 ≤ w → w ≤ 1 → 0 < a → 0 < b → 0 < lam →
      ∀ G : SurvivalLaw,
        (∀ t : ℝ, 0 ≤ t → G.surv t = w * Real.exp (-a * t) + (1 - w) * Real.exp (-b * t)) →
        mean G = w / a + (1 - w) / b ∧
        (∀ t : ℝ, 0 ≤ t →
            lam * mean G - transientMean lam G t =
              lam * (w / a * Real.exp (-a * t) + (1 - w) / b * Real.exp (-b * t))) ∧
        (∀ t : ℝ, 0 ≤ t →
            lam * mean G - transientMean lam G t ≤
              lam * mean G * Real.exp (-min a b * t)))

/-- **MathOverflow 154517.** Complete equilibrium insensitivity, transient uniqueness, bimodal
infant-mortality counterexamples, and quantitative convergence rates for `M/G/∞` pond population
dynamics. -/
theorem main :
    MGIInsensitivityAndTransientLaw ∧
    TransientDynamicsAndStationarity ∧
    TransientUniqueness ∧
    BimodalInfantMortalityCounterexamples ∧
    QuantitativeConvergenceRates := by
  sorry

end OMA.S_mo_154517
