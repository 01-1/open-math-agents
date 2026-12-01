import Mathlib

/-!
# Continuity of entropy with respect to Gibbs measures

Source: https://mathoverflow.net/questions/313766

Let `X = {0, 1}^ℕ` be the one-sided full 2-shift with shift map `σ : X → X`,
and standard symbolic metric `d_θ(x, y) = θ^(inf {k | x k ≠ y k})` for `θ ∈ (0, 1)`.
A measure `μ` on `X` is a Gibbs measure for a Hölder continuous potential `f : X → ℝ`
if there exist `C > 0` and `P : ℝ` such that for every `x : X` and every `n ≥ 1`,
`C⁻¹ ≤ μ[x_0 ... x_{n-1}] / exp(-n * P + ∑_{k=0}^{n-1} f (σ^k x)) ≤ C`.
Restricting to Bernoulli measures on `X`, the Kolmogorov-Sinai (metric) entropy
`h(μ) = lim_{n → ∞} (1 / n) ∑_{w ∈ {0, 1}^n} (-μ[w] log μ[w])` is continuous with
respect to the Hölder topology on the potentials `f`.
-/

namespace OMA.S_mo_313766

open MeasureTheory Filter

/-- The one-sided full shift space `X = {0, 1}^ℕ`. -/
abbrev ShiftSpace : Type := ℕ → Fin 2

/-- The one-sided shift map `σ : X → X`. -/
def shift (x : ShiftSpace) : ShiftSpace := fun k => x (k + 1)

/-- The `n`-cylinder determined by the first `n` coordinates of `x`. -/
def cylinder (x : ShiftSpace) (n : ℕ) : Set ShiftSpace :=
  {y | ∀ k < n, y k = x k}

/-- The cylinder determined by a finite word `w : Fin n → Fin 2`. -/
def wordCylinder {n : ℕ} (w : Fin n → Fin 2) : Set ShiftSpace :=
  {y | ∀ k : Fin n, y k = w k}

open Classical in
/-- Standard symbolic metric `d_θ(x, y) = θ^(inf {k | x k ≠ y k})` on `X` for `θ ∈ (0, 1)`. -/
noncomputable def shiftDist (θ : ℝ) (x y : ShiftSpace) : ℝ :=
  if h : ∃ k, x k ≠ y k then θ ^ (Nat.find h) else 0

/-- A potential `f : X → ℝ` is `α`-Hölder continuous with respect to `shiftDist θ`. -/
def IsHolder (θ α : ℝ) (f : ShiftSpace → ℝ) : Prop :=
  ∃ L ≥ 0, ∀ x y : ShiftSpace, |f x - f y| ≤ L * (shiftDist θ x y) ^ α

/-- The supremum norm `‖h‖_∞` of a function `h : X → ℝ`. -/
noncomputable def supNorm (h : ShiftSpace → ℝ) : ℝ :=
  sSup (Set.range fun x : ShiftSpace => |h x|)

/-- The `α`-Hölder seminorm `[h]_α` of a function `h : X → ℝ`. -/
noncomputable def holderSeminorm (θ α : ℝ) (h : ShiftSpace → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : ShiftSpace, x ≠ y ∧ r = |h x - h y| / (shiftDist θ x y) ^ α}

/-- The `α`-Hölder norm `‖h‖_α = ‖h‖_∞ + [h]_α`. -/
noncomputable def holderNorm (θ α : ℝ) (h : ShiftSpace → ℝ) : ℝ :=
  supNorm h + holderSeminorm θ α h

/-- A probability measure `μ` on `X` is a Bernoulli measure if there exists `p ∈ [0, 1]`
such that every cylinder `[x_0 ... x_{n-1}]` has measure `∏_{k < n} p_{x_k}`
with `p_0 = p` and `p_1 = 1 - p`. -/
def IsBernoulliMeasure (μ : Measure ShiftSpace) : Prop :=
  IsProbabilityMeasure μ ∧
  ∃ p ∈ Set.Icc (0 : ℝ) 1,
    ∀ (x : ShiftSpace) (n : ℕ),
      μ (cylinder x n) = ENNReal.ofReal (∏ k ∈ Finset.range n, if x k = 0 then p else 1 - p)

/-- `μ` is a Gibbs measure with potential `f : X → ℝ` if there exist `C > 0` and `P ∈ ℝ`
satisfying the Gibbs inequality on all `n`-cylinders for `n ≥ 1`. -/
def IsGibbsMeasure (f : ShiftSpace → ℝ) (μ : Measure ShiftSpace) : Prop :=
  ∃ (C : ℝ) (P : ℝ), 0 < C ∧
    ∀ (x : ShiftSpace) (n : ℕ), 1 ≤ n →
      C⁻¹ ≤ (μ (cylinder x n)).toReal /
        Real.exp (-(n : ℝ) * P + ∑ k ∈ Finset.range n, f (shift^[k] x)) ∧
      (μ (cylinder x n)).toReal /
        Real.exp (-(n : ℝ) * P + ∑ k ∈ Finset.range n, f (shift^[k] x)) ≤ C

/-- The Shannon entropy of the `n`-cylinder partition for a measure `μ` on `X`. -/
noncomputable def cylinderEntropy (μ : Measure ShiftSpace) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin 2, Real.negMulLog ((μ (wordCylinder w)).toReal)

/-- The Kolmogorov-Sinai (metric) entropy of a measure `μ` on `(X, σ)`, given by the
asymptotic entropy rate `lim_{n → ∞} (1 / n) H_n(μ)` along the generating partition `{[0], [1]}`. -/
noncomputable def ksEntropy (μ : Measure ShiftSpace) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => (1 / (n : ℝ)) * cylinderEntropy μ n)

/-- The Kolmogorov-Sinai entropy `h(μ)` of Bernoulli Gibbs measures is continuous with respect
to the Hölder topology on their potentials. -/
theorem main :
    ∀ (θ : ℝ), 0 < θ → θ < 1 →
    ∀ (α : ℝ), 0 < α →
    ∀ (f : ShiftSpace → ℝ) (μ : Measure ShiftSpace),
      IsHolder θ α f → IsBernoulliMeasure μ → IsGibbsMeasure f μ →
    ∀ ε > 0, ∃ δ > 0,
      ∀ (g : ShiftSpace → ℝ) (ν : Measure ShiftSpace),
        IsHolder θ α g → IsBernoulliMeasure ν → IsGibbsMeasure g ν →
        holderNorm θ α (f - g) < δ →
        |ksEntropy ν - ksEntropy μ| < ε := by
  sorry

end OMA.S_mo_313766
