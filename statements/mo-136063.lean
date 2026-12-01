import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-!
MathOverflow 136063 asks for a solution of a singular convolution equation.
Here convolution is causal on a finite interval, with the factorization
h(t)=t H(t) and forcing g(t)=t^d G(t) for continuous coefficients.
See https://mathoverflow.net/questions/136063/.
-/

namespace OMA.S_mo_136063

/-- Continuous coefficients on the finite time interval. -/
abbrev State (T : ℝ≥0) := C(Set.Icc (0:ℝ) (T:ℝ), ℝ)

/-- Constant extension outside the interval by clipping to its endpoints. -/
noncomputable def clip (T : ℝ≥0) : C(ℝ, Set.Icc (0:ℝ) (T:ℝ)) where
  toFun t := ⟨max 0 (min (T:ℝ) t), le_max_left _ _, max_le T.2 (min_le_left _ _)⟩
  continuous_toFun := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

noncomputable def extend {T : ℝ≥0} (F : State T) : C(ℝ,ℝ) := F.comp (clip T)

noncomputable def tilt {T : ℝ≥0} (r : ℝ) (F : State T) : State T where
  toFun t := Real.exp (-(r*(t:ℝ))) * F t
  continuous_toFun := (((continuous_const.mul continuous_subtype_val).neg).rexp).mul F.continuous

noncomputable def weight (d : ℕ) (u : ℝ) : ℝ := (1-u)*u^d

/-- The normalized causal convolution after setting the integration variable to `t*u`. -/
noncomputable def applyKernel {T : ℝ≥0} (d : ℕ) (H F : State T) : State T where
  toFun t := ∫ u in (0:ℝ)..1, weight d u * extend H ((t:ℝ)*(1-u)) * extend F ((t:ℝ)*u)
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have ht : Continuous (fun p : Set.Icc (0:ℝ) (T:ℝ) × ℝ => (p.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hu : Continuous (fun p : Set.Icc (0:ℝ) (T:ℝ) × ℝ => p.2) := continuous_snd
    exact (((continuous_const.sub hu).mul (hu.pow d)).mul
      ((extend H).continuous.comp (ht.mul (continuous_const.sub hu)))).mul
      ((extend F).continuous.comp (ht.mul hu))

noncomputable def neumannTerm {T : ℝ≥0} (d : ℕ) (H G : State T) : ℕ → State T
  | 0 => G
  | n+1 => applyKernel d H (neumannTerm d H G n)

/-- For `h(t)=t*H(t)`, `g(t)=t^d*G(t)`, and `f(t)=t^d*F(t)`, the original causal equation. -/
def Solves {T : ℝ≥0} (d : ℕ) (H G F : State T) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) (T:ℝ),
    t^d * extend F t = t^d * extend G t + (1/t^2) *
      ∫ s in (0:ℝ)..t, (t-s) * extend H (t-s) * (s^d * extend F s)

noncomputable def critical (d : ℕ) : ℝ := ((d:ℝ)+1)*((d:ℝ)+2)

/-- Exponentially weighted resolvent, geometric error, uniqueness and resonance
for the original causal Volterra equation on every finite interval. -/
theorem main : ∀ (T : ℝ≥0), 0 < T → ∀ (d : ℕ),
    (∀ (H G : State T), |extend H 0| < critical d →
      ∃ (ρ : ℝ), 0 ≤ ρ ∧ ‖tilt ρ H‖ < critical d ∧
        ∃ (F : State T), Solves d H G F ∧
          HasSum (neumannTerm d (tilt ρ H) (tilt ρ G)) (tilt ρ F) ∧
          (∀ j : ℕ, ‖tilt ρ F - ∑ n ∈ Finset.range j, neumannTerm d (tilt ρ H) (tilt ρ G) n‖ ≤
            ((‖tilt ρ H‖/critical d)^j * ‖tilt ρ G‖)/(1-‖tilt ρ H‖/critical d)) ∧
          (∀ F' : State T, Solves d H G F' → F' = F)) ∧
    (∀ C : ℝ, Solves d (ContinuousMap.const _ (critical d) : State T) (ContinuousMap.const _ 0)
      (ContinuousMap.const _ C)) ∧
    (¬ ∃ F : State T, Solves d (ContinuousMap.const _ (critical d) : State T)
      (ContinuousMap.const _ 1) F) := by
  sorry

end OMA.S_mo_136063
