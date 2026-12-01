import Mathlib

/-! # Distance between solutions of differential inclusions
https://mathoverflow.net/questions/458927

We test a bound depending only on the distances, already at time one on the
real line. In fact, even with the two fields identical and the initial sets
fixed at {0} and {1}, the final separation is unbounded. The final reachable
sets in these examples are singletons, so selection of solutions is immaterial.
-/
namespace OMA.S_mo_458927

def Sol (b : ℝ → ℝ → Set ℝ) (A : Set ℝ) (Y : ℝ → ℝ) : Prop :=
  Y 0 ∈ A ∧ ContinuousOn Y (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo 0 1, ∃ v ∈ b (Y t) t, HasDerivAt Y v t

def Reach (b : ℝ → ℝ → Set ℝ) (A : Set ℝ) : Set ℝ :=
  {x | ∃ Y, Sol b A Y ∧ Y 1 = x}

theorem main : ∀ M : ℝ, ∃ (b : ℝ → ℝ → Set ℝ) (p q : ℝ),
    (∀ x t, ∃ v : ℝ, b x t = {v}) ∧
    (∀ x t, Metric.hausdorffDist (b x t) (b x t) = 0) ∧
    Metric.hausdorffDist ({0} : Set ℝ) {1} = 1 ∧
    Reach b {0} = {p} ∧ Reach b {1} = {q} ∧
    M < Metric.hausdorffDist (Reach b {0}) (Reach b {1}) := by sorry

end OMA.S_mo_458927
