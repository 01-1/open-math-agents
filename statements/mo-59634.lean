import Mathlib

/-!
# Volumes of partition flow polytopes

Source: https://mathoverflow.net/questions/59634
Credit: @lozeio; the cyclic balance and coordinate definitions follow
@AndrewG179's formulation in open-math-agents PR 134465.

For a partition into k blocks and any choice of its d = n+1−k free edge
coordinates, the volume is at least 1/d!. The proposed Gaussian expression
in the question's update fails for some partitions.
-/
namespace OMA.S_mo_59634

open MeasureTheory

def balanced {n k : ℕ} [NeZero n] (b : Fin n → Fin k) (x : Fin n → ℝ) : Prop :=
  ∀ t, (∑ j : Fin n, if b j = t then x (j - 1) else 0) =
    ∑ j : Fin n, if b j = t then x j else 0

def freeCoordinates {n k d : ℕ} [NeZero n] (b : Fin n → Fin k)
    (c : Fin d → Fin n) : Prop :=
  Function.Injective c ∧ ∀ y : Fin d → ℝ, ∃! x : Fin n → ℝ,
    balanced b x ∧ (∀ i, x (c i) = y i)

def region {n k d : ℕ} [NeZero n] (b : Fin n → Fin k) (c : Fin d → Fin n) :
    Set (Fin d → ℝ) :=
  {y | ∃ x : Fin n → ℝ, x ∈ Set.Icc 0 1 ∧ balanced b x ∧ ∀ i, x (c i) = y i}

theorem main :
    (∀ (n k : ℕ) [NeZero n] [NeZero k] (b : Fin n → Fin k), Function.Surjective b →
      ∀ c : Fin (n + 1 - k) → Fin n, freeCoordinates b c →
        1 / ((n + 1 - k).factorial : ℝ) ≤ volume.real (region b c)) ∧
    (∃ (n k : ℕ) (_ : NeZero n) (_ : NeZero k) (b : Fin n → Fin k)
      (c : Fin (n + 1 - k) → Fin n), Function.Surjective b ∧ freeCoordinates b c ∧
        volume.real (region b c) <
          (6 * ((k : ℝ) - 1) / (Real.pi * n)) ^ (((k : ℝ) - 1) / 2)) := by
  sorry

end OMA.S_mo_59634
