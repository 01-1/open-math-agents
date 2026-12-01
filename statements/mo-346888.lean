import Mathlib

/-! # Discrete version of Arzela-Ascoli theorem

Source: https://mathoverflow.net/questions/346888
-/
namespace OMA.S_mo_346888

open Filter Topology

theorem main : ∀ (A X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    (f : ℕ → A → X), (∀ a, TotallyBounded (Set.range (fun n => f n a))) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : A → X,
      ∀ a, Tendsto (fun n => f (s n) a) atTop (𝓝 (g a)) := by sorry

end OMA.S_mo_346888
