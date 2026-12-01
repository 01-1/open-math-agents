import Mathlib

/-!
# Are the only discrete groups with nontrivial p-adic Haar measure finite?
Source: https://mathoverflow.net/questions/163563

On a discrete group the compact open sets are the finite subsets. The first
assertion constructs a normalized invariant Haar content on these sets. The
second distinguishes it from a tight measure: the singleton masses of a
normalized Haar content belong to c₀ exactly when the group is finite.
-/
namespace OMA.S_mo_163563

/-- Normalized Haar measure on the ring of compact open subsets of a discrete group. -/
def HaarContent (G K : Type*) [Group G] [NormedField K] [DecidableEq G]
    (μ : Finset G → K) : Prop :=
  μ ∅ = 0 ∧ μ {1} = 1 ∧
  (∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
  (∀ g s, μ (s.map (Equiv.mulLeft g).toEmbedding) = μ s) ∧
  (∀ s, ‖μ s‖ ≤ 1)

theorem main :
    ∀ (G K : Type*) [Group G] [DecidableEq G] [NormedField K] [CompleteSpace K]
      [IsUltrametricDist K],
      (∃ μ, HaarContent G K μ) ∧
      (∀ μ, HaarContent G K μ →
        ((∀ ε : ℝ, 0 < ε → {x : G | ε ≤ ‖μ {x}‖}.Finite) ↔ Finite G)) := by
  sorry

end OMA.S_mo_163563
