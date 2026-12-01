import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finite.Defs

/-!
# Cake-cutting and amenable groups
Source: https://mathoverflow.net/questions/97773

We formalize the discrete yes-or-no question. A mean on a discrete group is represented by
its values on subsets, as a finitely additive probability on the full powerset. Amenability
is the existence of such a left-invariant mean. For every positive number of participants
and every family of distinct left-invariant means, the question asks for a partition into
nonempty pieces such that each participant weakly prefers their own piece to every other one.
-/

namespace OMA.S_mo_97773

/-- A left-invariant finitely additive probability on the full powerset of a group. -/
structure LeftInvariantMean (G : Type*) [Group G] where
  toFun : Set G → ℝ
  nonneg : ∀ s, 0 ≤ toFun s
  univ : toFun Set.univ = 1
  union : ∀ s t, Disjoint s t → toFun (s ∪ t) = toFun s + toFun t
  translate : ∀ (g : G) (s : Set G), toFun ((fun x ↦ g * x) '' s) = toFun s

instance {G : Type*} [Group G] : CoeFun (LeftInvariantMean G) (fun _ ↦ Set G → ℝ) :=
  ⟨LeftInvariantMean.toFun⟩

/-- Envy-free division for finitely many distinct left-invariant means. -/
theorem main :
    ∀ (G : Type*) [Group G] [Infinite G], Nonempty (LeftInvariantMean G) →
      ∀ (n : ℕ), 0 < n → ∀ μ : Fin n → LeftInvariantMean G, Function.Injective μ →
        ∃ K : Fin n → Set G, (∀ i, (K i).Nonempty) ∧ (⋃ i, K i) = Set.univ ∧
          Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
          ∀ j l, l ≠ j → μ j (K l) ≤ μ j (K j) := by
  sorry

end OMA.S_mo_97773
