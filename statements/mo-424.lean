import Mathlib

/-! # When does a transitive action of a profinite group have an infinite orbit?

Source: https://mathoverflow.net/questions/424

The proposed sufficiency criterion, for an action on a set (with no topology specified on the set). An orbit has size at least `n` precisely when its first `n` iterates are distinct.
-/
namespace OMA.S_mo_424

theorem main : ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Nonempty X]
    [MulAction G X] [MulAction.IsPretransitive G X],
    (∀ n : ℕ, ∃ (g : G) (x : X), Function.Injective (fun i : Fin n => g ^ (i : ℕ) • x)) →
    ∃ (g : G) (x : X), (Set.range fun i : ℤ => g ^ i • x).Infinite := by sorry

end OMA.S_mo_424
