import Mathlib
/-! # On H_p problem in finite p-group
Source: https://mathoverflow.net/questions/277367

A maximal-cyclic-subgroup criterion: there is at most one maximal cyclic subgroup whose generator has order different from p.
-/
namespace OMA.S_mo_277367

def MaxCyc {G : Type*} [Group G] (x : G) : Prop :=
  ∀ y : G, Subgroup.zpowers x ≤ Subgroup.zpowers y → Subgroup.zpowers y = Subgroup.zpowers x

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], IsPGroup p G → (∃ a b : G, a*b ≠ b*a) →
  (IsCyclic (Subgroup.closure {x : G | orderOf x ≠ p}) ↔
   ∀ x y : G, MaxCyc x → MaxCyc y → orderOf x ≠ p → orderOf y ≠ p → Subgroup.zpowers x = Subgroup.zpowers y) := by sorry
end OMA.S_mo_277367
