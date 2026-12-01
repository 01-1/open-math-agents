import Mathlib
/-! # Bell polytopes with nontrivial symmetries
https://mathoverflow.net/questions/61234

Alice has one setting and two outcomes; Bob and Charlie each have two settings
and two outcomes. The singleton setting coordinate is suppressed. -/
namespace OMA.S_mo_61234
abbrev Table := Bool → Bool → Bool → Bool → Bool → ℝ
abbrev Strategy := (Bool → Bool) × (Bool → Bool)
def vertex (a : Bool) (s : Strategy) : Table := fun i j x y z => if x = a ∧ y = s.1 i ∧ z = s.2 j then 1 else 0
def bell : Set Table := convexHull ℝ {p | ∃ a s, p = vertex a s}
/-- The unique one-setting party cannot be exchanged with either other party.
Even allowing *arbitrary* permutations of the remaining joint strategies,
independently of Alice, the symmetry is not a relabelling. An invertible
linear symmetry automatically induces a face-lattice automorphism. -/
theorem main : ∃ T : Table ≃ₗ[ℝ] Table, T '' bell = bell ∧
  ¬ ∃ (u : Equiv.Perm Bool) (v : Equiv.Perm Strategy), ∀ a s, T (vertex a s) = vertex (u a) (v s) := by sorry
end OMA.S_mo_61234
