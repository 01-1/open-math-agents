import Mathlib
/-! # Sufficient condition for complementation of abelian normal subgroup
https://mathoverflow.net/questions/347709

A finite system of equations in A: find a crossed homomorphism restricting to the identity on A.
-/
namespace OMA.S_mo_347709
theorem main : ∀ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G], IsPGroup p G → ∀ (A : Subgroup G) [A.Normal] [IsMulCommutative A],
    (∃ H : Subgroup G, A.IsComplement' H) ↔ ∃ d : G → A, (∀ a : A, d a = a) ∧ ∀ x y : G, (d (x*y) : G) = x * d y * x⁻¹ * d x := by sorry
end OMA.S_mo_347709
