import Mathlib
/-! # Finite Field Grassmannians as Homogeneous Spaces
https://mathoverflow.net/questions/92751

On rational points the group is GL(V), acting by image on subspaces.
-/
namespace OMA.S_mo_92751
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
/-- The natural action of the general linear group. -/
instance imageAction : MulAction (V ≃ₗ[F] V) (Submodule F V) where
  smul g P := P.map g.toLinearMap
  one_smul P := Submodule.map_id P
  mul_smul g h P := Submodule.map_comp h.toLinearMap g.toLinearMap P

theorem main : ∀ (K : Type*) [Field K] [Finite K] (N k : ℕ) (P : Submodule K (Fin N → K)), Module.finrank K P = k →
    (∀ Q : Submodule K (Fin N → K), Q ∈ MulAction.orbit ((Fin N → K) ≃ₗ[K] (Fin N → K)) P ↔ Module.finrank K Q = k) ∧
    Nonempty ({Q : Submodule K (Fin N → K) // Module.finrank K Q = k} ≃ (((Fin N → K) ≃ₗ[K] (Fin N → K)) ⧸ MulAction.stabilizer _ P)) := by sorry
end OMA.S_mo_92751
