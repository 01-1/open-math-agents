import OMAStatements.S_mo_129824

namespace Proof129824

open CategoryTheory Abelian

universe u

lemma main_proof : ∀ {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hT : T.ShortExact)
    (n₀ n₁ n₁' n₂ : ℕ) (h₁ : 1 + n₀ = n₁) (h₂ : n₁ + 1 = n₂)
    (h₁' : n₀ + 1 = n₁') (h₂' : 1 + n₁' = n₂)
    (x : Ext.{u} S.X₁ T.X₃ n₀),
    hT.extClass.postcomp S.X₃ h₂ (hS.extClass.precomp T.X₃ h₁ x) =
      hS.extClass.precomp T.X₁ h₂' (hT.extClass.postcomp S.X₁ h₁' x) := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  dsimp [Ext.postcomp, Ext.precomp]
  exact Ext.comp_assoc hS.extClass x hT.extClass h₁ h₁' (by omega)

end Proof129824

theorem OMA.solution : type_of% @OMA.S_mo_129824.main :=
  Proof129824.main_proof
