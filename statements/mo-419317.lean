import Mathlib

/-! # Existence of quasi-isomorphisms between complexes with the same homology

Source: https://mathoverflow.net/questions/419317

A sufficient condition on the pair: in every degree the inclusion of cycles of
 the source splits, and the projection from cycles to homology of the target splits.
 This applies in particular in a semisimple abelian category.
-/
namespace OMA.S_mo_419317
open CategoryTheory HomologicalComplex
universe v u

theorem main : ∀ {A : Type u} [Category.{v} A] [Abelian A]
    (K L : ChainComplex A ℤ),
    (∀ i, ∃ r : K.X i ⟶ K.cycles i, K.iCycles i ≫ r = 𝟙 _) →
    (∀ i, ∃ s : L.homology i ⟶ L.cycles i, s ≫ L.homologyπ i = 𝟙 _) →
    ∀ (e : ∀ i, K.homology i ≅ L.homology i),
    ∃ f : K ⟶ L, QuasiIso f ∧ ∀ i, homologyMap f i = (e i).hom := by sorry
end OMA.S_mo_419317
