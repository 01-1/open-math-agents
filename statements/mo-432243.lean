import Mathlib
/-! # The map ℤ[S] → limᵢ ℤ[Sᵢ] is injective
https://mathoverflow.net/questions/432243

At a point the projections jointly distinguish elements of S, and cofilteredness gives a projection refining any two. We use just these properties, expressing refinement by inclusion of equality relations. The inverse limit embeds in the product, so injectivity can be tested there.
-/
namespace OMA.S_mo_432243
universe u v w
theorem main : ∀ {I : Type u} [Nonempty I] {S : Type v} {X : I → Type w} [∀ i, Finite (X i)] (p : ∀ i, S → X i),
  (∀ x y, (∀ i, p i x = p i y) → x = y) →
  (∀ i j, ∃ k, ∀ x y, p k x = p k y → p i x = p i y ∧ p j x = p j y) →
  Function.Injective (fun a : S →₀ ℤ => fun i => Finsupp.mapDomain (p i) a) := by sorry
end OMA.S_mo_432243
