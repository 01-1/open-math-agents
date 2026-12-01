import Mathlib

/-! # Is a monad functor also known as a monad map?
https://mathoverflow.net/questions/437473

For the identity base functor, orient the comparison as `S ⟶ Q`. The
unit and multiplication diagrams below characterize exactly the comparisons
which underlie a (necessarily unique) map of the given monads.
-/
namespace OMA.S_mo_437473
open CategoryTheory
universe v u

theorem main : ∀ {C : Type u} [Category.{v} C] (S Q : Monad C)
    (φ : S.toFunctor ⟶ Q.toFunctor),
    (∃! f : MonadHom S Q, f.toNatTrans = φ) ↔
    (∀ X, S.η.app X ≫ φ.app X = Q.η.app X) ∧
    (∀ X, S.μ.app X ≫ φ.app X =
      φ.app (S.obj X) ≫ Q.map (φ.app X) ≫ Q.μ.app X) := by sorry
end OMA.S_mo_437473
