import Mathlib

/-!
# Cogenerators in a triangulated category (MathOverflow 417227)

Source: https://mathoverflow.net/questions/417227

The question: let `T` be a triangulated category with shift functor `[1]` and let `X` be a
cogenerator of `T`, i.e. an object such that `Hom(Y, X[i]) = 0` for all `i : ℤ` implies `Y = 0`.
Assume `f : M ⟶ N` is a morphism such that `Hom(f, X[i]) = 0` for all `i : ℤ`, where
`Hom(f, X[i]) : Hom(N, X[i]) → Hom(M, X[i])` is induced by `f`. Do we have `f = 0`?

`main` is the affirmative claim, for every triangulated category, every cogenerator and every
morphism (the question has a single part; this is its yes/no claim).

Conventions and reading choices.
* A triangulated category is a Mathlib one: a preadditive category `T` with a zero object, a
  shift by `ℤ` whose shift functors are additive, a `Pretriangulated` structure and the
  octahedron axiom `IsTriangulated`.
* `X[i]` is `(shiftFunctor T i).obj X`, for every integer `i`.
* `Hom(Y, X[i]) = 0` means that every morphism `Y ⟶ X[i]` is the zero morphism, and `Y = 0`
  means `IsZero Y` (`Y` is a zero object); this is `IsCogenerator` below.
* `Hom(f, X[i]) = 0` means that the precomposition map `g ↦ f ≫ g` is the zero map, i.e.
  `f ≫ g = 0` for every `g : N ⟶ X[i]`.
* Universes: Lean cannot quantify over universe levels inside a proposition, so the claim is
  stated for the categories of one size, namely the large, locally small categories of an
  arbitrary universe level `u` (objects in `Type (u + 1)`, morphisms in `Type u`), the size of
  the usual homotopy and derived categories of `u`-small modules.
-/

namespace OMA.S_mo_417227

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

/-- `X` is a cogenerator of the triangulated category `T` in the sense of the question: an
object `Y` such that every morphism `Y ⟶ X[i]` vanishes, for every integer `i`, is a zero
object. -/
def IsCogenerator {T : Type (u + 1)} [Category.{u} T] [HasZeroMorphisms T] [HasShift T ℤ]
    (X : T) : Prop :=
  ∀ Y : T, (∀ (i : ℤ) (g : Y ⟶ (shiftFunctor T i).obj X), g = 0) → IsZero Y

theorem main :
    ∀ (T : Type (u + 1)) [Category.{u} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
      [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
      (X : T), IsCogenerator X →
      ∀ (M N : T) (f : M ⟶ N),
        (∀ (i : ℤ) (g : N ⟶ (shiftFunctor T i).obj X), f ≫ g = 0) → f = 0 := by
  sorry

end OMA.S_mo_417227
