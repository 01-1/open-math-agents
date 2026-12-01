import Mathlib

/-! # Newton polyhedron and product of ideals
Source: https://mathoverflow.net/questions/207096

We represent a monomial ideal by the exponent vectors of its generators.
Multiplication of monomials adds these vectors, so the fivefold pointwise sum
on the left enumerates the generator exponents of I²J³.
-/
namespace OMA.S_mo_207096
open scoped Pointwise

def gens {n s : ℕ} (a : Fin s → Fin n → ℕ) : Set (Fin n → ℚ) :=
  Set.range (fun i k => (a i k : ℚ))

def NP {n : ℕ} (A : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  convexHull ℚ A + Set.Ici 0

theorem main : ∀ {n s : ℕ} (a b : Fin s → Fin n → ℕ),
    NP (gens a + gens a + gens b + gens b + gens b) =
      NP (gens a) + NP (gens a) + NP (gens b) + NP (gens b) + NP (gens b) := by sorry
end OMA.S_mo_207096
