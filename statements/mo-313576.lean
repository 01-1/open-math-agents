import Mathlib

/-! # Is specializing to a birational morphism a generic property?
https://mathoverflow.net/questions/313576

Counterexample form, with Z = X = Y = the complex affine line. A polynomial in
x over ℂ[z] is a morphism A¹ × A¹ → A¹; mapping its coefficients by evaluation
at z gives the slice. For a polynomial map of lines, positive polynomial
degree is its degree as a dominant morphism (degree one is birational).
Cofinite on the complex line is the Zariski-generic filter. We exhibit the
failure for every positive degree, including one.
-/
namespace OMA.S_mo_313576
open Polynomial Filter

theorem main : ∀ d : ℕ, 0 < d → ∃ F : Polynomial (Polynomial ℂ),
    (F.map (evalRingHom (0 : ℂ))).natDegree = d ∧
    (∀ᶠ z : ℂ in cofinite, (F.map (evalRingHom z)).natDegree = d + 1) ∧
    ¬ (∀ᶠ z : ℂ in cofinite, (F.map (evalRingHom z)).natDegree = d) := by sorry
end OMA.S_mo_313576
