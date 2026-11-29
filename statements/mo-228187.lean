import Mathlib

/-!
# A non-Noetherian r-Noetherian ring with Noetherian total quotient ring

Source: https://mathoverflow.net/questions/228187
Credit: @koolkao

## The problem (as the source states it)

A commutative ring is said to be r-Noetherian if every regular ideal is finitely generated, where
an ideal is said to be regular if it contains a non-zerodivisor. Does there exist a non-Noetherian
r-Noetherian commutative ring whose total quotient ring is Noetherian?

(An EDIT to the question asks a second, separate question: does there exist a non-Noetherian
Dedekind ring, i.e. one in which every regular ideal is invertible, whose total quotient ring is
Noetherian? That second question is not formalized here.)

## Formalization notes

* "Commutative ring" is `CommRing R` with `R : Type` (an example in the lowest universe answers
  the existence question).
* A non-zerodivisor is an element of Mathlib's `nonZeroDivisors R` (`x * y = 0 → y = 0` and
  `y * x = 0 → y = 0`; in a commutative ring these coincide). An ideal is regular when it contains
  such an element (`IsRegularIdeal`).
* r-Noetherian (`IsRNoetherian`): every regular ideal `I` satisfies `I.FG`.
* Noetherian is Mathlib's `IsNoetherianRing`.
* The total quotient ring is the localization at all non-zerodivisors, Mathlib's `FractionRing R`
  (`Localization (nonZeroDivisors R)`), which for a non-domain is exactly the total quotient ring.
* The answer is yes, so `main` states the existence claim itself.
-/

namespace OMA.S_mo_228187

/-- An ideal is regular if it contains a non-zerodivisor. -/
def IsRegularIdeal {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  ∃ x ∈ I, x ∈ nonZeroDivisors R

/-- A commutative ring is r-Noetherian if every regular ideal is finitely generated. -/
def IsRNoetherian (R : Type) [CommRing R] : Prop :=
  ∀ I : Ideal R, IsRegularIdeal I → I.FG

/-- There is a non-Noetherian r-Noetherian commutative ring whose total quotient ring is
Noetherian. -/
theorem main : ∃ (R : Type) (_ : CommRing R),
    ¬ IsNoetherianRing R ∧ IsRNoetherian R ∧ IsNoetherianRing (FractionRing R) := by
  sorry

end OMA.S_mo_228187
