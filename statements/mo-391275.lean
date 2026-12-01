import Mathlib

/-!
# An obstruction to a spherical-harmonic grading

Source: https://mathoverflow.net/questions/391275

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In any ring where x²+y²+z²=1, an additive subgroup excluding 1 cannot
contain all three squares. Applied to the coordinate functions on S² and
the degree-two harmonic component, this is the algebraic obstruction to
the claimed grading. The identification of the harmonic components is not
formalized here.
-/
namespace OMA.S_mo_391275

theorem main : ∀ {R : Type*} [Ring R] (V : AddSubgroup R) (x y z : R) (hsphere : x*x + y*y + z*z = 1) (hconst : (1 : R) ∉ V),
    x*x ∉ V ∨ y*y ∉ V ∨ z*z ∉ V := by
  sorry
end OMA.S_mo_391275
