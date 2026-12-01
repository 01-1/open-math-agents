import Mathlib

/-! # Construction of an algebra with prescribed representation of the automorphism group
https://mathoverflow.net/questions/55149

Counterexample to Question 1: use the unit quaternions (the compact semisimple group Sp(1) = SU(2)) acting by left multiplication on the real quaternion space. -/
namespace OMA.S_mo_55149
abbrev H := Quaternion ℝ

theorem main : ¬ ∃ m : H →ₗ[ℝ] H →ₗ[ℝ] H, ∀ T : H ≃ₗ[ℝ] H,
    (∀ x y, T (m x y) = m (T x) (T y)) ↔
    ∃ q : H, Quaternion.normSq q = 1 ∧ ∀ x, T x = q * x := by sorry
end OMA.S_mo_55149
