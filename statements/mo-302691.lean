import Mathlib

/-! # Obstruction to the existence of a complex-valued determinant function
https://mathoverflow.net/questions/302691

We use the given positive Fuglede–Kadison determinant, for the trace normalized
at the identity. Its scalar normalization is D(r 1) = r for r > 0
(since log |r 1| = (log r) 1). The argument applies to any complex algebra
with such a determinant; no further von Neumann algebra structure is needed.
-/
namespace OMA.S_mo_302691

theorem main : ∀ (A : Type*) [Ring A] [Nontrivial A] [Algebra ℂ A]
    (D : Aˣ →* ℝ), (∀ u, 0 < D u) →
    (∀ (r : ℝ) (hr : 0 < r), D (Units.map (algebraMap ℂ A).toMonoidHom
      (Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne'))) = r) →
    ∃ F : Aˣ →* ℂ, ∃ u : Aˣ, ¬ ∃ r : ℝ, 0 ≤ r ∧ F u = (r : ℂ) := by sorry

end OMA.S_mo_302691
