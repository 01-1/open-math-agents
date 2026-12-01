import Mathlib

/-! # On the Peano phenomenon in higher dimensions
https://mathoverflow.net/questions/455194
-/
namespace OMA.S_mo_455194

theorem main : ∃ (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (u v : ℝ → ℝ × ℝ),
    Continuous f ∧ (f p).1 ≠ 0 ∧ (f p).2 ≠ 0 ∧ u 0 = p ∧ v 0 = p ∧
    (∀ t, HasDerivAt u (f (u t)) t) ∧ (∀ t, HasDerivAt v (f (v t)) t) ∧
    (∀ t > 0, u t ≠ v t) := by sorry

end OMA.S_mo_455194
