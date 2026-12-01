import Mathlib

/-! # Finding invariant closed subspaces which are also subgroups for the action of SL(2,ℤ)
https://mathoverflow.net/questions/357918
-/
namespace OMA.S_mo_357918

abbrev E (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n : ℕ) (H : AddSubgroup (E n × E n)),
    (IsClosed (H : Set (E n × E n)) ∧
      ∀ a b c d : ℤ, a*d-b*c = 1 → ∀ v w : E n, (v,w) ∈ H →
        (d • v - c • w, -(b • v) + a • w) ∈ H) ↔
    ∃ K : AddSubgroup (E n), IsClosed (K : Set (E n)) ∧ H = K.prod K := by sorry

end OMA.S_mo_357918
