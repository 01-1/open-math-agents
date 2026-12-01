import Mathlib
/-! # Any two faces of the standard simplex are "homotopic"?
https://mathoverflow.net/questions/290942

Use the ordinal description: a k-simplex of Δᵐ is a monotone map [k] → [m].
-/
namespace OMA.S_mo_290942
abbrev Ord (k : ℕ) := Fin (k+1)
abbrev Sim (k m : ℕ) := Ord k →o Ord m
def face {n : ℕ} (i : Ord (n+1)) (x : Ord n) : Ord (n+1) := i.succAbove x

theorem main : ∀ (n : ℕ) (i j : Ord (n+1)), i < j →
  ∃ h : ∀ k, Sim k n → Sim k 1 → Sim k (n+1),
    (∀ k l (a : Sim l k) x t, h l (x.comp a) (t.comp a) = (h k x t).comp a) ∧
    (∀ k y, ∃ x t, h k x t = y) ∧
    (∀ k x v, h k x (OrderHom.const _ 0) v = face i (x v)) ∧
    (∀ k x v, h k x (OrderHom.const _ 1) v = face j (x v)) ∧
    (∀ k x t, (∀ v, face i (x v) ≠ j) → ∀ v, h k x t v = face i (x v)) := by sorry
end OMA.S_mo_290942
