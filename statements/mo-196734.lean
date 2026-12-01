import Mathlib

/-! # Counting the orderings of outward-directed trees of maximum degree two
https://mathoverflow.net/questions/196734
-/
namespace OMA.S_mo_196734

/-- A degree-at-most-two tree is a path. Cutting it at the root leaves at
most two arms. List each arm starting next to the root, using the nonroot
vertices' ranks as names. Strict increase is exactly edge compatibility. The
arm containing the lowest rank is written first to avoid counting a reflection
twice. Empty arms are permitted. -/
structure Arms (m : ℕ) where
  left : List (Fin m)
  right : List (Fin m)
  incL : left.SortedLT
  incR : right.SortedLT
  partition : ∀ x, x ∈ right ↔ x ∉ left
  canonical : ∀ x : Fin m, x.val = 0 → x ∈ left

/-- The root is fixed. The permutation maps each of the `m` other vertex
labels to its nonroot rank; consecutive ranks along an arm specify the edges,
with the first on each nonempty arm joined to the root. -/
abbrev OrderedTree (m : ℕ) := Equiv.Perm (Fin m) × Arms m

theorem main : ∀ m : ℕ, Nat.card (OrderedTree m) = m.factorial * 2 ^ (m - 1) := by sorry
end OMA.S_mo_196734
