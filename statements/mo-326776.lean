import Mathlib

/-! # Relating the shortest vector of a lattice to the orthogonal complement of the lattice
https://mathoverflow.net/questions/326776

Negative answer for lattices not assumed primitive: even with the fixed one-element
orthogonal basis `(0,1)` in the integer plane there is no finite upper bound.
We use squared Euclidean lengths (natural thresholds are cofinal). The lattice
with one-element basis `v` consists of the integer multiples of `v`.
-/
namespace OMA.S_mo_326776

abbrev Plane := ℤ × ℤ

def orth (L : Set Plane) : Set Plane :=
  {p | ∀ q ∈ L, p.1 * q.1 + p.2 * q.2 = 0}

def line (v : Plane) : Set Plane := {p | ∃ k : ℤ, p = k • v}

theorem main : ∀ B : ℕ, ∃ v : Plane, v ≠ 0 ∧ v.2 = 0 ∧
    orth (line v) = line (0,1) ∧
    ∀ p ∈ line v, p ≠ 0 → (B : ℤ) < p.1 ^ 2 + p.2 ^ 2 := by sorry
end OMA.S_mo_326776
