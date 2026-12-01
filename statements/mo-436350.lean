import Mathlib
/-! # Ways to tell from residues modulo prime factors if z is below half point
https://mathoverflow.net/questions/436350

Split the coordinates into two blocks. For fixed primes, tabulate one bounded
integer per possible subtuple in each block. At query time only two lookups,
one addition and comparisons against fixed thresholds are needed.
-/
namespace OMA.S_mo_436350

def Key (s : Finset ℕ) := (p : ↥s) → Fin p.val

def key (s : Finset ℕ) (h : ∀ p ∈ s, 0 < p) (z : ℕ) : Key s :=
  fun p => ⟨z % p.val, Nat.mod_lt _ (h _ p.property)⟩

theorem main : ∀ (a b : Finset ℕ) (hd : Disjoint a b) (_ : (a ∪ b).Nonempty)
    (hp : ∀ p ∈ a ∪ b, Nat.Prime p ∧ Odd p),
    let N := ∏ p ∈ a ∪ b, p
    ∃ (L : Key a → Fin N) (R : Key b → Fin N), ∀ z < N,
      let x := (L (key a (fun p h => (hp p (Finset.mem_union_left _ h)).1.pos) z)).val
      let y := (R (key b (fun p h => (hp p (Finset.mem_union_right _ h)).1.pos) z)).val
      2*z < N ↔ 2*(x+y) < N ∨ (N ≤ x+y ∧ 2*(x+y) < 3*N) := by sorry
end OMA.S_mo_436350
