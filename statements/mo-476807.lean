import Mathlib

/-!
# Product of an opposite parabolic subgroup with a standard parabolic subgroup

Source: https://mathoverflow.net/questions/476807
Credit: @t1c1

The question: for a semisimple group G over an algebraically closed field, with Borel B and
torus T, if two sets of simple roots together give all simple roots, is the product of the
opposite parabolic of the first with the standard parabolic of the second all of G? main states
the type A case of that claim: G = SL(n, K), B upper triangular, T diagonal. A set of simple
roots is a set of naturals, k standing for e_k - e_(k+1); a parabolic is given by its
block-triangular zero pattern, and the product is the set of all products A * C.
-/

namespace OMA.S_mo_476807

/-- The standard parabolic subgroup `P_S` of `SL(n, K)` (Borel = upper triangular matrices,
torus = diagonal matrices) for a set `S` of simple roots, where `k ∈ S` stands for the simple
root `e_k - e_(k+1)` (indices from 0): the entry `(i, j)` below the diagonal must vanish unless
every simple root between positions `j` and `i` lies in `S` (block upper triangular matrices). -/
def stdParabolic (K : Type) [Field K] (n : ℕ) (S : Set ℕ) :
    Set (Matrix.SpecialLinearGroup (Fin n) K) :=
  {M | ∀ i j : Fin n, j < i → (∃ k : ℕ, j.val ≤ k ∧ k < i.val ∧ k ∉ S) →
    (M : Matrix (Fin n) (Fin n) K) i j = 0}

/-- The opposite parabolic subgroup `P_S^-`: the same block pattern transposed, so the entry
`(i, j)` above the diagonal must vanish unless every simple root between `i` and `j` lies in
`S` (block lower triangular matrices). -/
def oppParabolic (K : Type) [Field K] (n : ℕ) (S : Set ℕ) :
    Set (Matrix.SpecialLinearGroup (Fin n) K) :=
  {M | ∀ i j : Fin n, i < j → (∃ k : ℕ, i.val ≤ k ∧ k < j.val ∧ k ∉ S) →
    (M : Matrix (Fin n) (Fin n) K) i j = 0}

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (S T : Set ℕ),
    (∀ k : ℕ, k + 1 < n → k ∈ S ∨ k ∈ T) →
    ∀ g : Matrix.SpecialLinearGroup (Fin n) K,
      ∃ A ∈ oppParabolic K n S, ∃ C ∈ stdParabolic K n T, g = A * C := by
  sorry

end OMA.S_mo_476807
