import Mathlib
/-! # Eigenvectors of a symmetric sum of tensor products
https://mathoverflow.net/questions/363058

A noncommuting family for n = 2. Work in an orthonormal eigenbasis of A: its diagonal entries are a,b. The second Hermitian matrix is arbitrary with nonzero off-diagonal entry. The antisymmetrized tensor of the two known basis eigenvectors is an explicit eigenvector. -/
namespace OMA.S_mo_363058
open Matrix
abbrev I := Fin 2
def A (a b : ℝ) : Matrix I I ℂ := !![(a : ℂ), 0; 0, (b : ℂ)]
def B (p q : ℝ) (z : ℂ) : Matrix I I ℂ := !![(p : ℂ), z; star z, (q : ℂ)]
def L (a b p q : ℝ) (z : ℂ) := Matrix.kronecker (A a b) (B p q z) + Matrix.kronecker (B p q z) (A a b)
def v (i : I × I) : ℂ := if i.1 < i.2 then 1 else if i.2 < i.1 then -1 else 0
theorem main : ∀ (a b p q : ℝ) (z : ℂ), a ≠ b → z ≠ 0 →
    A a b * B p q z ≠ B p q z * A a b ∧ v ≠ 0 ∧
    (L a b p q z).mulVec v = ((a : ℂ) * q + (b : ℂ) * p) • v := by sorry
end OMA.S_mo_363058
