import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Product of Hypergeometric Functions

Source: https://mathoverflow.net/questions/99379

The question asks for an expression for the product of two Gaussian hypergeometric functions
`_2F_1(a, b; c; λ z) · _2F_1(d, e; f; φ z)`, and specifically asks (while expressing doubt)
whether it can be written as a generalized hypergeometric function `_pF_q(a_vec; b_vec; (λ φ) z)`.

We formalize the negative answer in full generality for formal power series over `ℂ`:
it is not true that for all well-defined Gaussian hypergeometric series `_2F_1(a, b; c; λ z)`
and `_2F_1(d, e; f; φ z)` (with `c, f ∉ ℤ_{≤ 0}` and `λ, φ ≠ 0`), their product equals a
generalized hypergeometric series `_pF_q(A; B; μ z)` for some `p, q : ℕ`, `A : Fin p → ℂ`,
`B : Fin q → ℂ` (with `B j ∉ ℤ_{≤ 0}`), and `μ : ℂ` (in particular not for `μ = λ * φ`).
-/

namespace OMA.S_mo_99379

/-- The rising factorial (Pochhammer symbol) `(x)_n = ∏_{k=0}^{n-1} (x + k)`. -/
def pochhammer (x : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (x + (k : ℂ))

/-- The generalized hypergeometric formal power series `_pF_q(A; B; w z)`. -/
noncomputable def hypergeomPFQ {p q : ℕ} (A : Fin p → ℂ) (B : Fin q → ℂ) (w : ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ((∏ i : Fin p, pochhammer (A i) n) / (∏ j : Fin q, pochhammer (B j) n)) *
      (w ^ n / (Nat.factorial n : ℂ))

/-- The Gaussian hypergeometric formal power series `_2F_1(a, b; c; w z)`. -/
noncomputable def hypergeom2F1 (a b c w : ℂ) : PowerSeries ℂ :=
  hypergeomPFQ ![a, b] ![c] w

/-- Not every product `_2F_1(a, b; c; λ z) · _2F_1(d, e; f; φ z)` of well-defined Gaussian
hypergeometric series (with `λ, φ ≠ 0`) can be represented as a generalized hypergeometric
series `_pF_q(A; B; μ z)` (in particular not with `μ = λ * φ`). -/
theorem main :
    ¬ ∀ (a b c d e f lam phi : ℂ),
        (∀ n : ℕ, c + (n : ℂ) ≠ 0) →
        (∀ n : ℕ, f + (n : ℂ) ≠ 0) →
        lam ≠ 0 →
        phi ≠ 0 →
        ∃ (p q : ℕ) (A : Fin p → ℂ) (B : Fin q → ℂ) (mu : ℂ),
          (∀ j (n : ℕ), B j + (n : ℂ) ≠ 0) ∧
          hypergeom2F1 a b c lam * hypergeom2F1 d e f phi = hypergeomPFQ A B mu := by
  sorry

end OMA.S_mo_99379
