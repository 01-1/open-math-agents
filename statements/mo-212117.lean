import Mathlib

/-!
# Writing the quotient of solutions of linear ODEs as the solution of a nonlinear ODE

Source: https://mathoverflow.net/questions/212117

Given homogeneous linear ODEs with polynomial coefficients over a field `k`,
`∑_{i=0}^K p_i A^(i) = 0` (`p_K ≠ 0`, `K ≥ 1`) and
`∑_{j=0}^L q_j B^(j) = 0` (`q_L ≠ 0`, `L ≥ 1`), we state:

1. **Universal algebraic differential equation of order `≤ K + L - 1`:**
   There exists a nonzero multivariate polynomial `P ∈ (k[X])[Y_0, ..., Y_{K+L-1}]`
   depending only on `p` and `q` (not on `A` or `B`) such that for every pair of
   formal power series solutions `A, B ∈ k⟦X⟧` with `B(0) ≠ 0`, the quotient
   `F = A · B⁻¹ ∈ k⟦X⟧` satisfies `P(x, F, F', ..., F^(K+L-1)) = 0`.
2. **Explicit `K = L = 1` formula:**
   When `p_1 A' + p_0 A = 0` and `q_1 B' + q_0 B = 0` with `B(0) ≠ 0`, the quotient
   `F = A · B⁻¹` satisfies `(p_1 q_1) F' + (p_0 q_1 - p_1 q_0) F = 0`.
-/

namespace OMA.S_mo_212117

/-- The quotient `A · B⁻¹` in the formal power series ring `k⟦X⟧` (equal to the unique
solution `F` of `B * F = A` whenever `PowerSeries.constantCoeff B ≠ 0`). -/
noncomputable def quotientSeries {k : Type*} [Field k]
    (A B : PowerSeries k) : PowerSeries k :=
  A * Ring.inverse B

/-- A formal power series `A ∈ k⟦X⟧` satisfies the homogeneous linear ODE
`∑_{i=0}^K p_i A^(i) = 0`. -/
def SatisfiesLinearODE {k : Type*} [Field k] {K : ℕ}
    (p : Fin (K + 1) → Polynomial k) (A : PowerSeries k) : Prop :=
  ∑ i : Fin (K + 1), (p i : PowerSeries k) * (PowerSeries.derivative k)^[i.1] A = 0

/-- A formal power series `F ∈ k⟦X⟧` satisfies the algebraic differential equation
`P(x, F, F', ..., F^(M-1)) = 0` for `P ∈ (k[X])[Y_0, ..., Y_{M-1}]`. -/
def SatisfiesADE {k : Type*} [Field k] {M : ℕ}
    (P : MvPolynomial (Fin M) (Polynomial k)) (F : PowerSeries k) : Prop :=
  MvPolynomial.aeval (fun r : Fin M => (PowerSeries.derivative k)^[r.1] F)
    (MvPolynomial.map Polynomial.coeToPowerSeries.ringHom P) = 0

theorem main :
    (∀ (k : Type*) [Field k] (K L : ℕ) (_ : 1 ≤ K) (_ : 1 ≤ L)
        (p : Fin (K + 1) → Polynomial k) (q : Fin (L + 1) → Polynomial k),
        p (Fin.last K) ≠ 0 → q (Fin.last L) ≠ 0 →
        ∃ P : MvPolynomial (Fin (K + L)) (Polynomial k),
          P ≠ 0 ∧
          ∀ (A B : PowerSeries k),
            SatisfiesLinearODE p A →
            SatisfiesLinearODE q B →
            PowerSeries.constantCoeff B ≠ 0 →
            SatisfiesADE P (quotientSeries A B)) ∧
    (∀ (k : Type*) [Field k]
        (p q : Fin 2 → Polynomial k) (A B : PowerSeries k),
        SatisfiesLinearODE p A →
        SatisfiesLinearODE q B →
        PowerSeries.constantCoeff B ≠ 0 →
        ((p 1 * q 1 : Polynomial k) : PowerSeries k) *
            PowerSeries.derivative k (quotientSeries A B) +
          ((p 0 * q 1 - p 1 * q 0 : Polynomial k) : PowerSeries k) *
            quotientSeries A B = 0) := by
  sorry

end OMA.S_mo_212117
