import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Estimates of exponential polynomials

Source: https://mathoverflow.net/questions/28098

In *Local estimates for exponential polynomials and their applications to inequalities of the
uncertainty principle type*, Nazarov proves that for an exponential polynomial
$p(t) = \sum_{k=1}^N c_k e^{i \lambda_k t}$ on an interval $I$ and a subset $E \subset I$,
$$\sup_{t \in I} |p(t)| \le \left(\frac{A \mu(I)}{\mu(E)}\right)^{N-1} \sup_{t \in E} |p(t)|,$$
and remarks that the same estimate extends to generalized exponential polynomials
$p(t) = \sum_{k=1}^n q_k(t) e^{i \lambda_k t}$ with algebraic polynomials $q_k$ of degree $\le d_k$
and $N = \sum_{k=1}^n (d_k + 1)$ by an approximation argument.

This formalizes that deduction: assuming Nazarov's estimate holds on a bounded interval $I = [a, b]$
and measurable subset $E \subseteq I$ of positive Lebesgue measure for all simple exponential
polynomials of $N = \sum_{k=1}^n (d_k + 1)$ distinct real frequencies, it also holds for all
generalized exponential polynomials $p(t) = \sum_{k=1}^n q_k(t) e^{i \lambda_k t}$ with
$\deg q_k \le d_k$ and distinct real frequencies $\lambda_k$.
-/

namespace OMA.S_mo_28098

/-- A simple exponential polynomial $\sum_{r=1}^N c_r e^{i \mu_r t}$. -/
noncomputable def simpleExpPoly {N : ℕ} (c : Fin N → ℂ) (μ : Fin N → ℝ) (t : ℝ) : ℂ :=
  ∑ r : Fin N, c r * Complex.exp (Complex.I * (μ r : ℂ) * (t : ℂ))

/-- A generalized exponential polynomial $\sum_{k=1}^n q_k(t) e^{i \lambda_k t}$. -/
noncomputable def genExpPoly {n : ℕ} (q : Fin n → Polynomial ℂ) (lam : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑ k : Fin n, (q k).eval (t : ℂ) * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))

/-- The supremum norm $\sup_{t \in S} |f(t)|$. -/
noncomputable def supNorm (f : ℝ → ℂ) (S : Set ℝ) : ℝ :=
  sSup ((fun t => ‖f t‖) '' S)

/-- If Nazarov's estimate holds for simple exponential polynomials of $N = \sum_{k=1}^n (d_k + 1)$
distinct real frequencies on $E \subseteq [a, b]$, then it holds for generalized exponential
polynomials $\sum_{k=1}^n q_k(t) e^{i \lambda_k t}$ with $\deg q_k \le d_k$. -/
theorem main :
    ∀ (a b : ℝ) (_ : a < b)
      (E : Set ℝ) (_ : E ⊆ Set.Icc a b) (_ : 0 < MeasureTheory.volume E)
      (A : ℝ) (_ : 0 < A)
      (n : ℕ) (_ : 0 < n)
      (d : Fin n → ℕ)
      (lam : Fin n → ℝ) (_ : Function.Injective lam)
      (q : Fin n → Polynomial ℂ) (_ : ∀ k, (q k).natDegree ≤ d k),
      let N := ∑ k : Fin n, (d k + 1)
      (∀ (c : Fin N → ℂ) (μ : Fin N → ℝ), Function.Injective μ →
        supNorm (simpleExpPoly c μ) (Set.Icc a b) ≤
          (A * (MeasureTheory.volume (Set.Icc a b)).toReal /
            (MeasureTheory.volume E).toReal) ^ (N - 1) *
          supNorm (simpleExpPoly c μ) E) →
      supNorm (genExpPoly q lam) (Set.Icc a b) ≤
        (A * (MeasureTheory.volume (Set.Icc a b)).toReal /
          (MeasureTheory.volume E).toReal) ^ (N - 1) *
        supNorm (genExpPoly q lam) E := by
  sorry

end OMA.S_mo_28098
