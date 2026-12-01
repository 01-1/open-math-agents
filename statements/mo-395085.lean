import Mathlib

/-! # Infinite sum of iterated integrals of matrix products
Source: https://mathoverflow.net/questions/395085
-/

namespace OMA.S_mo_395085

open Filter Set
open scoped Topology Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2)

noncomputable def N (x : ℝ) : Mat ℝ :=
  !![0, 1 / x; 1 / (2 * (x - 1)^2), 0]

/-- Integrate over `a ≤ xₙ ≤ ⋯ ≤ x₁ ≤ b`, keeping the order of the
variables as arguments of the integrand. Integrate matrices entrywise. -/
noncomputable def nested (a : ℝ) : (n : ℕ) → ℝ →
    ((Fin n → ℝ) → Mat ℝ) → Mat ℝ
  | 0, _, F => F Fin.elim0
  | n + 1, b, F => Matrix.of fun i j =>
      ∫ x in a..b, nested a n x (fun xs => F (Fin.cons x xs)) i j

/-- The question's `Mσ`, with every lower endpoint cut off at `a`. -/
noncomputable def cutoff {n : ℕ} (σ : Equiv.Perm (Fin n)) (a z : ℝ) : Mat ℝ :=
  nested a n z fun xs => (List.ofFn fun k => N (xs (σ k))).prod

/-- Count adjacent descents; `Fin n` uses the same ordering as `1,…,n`. -/
noncomputable def descents {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter fun i : Fin n => σ i.castSucc > σ i.succ).card

noncomputable def weight {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  (-Complex.I / (Real.sqrt 2 : ℂ)) ^ (n + 1) * (-1) ^ descents σ /
    ((n + 1 : ℕ) * n.choose (descents σ) : ℕ)

/-- No complex matrix can be the sum in the question as an ordinary series
of improper integrals, even on the real interval `0 < z < 1`. Such a sum
would require a family of finite cutoff limits `Mσ` for every positive
order and permutation, followed by the stated weighted series. The natural
index `n` below represents order `n + 1`. This does not take a cutoff limit
*after* summing the series. -/
theorem main : ∀ z : ℝ, 0 < z → z < 1 →
    ¬ ∃ (M : (n : ℕ) → Equiv.Perm (Fin (n + 1)) → Mat ℝ) (Ω : Mat ℂ),
      (∀ n σ, Tendsto (fun a : ℝ => cutoff σ a z) (𝓝[>] (0 : ℝ)) (𝓝 (M n σ))) ∧
      HasSum (fun n : ℕ => ∑ σ : Equiv.Perm (Fin (n + 1)),
        weight σ • (M n σ).map Complex.ofReal) Ω := by sorry

end OMA.S_mo_395085
