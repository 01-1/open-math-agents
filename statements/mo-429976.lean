import Mathlib
/-! # Very slow continued fraction convergence
https://mathoverflow.net/questions/429976 -/
namespace OMA.S_mo_429976
open Filter Topology
/-- Continuants for the truncation ending at the nth unit partial denominator. -/
def cont (b : ℕ → ℝ) (x y : ℝ) : ℕ → ℝ
| 0 => x
| 1 => y
| n+2 => cont b x y (n+1) + b (n+1) * cont b x y n
/-- A convergent power series at reciprocal infinity, with prescribed first coefficients. -/
def Nice (b : ℕ → ℝ) : Prop := ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ ∀ᶠ n : ℕ in atTop, b n = -1/4 - 1/(16*(n:ℝ)^2) + (1/(n:ℝ))^3 * f (1/(n:ℝ))
theorem main : ∀ b : ℕ → ℝ, Nice b → (∀ n, b n ≠ 0) → (∀ n, cont b 1 1 n ≠ 0) → ∃ S c : ℝ, c ≠ 0 ∧ Tendsto (fun n => cont b 1 (1+b 0) n / cont b 1 1 n) atTop (𝓝 S) ∧ Tendsto (fun n : ℕ => Real.log n * (S - cont b 1 (1+b 0) n / cont b 1 1 n)) atTop (𝓝 c) := by sorry
end OMA.S_mo_429976
