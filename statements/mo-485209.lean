import Mathlib

/-! # Solution to delay differential equation with periodic modulation?
https://mathoverflow.net/questions/485209

Finite integrating-factor quadratures by the method of steps. -/
namespace OMA.S_mo_485209
open Complex
noncomputable section

def phase (Ω t : ℝ) : ℂ := ∫ x in (0:ℝ)..t, I * (Real.cos (Ω*x) : ℂ)

def drive (k t : ℝ) : ℂ := exp (I * (k:ℂ) * (t:ℂ))

def approx (Ω k d : ℝ) (Γ : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | n+1 => fun t => exp (-phase Ω t) * ∫ s in (0:ℝ)..t,
      exp (phase Ω s) * (drive k s - Γ * approx Ω k d Γ n (max (s-d) 0))

theorem main : ∀ (Ω k d : ℝ) (Γ : ℂ), 0 < d → ∃ f : ℝ → ℂ,
    f 0 = 0 ∧ (∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ n*d → f t = approx Ω k d Γ n t) ∧
    ∀ t ≥ 0, HasDerivWithinAt f
      (-I * (Real.cos (Ω*t) : ℂ) * f t - (if d ≤ t then Γ * f (t-d) else 0) + drive k t)
      (Set.Ici 0) t := by sorry
end
end OMA.S_mo_485209
