import Mathlib

/-! # Well-posedness of the transport equation
https://mathoverflow.net/questions/118847

The characteristic through `(x,t)` has initial foot `x*(T-t)/T` for
`w_t + x/(T-t) w_x = 0`. Use the characteristic solution for continuous
data, including its continuous extension at `T`. Is the solution map
continuous for the spatial L² distance, uniformly on `[0,T]`?
-/
namespace OMA.S_mo_118847

noncomputable def evolution (T : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  f (x * (T - t) / T)

noncomputable def dist₂ (f g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0:ℝ)..1, (f x - g x)^2)

theorem main : ∀ T : ℝ, 0 < T → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) → dist₂ f g < δ →
        ∀ t ∈ Set.Icc 0 T, dist₂ (evolution T f t) (evolution T g t) < ε := by
  sorry

end OMA.S_mo_118847
