import Mathlib

/-! # Stability test for LTV systems by differential Lyapunov inequalities
Source: https://mathoverflow.net/questions/407148

Do the coefficient bounds alone guarantee decay? The block ODE is written
componentwise for position and velocity; the two matrix bounds are tested
on arbitrary real vectors. -/
namespace OMA.S_mo_407148
open Filter Topology

theorem main : ∀ (n : ℕ), 0 < n → ∀ γ α β : ℝ, 0 < γ → 0 < α → α ≤ β →
    ∀ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, ContDiffOn ℝ 1 (fun t => M t i j) (Set.Ici 0)) →
    (∀ t ≥ 0, (M t).IsSymm) →
    (∀ t ≥ 0, ∀ z : Fin n → ℝ,
      α * (∑ i, z i ^ 2) ≤ ∑ i, z i * ((M t).mulVec z) i) →
    (∀ t ≥ 0, ∀ z : Fin n → ℝ,
      (∑ i, z i * ((M t).mulVec z) i) ≤ β * ∑ i, z i ^ 2) →
    ∀ q v : ℝ → Fin n → ℝ,
      (∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s => q s i) (v t i) (Set.Ici 0) t) →
      (∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun s => v s i)
        (-γ * ((M t).mulVec (q t)) i - γ * v t i) (Set.Ici 0) t) →
      Tendsto q atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by sorry
end OMA.S_mo_407148
