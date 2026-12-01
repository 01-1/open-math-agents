import Mathlib
/-! # Deduce global estimate from scaling-invariant local estimate
https://mathoverflow.net/questions/152938

Necessary interval case of the proposed estimate: take the Euclidean open interval as the manifold. Its intrinsic balls are intersections with ordinary balls, volume is length, and a smooth one-form is f(t) dt with norm |f(t)|. Here q=n=1, so the scaling factor is one. We even restrict to integrable forms. -/
namespace OMA.S_mo_152938
open Set MeasureTheory

theorem main : ∀ a b : ℝ, a < b → ∀ H : ℝ, 0 < H → ∃ C : ℝ,
  ∀ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Ioo a b) → IntegrableOn f (Ioo a b) →
  (∀ x ∈ Ioo a b, ∃ δ > (0:ℝ), ∀ r, 0 < r → r < δ →
    (∫ t in Ioo a b ∩ Metric.ball x r, |f t|) < H) →
  (∫ t in Ioo a b, |f t|) < C := by sorry
end OMA.S_mo_152938
