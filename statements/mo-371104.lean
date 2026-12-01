import Mathlib
/-! # Weak relaxation of a strongly lower semi-continuous functional
https://mathoverflow.net/questions/371104 -/
namespace OMA.S_mo_371104

/-- Supremum of the infima over open neighborhoods. -/
noncomputable def neighborhoodFormula {Y : Type*} [TopologicalSpace Y] (f : Y → EReal) (x : Y) : EReal :=
  ⨆ U : {U : Set Y // IsOpen U ∧ x ∈ U}, ⨅ y : U.val, f y.val

theorem main : ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (F : X → EReal), LowerSemicontinuous F →
    let f : WeakSpace 𝕜 X → EReal := fun x => F x
    let R := neighborhoodFormula f
    LowerSemicontinuous R ∧ R ≤ f ∧ ∀ g : WeakSpace 𝕜 X → EReal, LowerSemicontinuous g → g ≤ f → g ≤ R := by sorry
end OMA.S_mo_371104
