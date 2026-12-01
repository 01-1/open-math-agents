import Mathlib

/-! # Effect of dualization of density
Source: https://mathoverflow.net/questions/394504
-/
namespace OMA.S_mo_394504

/-- For a mere subset, one possible relative dual consists of the functions on it
that are restrictions of continuous linear forms on its algebraic span (with
the induced topology). -/
def IsSpanTrace {X : Type*} [AddCommGroup X] [TopologicalSpace X] [Module ℝ X]
    (D : Set X) (f : D → ℝ) : Prop :=
  ∃ g : Submodule.span ℝ D →L[ℝ] ℝ, ∀ d : D,
    g ⟨d.val, Submodule.subset_span d.property⟩ = f d

theorem main : ∀ (X : Type*) [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X],
    (∀ P : Submodule ℝ X, Dense (P : Set X) → ∀ f : P →L[ℝ] ℝ,
      ∃! g : X →L[ℝ] ℝ, g.comp P.subtypeL = f) ∧
    (∀ D : Set X, Dense D → ∀ f : D → ℝ, IsSpanTrace D f ↔
      ∃! g : X →L[ℝ] ℝ, ∀ d : D, g d.val = f d) := by sorry

end OMA.S_mo_394504
