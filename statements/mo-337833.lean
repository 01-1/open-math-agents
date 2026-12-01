import Mathlib

/-!
# How to deduce the following map between Zariski tangent spaces is surjective?
Source: https://mathoverflow.net/questions/337833

We state the implication for the induced tangent diagram. `k → K` is the
residue field extension at `y = f(x)`, `Y` is the tangent space at `y`,
`Z₁ Z₂` are the tangent subspaces of the closed subschemes, `X` is the
tangent at `x` and `P` is the tangent of the inverse image of `Z₁` there.
`df`, `di`, `dp` are the differentials of `f` and of the projections to `X`
and `Z₁`. Functoriality gives the commuting square in the statement. No
additional property of regular schemes is needed for this implication.
-/
namespace OMA.S_mo_337833

theorem main : ∀ (k K : Type*) [Field k] [Field K] [Algebra k K]
    (Y : Type*) [AddCommGroup Y] [Module k Y] (Z₁ Z₂ : Submodule k Y)
    (X P : Type*) [AddCommGroup X] [Module K X] [AddCommGroup P] [Module K P]
    (df : X →ₗ[K] TensorProduct k K Y) (di : P →ₗ[K] X)
    (dp : P →ₗ[K] TensorProduct k K Z₁),
    df.comp di = (Z₁.subtype.baseChange K).comp dp →
    Submodule.span K (Set.range (((Z₂.mkQ.comp Z₁.subtype).baseChange K).comp dp)) = ⊤ →
    Function.Surjective dp →
    Function.Surjective ((Z₂.mkQ.baseChange K).comp df) := by
  sorry

end OMA.S_mo_337833
