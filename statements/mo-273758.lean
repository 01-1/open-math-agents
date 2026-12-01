import Mathlib

/-! # Existence of a unique cyclic and separating vector in a *-representation

Source: https://mathoverflow.net/questions/273758
-/

namespace OMA.S_mo_273758

/-- Cyclicity means that the represented algebra applied to the vector is dense;
separation means that no nonzero represented operator kills it. -/
def CyclicSeparating {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) : Prop :=
  DenseRange (fun a : A => π a v) ∧ ∀ a : A, π a v = 0 → π a = 0

/-- On a nonzero complex Hilbert space literal uniqueness is impossible. -/
theorem main : ∀ {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), ¬ ∃! v : H, CyclicSeparating π v := by sorry

end OMA.S_mo_273758
