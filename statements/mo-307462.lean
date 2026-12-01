import Mathlib

/-! # Isomorphism of functors from isomorphism of their endomorphisms
Source: https://mathoverflow.net/questions/307462
-/
namespace OMA.S_mo_307462
open CategoryTheory Limits

theorem main : ∀ (C : Type 1) [Category.{0} C] [HasLimitsOfSize.{0,0} C]
    [HasColimitsOfSize.{0,0} C] (F G : C ⥤ Type)
    [PreservesLimitsOfSize.{0,0} F] [PreservesColimitsOfSize.{0,0} F]
    [PreservesLimitsOfSize.{0,0} G] [PreservesColimitsOfSize.{0,0} G],
    Nonempty (End F ≃* End G) → Nonempty (F ≅ G) := by sorry
end OMA.S_mo_307462
