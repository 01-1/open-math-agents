import Mathlib

/-! # Fiber-bundle: continuity of transition maps and inverse in general
Source: https://mathoverflow.net/questions/321453

We formalize the core question: a fiber-preserving homeomorphism of a product
has a continuously varying fiber homeomorphism, and so do its inverses, for
the compact-open subspace topology inherited from `C(F,F)`.
-/
namespace OMA.S_mo_321453

def forget {F : Type*} [TopologicalSpace F] (h : F ≃ₜ F) : C(F,F) := ⟨h,h.continuous⟩

theorem main : ∀ {X F : Type*} [tX : TopologicalSpace X] [TopologicalSpace F]
    (T : (X × F) ≃ₜ (X × F)) (φ : X → F ≃ₜ F),
    (∀ x y, T (x,y) = (x, φ x y)) →
    letI : TopologicalSpace (F ≃ₜ F) := TopologicalSpace.induced forget inferInstance
    Continuous φ ∧ Continuous (fun x => (φ x).symm) := by sorry

end OMA.S_mo_321453
