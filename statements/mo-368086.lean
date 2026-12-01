import Mathlib
/-! # Non-abelian representations and their induced abelian representations
https://mathoverflow.net/questions/368086

A presentation criterion: a representation of a group G lifts through the outer-action map precisely when compatible lifts of the presentation generators exist and satisfy the relators modulo inner automorphisms.
-/
namespace OMA.S_mo_368086
variable {H : Type*} [Group H]
abbrev Inn (H : Type*) [Group H] := (MulAut.conj (G := H)).range
instance : (Inn H).Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ a
  refine ⟨a x, ?_⟩
  ext y
  change a x * y * (a x)⁻¹ = a (x * (a.symm y) * x⁻¹)
  simp
abbrev Outer (H : Type*) [Group H] := MulAut H ⧸ Inn H

theorem main :
    ∀ {G X : Type*} [Group G] (hn : ∃ a b : H, a*b ≠ b*a)
    (q : FreeGroup X →* G) (hq : Function.Surjective q) (R : Set (FreeGroup X))
    (hR : Subgroup.normalClosure R = q.ker)
    (p : Outer H →* MulAut (Abelianization H))
    (hp : ∀ (a : MulAut H) (h : H), p (QuotientGroup.mk' (Inn H) a) (Abelianization.of h) = Abelianization.of (a h))
    (ρ : G →* MulAut (Abelianization H)),
    (∃ σ : G →* Outer H, p.comp σ = ρ) ↔
    ∃ A : X → MulAut H,
      (∀ x h, Abelianization.of (A x h) = ρ (q (FreeGroup.of x)) (Abelianization.of h)) ∧
      ∀ r ∈ R, FreeGroup.lift A r ∈ Inn H := by sorry
end OMA.S_mo_368086
