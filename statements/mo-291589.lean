import Mathlib

/-! # Question about Corollary 7.3 from Silverman's The Arithmetic of Elliptic Curves
https://mathoverflow.net/questions/291589

Work with a common prolongation `w` on the algebraic closure, restricting it to
both base fields. The argument works for any base valued field. The action may
be any representation, in particular the one on the Tate module.
-/
namespace OMA.S_mo_291589

variable {K C Γ : Type*} [Field K] [Field C] [Algebra K C] [LinearOrderedCommGroupWithZero Γ]

/-- Automorphisms preserving the valuation and inducing the identity on residues. -/
def inertia (K : Type*) [Field K] [Algebra K C] (w : Valuation C Γ) : Subgroup (Gal(C/K)) where
  carrier := {σ | (∀ x, w (σ x) = w x) ∧ ∀ x, w x ≤ 1 → w (σ x - x) < 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha,ia⟩ ⟨hb,ib⟩
    constructor
    · intro x; simp [AlgEquiv.mul_apply, ha, hb]
    · intro x hx
      change w (a (b x) - x) < 1
      have h := ia (b x) (by rwa [hb])
      calc
        w (a (b x) - x) = w ((a (b x) - b x) + (b x - x)) := by congr 1; ring
        _ ≤ _ := w.map_add _ _
        _ < 1 := max_lt h (ib x hx)
  inv_mem' := by
    rintro a ⟨ha,ia⟩
    have hi (x : C) : w (a.symm x) = w x := by simpa using (ha (a.symm x)).symm
    refine ⟨hi, ?_⟩
    intro x hx
    have h := ia (a.symm x) (by rwa [hi])
    change w (a.symm x - x) < 1
    rw [← neg_sub x (a.symm x), w.map_neg]
    simpa using h

/-- Inside inertia over K, inertia over L consists of the same residue-trivial
 automorphisms which additionally fix every element of L. -/
def overInertia (w : Valuation C Γ) (L : IntermediateField K C) : Subgroup (inertia K w) :=
  L.fixingSubgroup.subgroupOf (inertia K w)

theorem main :
    ∀ (K C Γ : Type*) [Field K] [Field C] [Algebra K C]
      [LinearOrderedCommGroupWithZero Γ] [IsAlgClosure K C]
      (w : Valuation C Γ) (L : IntermediateField K C)
      [FiniteDimensional K L] [IsGalois K L],
    ∃ hn : (overInertia w L).Normal,
      Finite ((inertia K w) ⧸ overInertia w L) ∧
      ∀ (A : Type*) [Group A] (ρ : inertia K w →* A), overInertia w L ≤ ρ.ker →
        ∃ f : ((inertia K w) ⧸ overInertia w L) →* A,
          ρ = f.comp (QuotientGroup.mk' (overInertia w L)) := by sorry

end OMA.S_mo_291589
