import Mathlib
/-! # The augmentation filtration on a group ring
https://mathoverflow.net/questions/235835 -/
namespace OMA.S_mo_235835
noncomputable section
variable (G : Type*) [Group G]
abbrev R := MonoidAlgebra ℚ G
noncomputable def aug : R G →+* ℚ := (MonoidAlgebra.lift ℚ ℚ G 1).toRingHom
abbrev I := RingHom.ker (aug G)
abbrev J (n : ℕ) := I G ^ (n+1)
abbrev Q (n : ℕ) := R G ⧸ J G n
noncomputable def eps (n : ℕ) : Q G n →+* ℚ := Ideal.Quotient.lift _ (aug G) (fun _ hx => Ideal.pow_le_self (I := I G) (Nat.succ_ne_zero n) hx)
noncomputable def down (n : ℕ) : Q G (n+1) →+* Q G n := Ideal.Quotient.factor
  (Ideal.pow_le_pow_right (I := I G) (m := n+1) (n := n+2) (by omega))
noncomputable def limRing : Subring (∀ n, Q G n) where
  carrier := {x | ∀ n, down G n (x (n+1)) = x n}
  one_mem' := fun _ => map_one _
  zero_mem' := fun _ => map_zero _
  add_mem' := fun ha hb n => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
  mul_mem' := fun ha hb n => (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha n) (hb n))
  neg_mem' := fun ha n => (map_neg _ _).trans (congrArg Neg.neg (ha n))
theorem main : (∀ n (f : Q G n ≃+* Q G n) x, eps G n (f x) = 0 ↔ eps G n x = 0) ∧
  (∀ (f : limRing G ≃+* limRing G) x, (∀ n, eps G n ((f x).val n) = 0) ↔ ∀ n, eps G n (x.val n) = 0) := by sorry
end
end OMA.S_mo_235835
