import OMAStatements.S_mo_277997
import Mathlib

open OMA.S_mo_277997

private def fixedEquiv {σ : Type} (k : σ → ℕ) {n : ℕ} (p : Equiv.Perm (Fin n)) : MulAction.fixedBy (Structures k n) p ≃ (Cycles k p → Bool) where
  toFun A := Quot.lift A.val (by
    intro x y h
    subst y
    have e := congrFun (MulAction.mem_fixedBy.mp A.property) (permute p x)
    change A.val (permute p⁻¹ (permute p x)) = A.val (permute p x) at e
    simpa [permute] using e)
  invFun f := ⟨fun x => f (Quot.mk _ x), by
    apply MulAction.mem_fixedBy.mpr
    funext x
    change f (Quot.mk _ (permute p⁻¹ x)) = f (Quot.mk _ x)
    apply congrArg f
    apply Quot.sound
    simp [permute]⟩
  left_inv A := rfl
  right_inv f := by funext x; induction x using Quot.ind; rfl

theorem OMA.solution : type_of% @OMA.S_mo_277997.main := by
  classical
  intro σ k hk n
  constructor
  · intro h
    letI := Fintype.ofFinite (Slots k n)
    letI := Fintype.ofFinite (Types k n)
    letI (p : Equiv.Perm (Fin n)) := Fintype.ofFinite (Cycles k p)
    letI (p : Equiv.Perm (Fin n)) := Fintype.ofFinite (MulAction.fixedBy (Structures k n) p)
    have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n)) (Structures k n)
    have hF (p : Equiv.Perm (Fin n)) : Fintype.card (MulAction.fixedBy (Structures k n) p) = 2 ^ Nat.card (Cycles k p) := by
      rw [Fintype.card_congr (fixedEquiv k p), Fintype.card_fun, Fintype.card_bool, Nat.card_eq_fintype_card]
    rw [← Finset.sum_congr rfl (fun p _ => hF p), hB, Fintype.card_perm, Fintype.card_fin, Nat.mul_div_cancel _ (Nat.factorial_pos _), Nat.card_eq_fintype_card]
  · intro h
    let G := Equiv.Perm (Fin n)
    let Q := Types k n
    let A := Structures k n
    have hs : Function.Surjective (fun z : G × Q => z.1 • z.2.out) := by
      intro a
      let q : Q := Quotient.mk _ a
      have eqn : Quotient.mk (MulAction.orbitRel G A) a = Quotient.mk _ q.out := q.out_eq.symm
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact eqn))
      exact ⟨⟨g,q⟩, hg⟩
    have hA : Cardinal.mk A = 2 ^ Cardinal.mk (Slots k n) := by simp [A, Structures]
    have ha : Infinite A := by dsimp [A, Structures]; infer_instance
    have hq : Infinite Q := by
      by_contra! hf
      letI : Finite Q := hf
      haveI : Finite A := Finite.of_surjective (fun z : G × Q => z.1 • z.2.out) hs
      exact not_finite A
    letI : Infinite Q := hq
    have hle : Cardinal.mk G ≤ Cardinal.mk Q := le_trans (Cardinal.mk_lt_aleph0.le) (Cardinal.aleph0_le_mk Q)
    rw [← hA]
    apply le_antisymm Cardinal.mk_quotient_le
    calc Cardinal.mk A ≤ Cardinal.mk (G × Q) := Cardinal.mk_le_of_surjective hs
         _ ≤ Cardinal.mk Q * Cardinal.mk Q := by simpa [Cardinal.mk_prod] using mul_le_mul_left hle (Cardinal.mk Q)
         _ = Cardinal.mk Q := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk Q)
