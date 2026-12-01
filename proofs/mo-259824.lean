import OMAStatements.S_mo_259824

namespace OMA.X_mo_259824

open DihedralGroup

private def rotation (i : ZMod 4) : Equiv.Perm (ZMod 4) where
  toFun x := x + i
  invFun x := x - i
  left_inv x := add_sub_cancel_right x i
  right_inv x := sub_add_cancel x i

private def reflection (i : ZMod 4) : Equiv.Perm (ZMod 4) where
  toFun x := -x - i
  invFun x := -x - i
  left_inv x := by ring
  right_inv x := by ring

private def perm : DihedralGroup 4 → Equiv.Perm (ZMod 4)
  | r i => rotation i
  | sr i => reflection i

private def actionHom : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun := perm
  map_one' := by
    ext x
    change (x : ZMod 4) + 0 = x
    simp
  map_mul' g h := by
    change perm (g * h) = perm g * perm h
    ext x
    cases g <;> cases h <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, Equiv.Perm.mul_apply, perm,
        rotation, reflection, Equiv.coe_fn_mk] <;> abel

end OMA.X_mo_259824

open OMA.X_mo_259824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro h
  have ht (a b : Fin 4) : ∃ g ∈ actionHom.range, g a = b := by
    let d : DihedralGroup 4 := DihedralGroup.r ((b : ZMod 4) - (a : ZMod 4))
    refine ⟨actionHom d, ⟨d, rfl⟩, ?_⟩
    change (a : ZMod 4) + ((b : ZMod 4) - a) = b
    abel
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  have hnil := (hp.of_surjective actionHom.rangeRestrict actionHom.rangeRestrict_surjective).isNilpotent
  have hs : (actionHom (DihedralGroup.sr 0)).IsSwap := by
    refine ⟨1, 3, by decide, ?_⟩
    decide +kernel
  exact h 4 actionHom.range ht hnil _ ⟨_, rfl⟩ hs
