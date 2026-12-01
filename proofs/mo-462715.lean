import OMAStatements.S_mo_462715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  intro p n inst hp E grp hexp i q hi he s hs hs0 γ hγ
  letI : Module (ZMod p) E := AddCommGroup.zmodModule hexp
  let Q : E →ₗ[ZMod p] (Fin n → ZMod p) := q.toZModLinearMap p
  have sur : Q.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨s x, ?_⟩
    exact hs x
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective Q sur
  have ht' (x : Fin n → ZMod p) : q (t.toFun x) = x := LinearMap.congr_fun ht x
  have lift (x) : ∃ a, i a = s x - t.toFun x := by
    change s x - t.toFun x ∈ i.range
    rw [he, AddMonoidHom.mem_ker, map_sub, hs, ht', sub_self]
  choose b hb using lift
  refine ⟨b, ?_, ?_⟩
  · apply hi
    have h0 : t.toFun 0 = 0 := t.map_zero
    rw [hb 0, hs0, h0, sub_zero, i.map_zero]
  · intro x y
    apply hi
    have ha : t.toFun (x+y) = t.toFun x + t.toFun y := t.map_add x y
    rw [hγ, map_sub, map_add, hb, hb, hb, ha]
    abel
