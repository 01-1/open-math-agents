import OMAStatements.S_mo_191863
import Mathlib

open OMA.S_mo_191863

theorem OMA.solution : type_of% @OMA.S_mo_191863.main := by
  intro digest
  by_contra! h
  have hi : Function.Injective (hashToScalar digest) := by
    intro x y e
    by_contra ne
    exact h x y ne e
  have hs := (Finite.injective_iff_surjective.mp hi)
  have hlt : order < 2^256 := by norm_num [order]
  obtain ⟨x, hx⟩ := hs ⟨order, hlt⟩
  have he := congrArg Fin.val hx
  change (digest x).val % order = order at he
  have := Nat.mod_lt (digest x).val (show 0 < order by norm_num [order])
  omega
