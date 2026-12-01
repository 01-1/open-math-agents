import OMAStatements.S_mo_352607
import Mathlib

open OMA.S_mo_352607

theorem OMA.solution : type_of% @OMA.S_mo_352607.main := by
  intro I _ D _ _
  let q := QuotientAddGroup.mk' (boundary D).range
  constructor
  · intro h
    obtain ⟨i, _, _⟩ := h 0
    refine ⟨⟨i⟩, ?_⟩
    intro i j x y
    obtain ⟨k, z, hz⟩ := h (q (DirectSum.of (diag D) i x + DirectSum.of (diag D) j y))
    exact ⟨k, z, QuotientAddGroup.eq_iff_sub_mem.mp hz.symm⟩
  · rintro ⟨⟨i₀⟩, h⟩ c
    refine QuotientAddGroup.induction_on c ?_
    intro a
    change ∃ i x, q (DirectSum.of (diag D) i x) = q a
    induction a using DirectSum.induction_on with
    | zero => exact ⟨i₀, 0, by simp⟩
    | of i x => exact ⟨i, x, rfl⟩
    | add a b ha hb =>
      obtain ⟨i, x, hx⟩ := ha
      obtain ⟨j, y, hy⟩ := hb
      obtain ⟨k, z, t, ht⟩ := h i j x y
      refine ⟨k, z, ?_⟩
      have hh : q (DirectSum.of (diag D) i x + DirectSum.of (diag D) j y) = q (DirectSum.of (diag D) k z) := QuotientAddGroup.eq_iff_sub_mem.mpr ⟨t, ht⟩
      rw [← hh, map_add, hx, hy, map_add]
