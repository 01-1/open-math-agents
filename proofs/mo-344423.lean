import OMAStatements.S_mo_344423
import Mathlib
open OMA.S_mo_344423

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344423.main) := by
  intro h
  obtain ⟨l,L,hl,hlL,hb⟩ := h 2 (by decide) 2 1 (by norm_num) (by norm_num)
  let y : E 2 := EuclideanSpace.single 0 (L+1)
  have ha : 0 < L+1 := by linarith
  have hy : ‖y‖ = L+1 := by simp [y, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos ha]
  have hz : y ≠ 0 := by intro he; rw [he, norm_zero] at hy; linarith
  have hh := (hb y hz 0 1 (by simp) Matrix.PosSemidef.one).2
  simp [G, hy, Matrix.trace_one] at hh
  linarith
