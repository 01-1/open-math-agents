import OMAStatements.S_oeis_a386538
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a386538

private def shiftedVertices : List Point :=
  [(-6, -3), (-3, -6), (3, -6), (5, -5), (7, -1), (7, 1),
   (6, 4), (4, 6), (1, 7), (-1, 7), (-3, 6), (-6, 3)]

private theorem inShiftedCircle (p : Point) (hp : p ∈ shiftedVertices) :
    ((p.1 : ℝ) - 1 / 4) ^ 2 + ((p.2 : ℝ) - 1 / 8) ^ 2 ≤ (7 : ℝ) ^ 2 := by
  simp [shiftedVertices] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem twiceAreaShifted : area2 shiftedVertices = 278 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem twiceAreaCentered : area2 (centered 7) = 276 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386538.main) := by
  intro H
  have h := H 7 (1 / 4) (1 / 8) shiftedVertices inShiftedCircle
  rw [twiceAreaShifted, twiceAreaCentered] at h
  norm_num at h
