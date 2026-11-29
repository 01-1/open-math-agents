import OMAStatements.S_arxiv_2508_07383
import Mathlib

-- Problem arxiv-2508.07383: for x, y, z >= 1 the numbers 4 p1 + 1, 4 p2 + 1, 4 p3 + 1 all have an
-- Erdos-Straus decomposition 4/a = 1/b + 1/c + 1/d with pairwise distinct positive b, c, d.
-- Upstream: statements/arxiv-2508.07383.lean (declaration OMA.S_arxiv_2508_07383.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Explicit decompositions.
--  * 4 p1 + 1 = (4x - 1) m with m = 4yz - 1. With P = x m (4x - 1):
--      4/((4x - 1) m) = 1/(x m) + 1/(P + 1) + 1/(P (P + 1)).
--  * a = 4 p2 + 1 = 4 z N - 4x + 1 with N = 4xy - x - y. With w = 4yz - z - 1 one has a (w + 1) + z = 4 z N w,
--      so 4/a = 1/(z N) + 1/(z N w) + 1/(a N w).
--  * 4 p3 + 1 = (4x - 3)(8y - 3). With M = 4x - 3:
--      4/(M (8y - 3)) = 1/(2 y M) + 1/(y (8y - 3) M) + 1/(2 y (8y - 3) M).
-- In each case b < c < d.

open OMA.S_arxiv_2508_07383

private theorem es_of (a b c d : ℤ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hbc : b < c) (hcd : c < d)
    (ha : 0 < a) (h : 4 * b * c * d = a * (c * d + b * d + b * c)) : ErdosStrausSolvable a := by
  refine ⟨b, c, d, hb, hc, hd, ne_of_lt hbc, ne_of_lt (hbc.trans hcd), ne_of_lt hcd, ?_⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have h' : (4 : ℚ) * b * c * d = a * (c * d + b * d + b * c) := by exact_mod_cast h
  rw [div_add_div _ _ hb' hc', div_add_div _ _ (mul_ne_zero hb' hc') hd',
    div_eq_div_iff ha' (mul_ne_zero (mul_ne_zero hb' hc') hd')]
  linear_combination h'

private theorem es1 (X m : ℤ) (hX : 1 ≤ X) (hm : 1 ≤ m) : ErdosStrausSolvable ((4 * X - 1) * m) := by
  have hq : 3 ≤ 4 * X - 1 := by linarith
  have hB : 0 < X * m := mul_pos (by linarith) (by linarith)
  have hP3 : X * m * 3 ≤ X * m * (4 * X - 1) := mul_le_mul_of_nonneg_left hq hB.le
  have hP2 : 2 ≤ X * m * (4 * X - 1) := by linarith
  have hPP : 2 * 2 ≤ X * m * (4 * X - 1) * (X * m * (4 * X - 1)) :=
    mul_le_mul hP2 hP2 (by norm_num) (by linarith)
  refine es_of _ (X * m) (X * m * (4 * X - 1) + 1)
    (X * m * (4 * X - 1) * (X * m * (4 * X - 1) + 1)) hB (by linarith)
    (mul_pos (by linarith) (by linarith)) (by linarith) (by linarith)
    (mul_pos (by linarith) (by linarith)) (by ring)

private theorem es3 (Y M : ℤ) (hY : 1 ≤ Y) (hM : 1 ≤ M) : ErdosStrausSolvable (M * (8 * Y - 3)) := by
  have hs : 5 ≤ 8 * Y - 3 := by linarith
  have hT : 0 < Y * M := mul_pos (by linarith) (by linarith)
  have hT5 : Y * M * 5 ≤ Y * M * (8 * Y - 3) := mul_le_mul_of_nonneg_left hs hT.le
  refine es_of _ (2 * Y * M) (Y * (8 * Y - 3) * M) (2 * Y * (8 * Y - 3) * M) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (mul_pos (by linarith) (by linarith)) (by ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07383.main := by
  intro x y z hx hy hz
  have hxy1 : x ≤ x * y := by nlinarith
  have hxy2 : y ≤ x * y := by nlinarith
  have hyz1 : y ≤ y * z := by nlinarith
  have hyz2 : z ≤ y * z := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have e1 : 4 * p1 x y z + 1 = (4 * x - 1) * (4 * y * z - 1) := by
      unfold p1
      ring
    rw [e1]
    exact es1 x (4 * y * z - 1) hx (by linarith)
  · have ea : 4 * p2 x y z + 1 = 4 * z * (4 * x * y - x - y) - 4 * x + 1 := by
      unfold p2
      ring
    have hN : 2 * x ≤ 4 * x * y - x - y := by linarith
    have hNpos : 0 < 4 * x * y - x - y := by linarith
    have hw : 2 ≤ 4 * y * z - z - 1 := by linarith
    have hwpos : 0 < 4 * y * z - z - 1 := by linarith
    have h1 : 1 * (4 * (4 * x * y - x - y) - 1) ≤ z * (4 * (4 * x * y - x - y) - 1) :=
      mul_le_mul_of_nonneg_right hz (by linarith)
    have haz : z < 4 * p2 x y z + 1 := by
      rw [ea]
      linarith
    have hb : 0 < z * (4 * x * y - x - y) := mul_pos (by linarith) hNpos
    have hbw : z * (4 * x * y - x - y) * 2 ≤ z * (4 * x * y - x - y) * (4 * y * z - z - 1) :=
      mul_le_mul_of_nonneg_left hw hb.le
    have hzN : z * (4 * x * y - x - y) < (4 * p2 x y z + 1) * (4 * x * y - x - y) :=
      mul_lt_mul_of_pos_right haz hNpos
    refine es_of _ (z * (4 * x * y - x - y)) (z * (4 * x * y - x - y) * (4 * y * z - z - 1))
      ((4 * p2 x y z + 1) * (4 * x * y - x - y) * (4 * y * z - z - 1)) hb (mul_pos hb hwpos)
      (mul_pos (mul_pos (by linarith) hNpos) hwpos) (by linarith)
      (mul_lt_mul_of_pos_right hzN hwpos) (by linarith) ?_
    unfold p2
    ring
  · have e3 : 4 * p3 x y z + 1 = (4 * x - 3) * (8 * y - 3) := by
      unfold p3
      ring
    rw [e3]
    exact es3 y (4 * x - 3) hy (by linarith)
