import FormalConjectures.ErdosProblems.«1048»

open Polynomial Erdos1043 Metric

theorem OMA.solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two_is_best := by
  intro n hn
  have hlevel : levelSet ((X : ℂ[X]) ^ n) = closedBall (0 : ℂ) 1 := by
    ext z
    change ‖((X : ℂ[X]) ^ n).eval z‖ ≤ 1 ↔ dist z 0 ≤ 1
    rw [Polynomial.eval_pow, Polynomial.eval_X, norm_pow, dist_zero_right]
    exact pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)
  rw [hlevel, isPreconnected_closedBall.connectedComponentIn (by simp),
    ← ENNReal.ofReal_toReal isBounded_closedBall.ediam_ne_top, ← diam]
  norm_num [diam_closedBall_eq]
