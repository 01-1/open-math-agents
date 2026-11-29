import FormalConjectures.OptimizationConstants.«7a»
import Mathlib.Topology.Instances.Irrational

/-! Dirichlet approximations and the separation of bounded-denominator rationals. -/

open Filter Set

theorem OMA.solution : type_of% @Constant7a.two_le_irrationalityExponent := by
  intro x hx
  refine le_sSup ⟨2, ?_, by norm_num⟩
  norm_num
  refine ⟨1, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    (hx.eventually_forall_le_dist_cast_rat_of_den_le N)
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show x < x + δ / 2 by linarith)
  obtain ⟨q, hq, hqr⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational hx r
  have hs : |x - (q : ℝ)| < δ / 2 := hqr.trans (by rw [abs_of_neg (by linarith)]; linarith)
  have hn : N < q.den := by
    by_contra! hn
    have := h (by simpa [Real.dist_eq] using (show |δ / 2| < δ by rw [abs_of_pos (by positivity)]; linarith)) q hn
    rw [Real.dist_eq] at this
    linarith
  exact ⟨q.den, hn.le, q.num, by rw [← Rat.cast_def]; exact hx.ne_rat q,
    by simpa [← Rat.cast_def] using hq⟩
