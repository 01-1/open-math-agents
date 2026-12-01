import OMAStatements.S_mo_281354
import Mathlib

open OMA.S_mo_281354 Metric

theorem OMA.solution : type_of% @OMA.S_mo_281354.main := by
  intro N hN c b hb f M hM h x hx
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
  let g : ContDiffBump x := ⟨e / 4, e / 2, by positivity, by linarith⟩
  refine ⟨e / 8, by positivity, M * sSup ((fun z => |lap (g : Space N → ℝ) z|) '' ball c b), ?_⟩
  intro y hy hyB
  have hyx := mem_ball.mp hy
  apply h y hyB (e / 8) (3 * e / 4) (by positivity) (by linarith) _ g g.contDiff (fun _ => g.nonneg)
  · rw [g.tsupport_eq]
    intro z hz
    have hz' : dist z x ≤ e / 2 := mem_closedBall.mp hz
    exact mem_ball.mpr (by linarith [dist_triangle z x y, dist_comm x y])
  · intro z hz
    apply g.one_of_mem_closedBall
    change dist z x ≤ e / 4
    have hz' := mem_closedBall.mp hz
    linarith [dist_triangle z y x]
  · intro z hz
    apply hsub
    have hz' := mem_closedBall.mp hz
    exact mem_ball.mpr (by linarith [dist_triangle z y x])
