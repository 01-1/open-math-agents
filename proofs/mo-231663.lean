import OMAStatements.S_mo_231663
import Mathlib
open OMA.S_mo_231663 Metric Set
private abbrev V := E 2
private noncomputable def u (x : V) : ℝ := (1 - ‖x‖^2)/4
private lemma sm : ContDiff ℝ 2 u := by
  unfold u
  have h : ContDiff ℝ 2 (fun x : V => ‖x‖^2) := contDiff_norm_sq ℝ
  fun_prop
private lemma line (a b : ℝ) : deriv (deriv (fun t : ℝ => (1-(a+2*b*t+t^2))/4)) 0 = -(1/2 : ℝ) := by
  have h : deriv (fun t : ℝ => (1-(a+2*b*t+t^2))/4) = fun t => (0-(0 + (2*b*1) + 2*t))/4 := by
    funext t
    convert (((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul (2*b))).add ((hasDerivAt_id t).pow 2))).div_const 4).deriv using 1 <;> simp
  rw [h]
  convert (((hasDerivAt_const (0:ℝ) (0:ℝ)).sub ((hasDerivAt_const 0 (0+2*b*1)).add ((hasDerivAt_id (0:ℝ)).const_mul 2))).div_const 4).deriv using 1 <;> norm_num
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231663.main) := by
  intro H
  have hh := H 2 (by decide) (ball (0:V) 1) isOpen_ball isBounded_ball (convex_ball _ _ |>.isConnected (nonempty_ball.mpr zero_lt_one)) 1 zero_lt_one u sm.contDiffOn sm.continuous.continuousOn
  have p : ∀ x ∈ ball (0:V) 1, lap u x = -1 := by
    intro x _
    have he (i : Fin 2) : ‖(EuclideanSpace.single i (1:ℝ) : V)‖ = 1 := by simp
    have f (i : Fin 2) : (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) = fun t => (1-(‖x‖^2+2*(@inner ℝ V _ x (EuclideanSpace.single i 1))*t+t^2))/4 := by
      funext t
      rw [u, norm_add_sq_real, real_inner_smul_right, norm_smul, he]
      simp [Real.norm_eq_abs, sq_abs] <;> ring
    simp only [lap, f, line, Fin.sum_univ_two]
    norm_num
  have b : ∀ x ∈ frontier (ball (0:V) 1), u x = 0 := by
    intro x hx
    rw [frontier_ball 0 (by norm_num : (1:ℝ) ≠ 0), mem_sphere, dist_zero_right] at hx
    simp [u,hx]
  have z := hh p b 0 (mem_ball_self zero_lt_one)
  have low : (1:ℝ) ≤ infDist (0:V) (frontier (ball 0 1)) := by
    rw [frontier_ball 0 (by norm_num : (1:ℝ) ≠ 0)]
    have hne : (sphere (0:V) 1).Nonempty := by
      refine ⟨EuclideanSpace.single 0 1, ?_⟩
      simp [mem_sphere]
    apply (le_infDist hne).2
    intro y hy
    rw [mem_sphere] at hy
    simpa [dist_comm] using (le_of_eq hy.symm)
  norm_num [u] at z
  linarith
