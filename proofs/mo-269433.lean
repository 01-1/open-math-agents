import OMAStatements.S_mo_269433
import Mathlib
open OMA.S_mo_269433 Filter
open scoped Topology
private lemma rho_one (x : Vec 1) : rho x = |x 0| := by simp [rho, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
private lemma coord_pos (x : Vec 1) (hx : 0 < x 0) : dCoord 0 rho x = 1 := by
  unfold dCoord
  simp only [rho_one, Function.update_self]
  have he : (fun s : ℝ => |s|) =ᶠ[𝓝 (x 0)] id := by
    filter_upwards [lt_mem_nhds hx] with s hs using abs_of_pos hs
  rw [he.deriv_eq]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269433.main) := by
  intro h
  obtain ⟨a,b,H⟩ := h 1 (by decide) 1 3 (by norm_num) (by norm_num)
  let m := a+b+1
  let A : OMA.S_mo_269433.Field 1 := fun x _ _ => 2 + Real.sin (m * (x 0 - 1))
  have ha (x : Vec 1) : 1 ≤ A x 0 0 := by dsimp [A]; linarith [Real.neg_one_le_sin (m*(x 0-1))]
  have hb (x : Vec 1) : A x 0 0 ≤ 3 := by dsimp [A]; linarith [Real.sin_le_one (m*(x 0-1))]
  specialize H A (by intro i j; dsimp [A]; fun_prop) (by intros; rfl) ?_ ?_
  · intro x v w
    simp only [form, Fin.sum_univ_one, rho_one]
    calc
      _ ≤ |v 0 * A x 0 0 * w 0| := le_abs_self _
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ A x 0 0 by linarith [ha x])]; nlinarith [mul_nonneg (sub_nonneg.mpr (hb x)) (mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (w 0)))]
  · intro x v
    simp only [rho_one, sq_abs, one_mul, form, Fin.sum_univ_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha x)) (sq_nonneg (v 0))]
  let p : Vec 1 := fun _ => 1
  have hp : p ≠ 0 := by intro e; simpa [p] using congrFun e 0
  have H' := H p hp
  have hop : op A rho p = m := by
    simp only [op, Fin.sum_univ_one, dCoord]
    change deriv (fun s => A (Function.update p 0 s) 0 0 * dCoord 0 rho (Function.update p 0 s)) 1 = m
    have e : (fun s => A (Function.update p 0 s) 0 0 * dCoord 0 rho (Function.update p 0 s)) =ᶠ[𝓝 (1:ℝ)] (fun s => 2 + Real.sin (m*(s-1))) := by
      filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with s hs
      rw [coord_pos _ (by simpa using hs), mul_one]
      simp [A]
    rw [e.deriv_eq]
    have d := (((hasDerivAt_id (1:ℝ)).sub_const 1).const_mul m).sin.const_add 2
    simpa using d.deriv
  rw [hop, rho_one] at H'
  simp [p,m] at H'
  linarith
