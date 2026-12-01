import OMAStatements.S_mo_236709
import Mathlib

open OMA.S_mo_236709
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_236709.main := by
  classical
  constructor
  · intro X _ n A R a _ hR hp x w c hc hw he
    let f := fun y => R y *ᵥ w
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hx : f x = w := (hp x).2 w he
    let U := {y | f y ≠ 0}
    let v := fun y => (c / ‖f y‖) • f y
    refine ⟨U, v, isOpen_ne_fun hf continuous_const, ?_, ?_, ?_, ?_⟩
    · change f x ≠ 0
      rw [hx, ← norm_ne_zero_iff, hw]; exact hc.ne'
    · have hk : ContinuousOn (fun y => c / ‖f y‖) U :=
        continuousOn_const.div hf.norm.continuousOn fun y hy => norm_ne_zero_iff.mpr hy
      exact hk.smul hf.continuousOn
    · simp [v, hx, hw, hc.ne']
    · intro y hy
      have hn := norm_pos_iff.mpr (show f y ≠ 0 from hy)
      constructor
      · simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hn.ne']
      · dsimp only [v]
        rw [Matrix.mulVec_smul, (hp y).1 w, smul_comm]
  · constructor
    · unfold family
      apply Continuous.matrix_diagonal
      apply continuous_pi
      intro i
      split <;> fun_prop
    · let R : Mat 3 := Matrix.diagonal (fun i => if i = 2 then 0 else 1)
      let e (j : Fin 3) : Vec 3 := Pi.single j 1
      let v := fun t : ℝ => if t = 0 then e 0 else e 1
      have hp (t : ℝ) : Projects (family t) R t := by
        constructor
        · intro z; ext i
          simp only [family,R,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
          split <;> simp
        · intro z hz; ext i
          have h := congrFun hz i
          simp only [family, Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at h
          simp only [R,Matrix.mulVec_diagonal]
          split at * <;> simp_all <;> nlinarith
      have hR (t : ℝ) : R *ᵥ v t = v t := by
        dsimp only [v]; split <;> simp [e,R]
      refine ⟨R,v,fun t => ⟨hp t, ?_, ?_⟩, ?_, ?_⟩
      · simpa only [hR] using (hp t).1 (v t)
      · dsimp only [v]; split <;> simp [e,Pi.norm_single]
      · intro s t
        have h : ‖v s - v t‖ ≤ 1 := by
          apply (pi_norm_le_iff_of_nonneg zero_le_one).2
          intro i
          fin_cases i <;> simp only [Pi.sub_apply, v] <;> split <;> split <;> norm_num [e,Pi.single_apply]
        linarith
      · intro h
        obtain ⟨d, hd, hh⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
        have hd' : 0 < d/2 := half_pos hd
        have hb := hh (x := d/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hd']; linarith)
        rw [dist_eq_norm] at hb
        have hcoord := norm_le_pi_norm (v (d/2) - v 0) 0
        norm_num [v, hd'.ne', e, Pi.single_apply] at hcoord hb
        linarith
