import OMAStatements.S_mo_302636
import Mathlib
open Complex OMA.S_mo_302636

theorem OMA.solution : type_of% @OMA.S_mo_302636.main := by
  intro T hT g f hf hn
  let c : ℝ := 2 * Real.pi / T
  have hc : 0 < c := by dsimp [c]; positivity
  let a : ℂ := -(c : ℂ) * I
  let e (t : ℝ) := exp (a * t)
  have de (t : ℝ) : HasDerivAt e (e t * a) t := by
    simpa [e] using ((hasDerivAt_id (↑t : ℂ)).const_mul a).cexp.comp_ofReal
  have et : e T = 1 := by
    have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have he : a * ↑T = -(2 * ↑Real.pi * I) := by
      dsimp [a,c]; push_cast; field_simp
    simp [e, he, exp_neg, exp_two_pi_mul_I]
  let h (x : ℝ) := g x + c
  let u (x t : ℝ) := e t * f x t
  have hu : Solves h u := by
    intro x t
    obtain ⟨p,q,v,hp,hq,hv,eq⟩ := hf x t
    have hd : deriv (fun y => u y t) = fun y => e t * deriv (fun z => f z t) y := by
      funext y
      obtain ⟨p',q',v',hp',_⟩ := hf y t
      exact deriv_const_mul (e t) hp'.differentiableAt
    refine ⟨e t * p,e t * q,_, hp.const_mul (e t), ?_, (de t).mul hv, ?_⟩
    · rw [hd]; exact hq.const_mul _
    · change -(e t * q) + (↑(g x + c) : ℂ) * (e t * f x t) = I * (e t * a * f x t + e t * v)
      push_cast
      have hi : I * a = (c : ℂ) := by dsimp [a]; linear_combination -(c : ℂ) * I_mul_I
      linear_combination e t * eq - e t * f x t * hi
  refine ⟨h,u,?_,hu,?_,?_⟩
  · intro hh; have hh' := congrFun hh 0; dsimp [h] at hh'; linarith
  · intro x; simp [u, et, show e 0 = 1 by simp [e]]
  · intro hh; rw [hh] at hu
    obtain ⟨x,hx⟩ := hn
    obtain ⟨p,q,v,_,hq,hv,eq⟩ := hf x 0
    obtain ⟨p',q',v',_,hq',hv',eq'⟩ := hu x 0
    rw [hq'.unique hq, hv'.unique hv] at eq'
    dsimp [h] at eq'; push_cast at eq'
    have hz : (c : ℂ) * f x 0 = 0 := by linear_combination eq' - eq
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    exact (mul_ne_zero hc' hx) hz
