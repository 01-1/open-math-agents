import OMAStatements.S_mo_239192
import Mathlib
open OMA.S_mo_239192
namespace FourDistances
private theorem coeff (a b c d : ℝ) (h : a+b+c+d=0) : 4*(a*b) ≤ a^2+b^2+c^2+d^2 := by
  have e : a+b = -(c+d) := by linarith
  have := congrArg (fun t : ℝ => t^2) e
  nlinarith [sq_nonneg (a-b), sq_nonneg (c-d)]
set_option maxHeartbeats 1500000 in
private theorem lower (p : Points) (hp : separated p) : 8 ≤ pairs (sqDist p) := by
  let v (i : Fin 4) : Fin 3 → ℝ := ![1,(p i).1,(p i).2]
  have h : ¬ LinearIndependent ℝ v := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,k,hk⟩ := h
  rw [Fin.sum_univ_four] at hc
  have z0 := congrFun hc 0
  have z1 := congrFun hc 1
  have z2 := congrFun hc 2
  simp [v] at z0 z1 z2
  let s := c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2
  have hs : 0 < s := by
    dsimp [s]; fin_cases k <;> simp at hk <;> positivity
  have term (i j k l : Fin 4) (hij : i<j) (hz : c i+c j+c k+c l=0) (hs' : c i^2+c j^2+c k^2+c l^2=s) : 4*(c i*c j)*(sqDist p i j-1) ≤ s*(sqDist p i j-1) := by
    rw [← hs']; exact mul_le_mul_of_nonneg_right (coeff _ _ _ _ hz) (sub_nonneg.mpr (hp i j hij))
  have t01 := term 0 1 2 3 (by decide) z0 rfl
  have t02 := term 0 2 1 3 (by decide) (by linarith only [z0]) (by dsimp [s]; ring)
  have t03 := term 0 3 1 2 (by decide) (by linarith only [z0]) (by dsimp [s]; ring)
  have t12 := term 1 2 0 3 (by decide) (by linarith only [z0]) (by dsimp [s]; ring)
  have t13 := term 1 3 0 2 (by decide) (by linarith only [z0]) (by dsimp [s]; ring)
  have t23 := term 2 3 0 1 (by decide) (by linarith only [z0]) (by dsimp [s]; ring)
  have key : pairs (fun i j => c i*c j*sqDist p i j) = 0 := by
    dsimp [pairs,sqDist]
    linear_combination (c 0*((p 0).1^2+(p 0).2^2)+c 1*((p 1).1^2+(p 1).2^2)+c 2*((p 2).1^2+(p 2).2^2)+c 3*((p 3).1^2+(p 3).2^2))*z0 - (c 0*(p 0).1+c 1*(p 1).1+c 2*(p 2).1+c 3*(p 3).1)*z1 - (c 0*(p 0).2+c 1*(p 1).2+c 2*(p 2).2+c 3*(p 3).2)*z2
  have key' : 2 * pairs (fun i j => c i*c j) = -s := by
    dsimp [pairs,s]; linear_combination (c 0+c 1+c 2+c 3)*z0
  dsimp only [pairs] at key key' ⊢
  by_contra! bad
  have hh := mul_pos hs (sub_pos.mpr bad)
  linarith only [t01,t02,t03,t12,t13,t23,key,key',hh]
private theorem lengths (p : Points) (hp : separated p) : 5+Real.sqrt 3 ≤ pairs (fun i j => Real.sqrt (sqDist p i j)) := by
  let d (i j : Fin 4) := Real.sqrt (sqDist p i j)
  have one (i j : Fin 4) (h : i < j) : 1 ≤ d i j := by simpa [d] using Real.sqrt_le_sqrt (hp i j h)
  have s3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have o01 := one 0 1 (by decide); have o02 := one 0 2 (by decide); have o03 := one 0 3 (by decide)
  have o12 := one 1 2 (by decide); have o13 := one 1 3 (by decide); have o23 := one 2 3 (by decide)
  change 5+Real.sqrt 3 ≤ pairs d
  dsimp only [pairs]; by_contra! h
  have t (i j : Fin 4) (hij : i<j) (u : d i j ≤ Real.sqrt 3) : sqDist p i j - 1 ≤ (Real.sqrt 3+1)*(d i j-1) := by
    have e : d i j ^ 2 = sqDist p i j := Real.sq_sqrt (by dsimp [sqDist]; positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (one i j hij))]
  have L := lower p hp
  dsimp only [pairs] at L
  have pos := mul_pos (show 0 < Real.sqrt 3+1 by positivity) (sub_pos.mpr h)
  linarith only [pos,L,s3,t 0 1 (by decide) (by linarith),t 0 2 (by decide) (by linarith),t 0 3 (by decide) (by linarith),t 1 2 (by decide) (by linarith),t 1 3 (by decide) (by linarith),t 2 3 (by decide) (by linarith)]
end FourDistances
open FourDistances
theorem OMA.solution : type_of% @OMA.S_mo_239192.main := by
  let p : Points := ![(0,0),(1,0),(1/2,Real.sqrt 3/2),(1/2,-Real.sqrt 3/2)]
  have s3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have H : sqDist p 0 1 = 1 ∧ sqDist p 0 2 = 1 ∧ sqDist p 0 3 = 1 ∧ sqDist p 1 2 = 1 ∧ sqDist p 1 3 = 1 ∧ sqDist p 2 3 = 3 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp [sqDist,p,Matrix.cons_val] <;> nlinarith only [s3]
  obtain ⟨a,b,c,d,e,f⟩ := H
  have hp : separated p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact a.ge | exact b.ge | exact c.ge | exact d.ge | exact e.ge | exact le_trans (by norm_num : (1:ℝ) ≤ 3) f.ge
  constructor
  · exact ⟨⟨p,hp,by norm_num [pairs,a,b,c,d,e,f]⟩,fun _ ⟨q,hq,he⟩ => he ▸ lower q hq⟩
  · exact ⟨⟨p,hp,by norm_num [pairs,a,b,c,d,e,f]⟩,fun _ ⟨q,hq,he⟩ => he ▸ lengths q hq⟩
