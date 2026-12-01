import OMAStatements.S_mo_241640
import Mathlib
open OMA.S_mo_241640
private theorem ca (x : ℝ) (b : Bool) (p : ℝ) : coad (x,b) p = if b then -p else p := by
  cases b <;> simp [coad, mul, inv, show (fun t : ℝ => -x + t + x) = id by funext t; dsimp; ring, show (fun t : ℝ => x + -t + -x) = fun t => -t by funext t; ring]
theorem OMA.solution : type_of% @OMA.S_mo_241640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩; cases i <;> cases j <;> cases k <;> simp [mul] <;> ring
  · rintro ⟨x,i⟩; cases i <;> simp [mul,inv,e]
  · intro i j; cases i <;> simp [mul] <;> fun_prop
  · intro i; cases i <;> simp [inv] <;> fun_prop
  · intro p; apply (Set.toFinite ({p,-p} : Set ℝ)).subset; rintro _ ⟨⟨x,b⟩,rfl⟩; cases b <;> simp [ca]
  · rintro ⟨f,h,hs⟩
    have he : (fun t : ℝ => f.eval (-t)) = fun t => f.eval t := by funext t; simpa [ca] using h (0,true) t
    have hd := (f.hasDerivAt (-(0:ℝ))).comp 0 (hasDerivAt_neg (0:ℝ))
    change HasDerivAt (fun t : ℝ => f.eval (-t)) _ 0 at hd
    rw [he] at hd
    have hh := hd.unique (f.hasDerivAt 0)
    simp at hh
    have hz : f.derivative.eval 0 = 0 := by linarith
    obtain ⟨x,hx⟩ := hs 1
    rw [(f.hasDerivAt 0).hasFDerivAt.fderiv] at hx
    simp [hz] at hx
