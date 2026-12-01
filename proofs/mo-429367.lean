import OMAStatements.S_mo_429367
import Mathlib
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_429367.main := by
  intro x _ v d
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![x+d*t,t;(-v)*t,1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![d,1;-v,0]
  refine ⟨A,V,?_,?_,?_,?_,?_⟩
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
  · apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa [A, V] using (((hasDerivAt_id (0 : ℝ)).const_mul d).const_add x)
    · simpa [A, V, id_def] using ((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ))
    · simpa [A, V, id_def] using ((hasDerivAt_id (0 : ℝ)).const_mul (-v))
    · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simp [A, Matrix.det_fin_two]
  · simp [V, Matrix.det_fin_two]
  · have hlin : HasDerivAt (fun t : ℝ => x + d*t) d 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul d).const_add x)
    have hquad : HasDerivAt (fun t : ℝ => t * (v*t)) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_mul ((hasDerivAt_id (0 : ℝ)).const_mul v)
    simpa [A, Matrix.det_fin_two] using hlin.fun_add hquad
