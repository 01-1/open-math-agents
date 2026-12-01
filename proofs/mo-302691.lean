import OMAStatements.S_mo_302691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  intro A _ _ _ D hp hs
  let F : Aˣ →* ℂ := {
    toFun := fun u => Complex.exp ((Real.log (D u) : ℂ) * Complex.I)
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [map_mul, Real.log_mul (hp x).ne' (hp y).ne', Complex.ofReal_add, add_mul, Complex.exp_add] }
  let r := Real.exp Real.pi
  have hr : 0 < r := Real.exp_pos _
  let u := Units.map (algebraMap ℂ A).toMonoidHom (Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne'))
  have hu : D u = r := hs r hr
  refine ⟨F, u, ?_⟩
  rintro ⟨s, hs', h⟩
  change Complex.exp ((Real.log (D u) : ℂ) * Complex.I) = (s : ℂ) at h
  rw [hu, show Real.log r = Real.pi from Real.log_exp _, Complex.exp_pi_mul_I] at h
  have hh : (-1 : ℝ) = s := by exact_mod_cast h
  linarith
