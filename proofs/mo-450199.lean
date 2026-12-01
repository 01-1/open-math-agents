import OMAStatements.S_mo_450199
import Mathlib
open OMA.S_mo_450199

theorem OMA.solution : type_of% @OMA.S_mo_450199.main := by
  intro μ ν a b s t hμ hν hab hs
  let d := (b-a)/2
  let c := 1/2 * μ * (1+ν)
  have h (x : ℝ) : HasDerivAt (fun y => v μ ν a b y t) (-2*c*(x-a-d)) x := by
    have h₁ := (((hasDerivAt_id x).sub_const a).sub_const d).pow 2
    have h₂ := (((h₁.const_sub (d^2)).const_mul c).add_const ν)
    convert h₂ using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hfun : deriv (fun x => v μ ν a b x t) = fun x => -2*c*(x-a-d) := funext fun x => (h x).deriv
  have ht₁ : deriv (v μ ν a b s) = fun _ => (0 : ℝ) := funext fun x => deriv_const x _
  have ht : deriv (deriv (v μ ν a b s)) t = 0 := by
    rw [ht₁, deriv_const]
  have h' := ((((hasDerivAt_id s).sub_const a).sub_const d).const_mul (-2*c)).deriv
  have he : op μ (v μ ν a b) s t = μ - 1/2 * μ^2 * (1+ν) * (s-a)*(b-s) := by
    unfold op
    rw [hfun, ht]
    change deriv (fun x : ℝ => -2*c*(x-a-d)) s = _ at h'
    rw [h']
    simp [v,c]
    <;> ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]; exact sub_le_self _ (by have := hs.1; have := hs.2; positivity)
  · intro h₁ h₂
    rw [he]; exact sub_lt_self _ (by positivity)
