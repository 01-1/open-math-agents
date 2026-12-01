import OMAStatements.S_mo_293742
import Mathlib
open OMA.S_mo_293742
private def rot (x : Sphere 2 1) : Ambient 2 1 := (![-x.val.1 1, x.val.1 0], 0)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293742.main) := by
  intro h
  apply h 2 1 (by decide) (by decide)
  have hfac : (3:ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have hr : rho (2+1) = 1 := by
    simp [rho, hfac]
  rw [hr]
  refine ⟨fun _ => rot, ?_, ?_, ?_⟩
  · intro i
    unfold rot
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      fin_cases j <;> simp <;> fun_prop
    · exact continuous_const
  · intro i x
    simp [form, rot, Fin.sum_univ_two]
    <;> ring
  · intro x
    rw [linearIndependent_unique_iff]
    intro hz
    have a := congrArg (fun z : Ambient 2 1 => z.1 0) hz
    have b := congrArg (fun z : Ambient 2 1 => z.1 1) hz
    simp [rot] at a b
    have hx := x.property
    simp [form, Fin.sum_univ_two, a, b] at hx
    nlinarith [sq_nonneg (x.val.2 0)]
