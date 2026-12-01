import Mathlib

/-! # What is known about absolute convergence of Dirichlet inverses?
https://mathoverflow.net/questions/381229

Absolute convergence is not preserved in general. For the family supported at
1 and 2 with coefficients 1 and -a, there is a sharp convergence threshold.
-/
namespace OMA.S_mo_381229

def twoTerm (a : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then -a else 0, by simp⟩

theorem main :
    (∃ f g : ArithmeticFunction ℂ, f * g = 1 ∧ Summable (fun n => ‖f n‖) ∧
      ¬ Summable (fun n => ‖g n‖)) ∧
    (∀ a : ℂ, Summable (fun n => ‖twoTerm a n‖) ∧
      ∃ g : ArithmeticFunction ℂ, twoTerm a * g = 1 ∧
        (Summable (fun n => ‖g n‖) ↔ ‖a‖ < 1)) := by sorry

end OMA.S_mo_381229
