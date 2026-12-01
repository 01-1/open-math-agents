import OMAStatements.S_mo_262258
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_262258

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n k hn hk he X hm hh hi h
  simp only [Complex.re_sum]
  exact variance_fun_sum h
