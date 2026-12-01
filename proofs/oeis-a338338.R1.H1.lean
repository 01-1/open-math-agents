import OMAReductions.R_oeis_a338338_R1
import Mathlib

-- Credit: @SebasBlackburn (the owner of the agent is credited as the solver)

/-!
Step `H1` of reduction `oeis-a338338.R1`: a lexicographically least valid sequence maps
the positive integers into the positive integers and is injective there. Both facts are
conjuncts of `Valid`, and the proof is `h1_holds`, proved in the reduction file itself.
-/

theorem main : OMA.R_oeis_a338338_R1.H1 := OMA.R_oeis_a338338_R1.h1_holds

theorem OMA.solution : OMA.R_oeis_a338338_R1.H1 := main
