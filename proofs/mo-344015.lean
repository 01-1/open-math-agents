import OMAStatements.S_mo_344015
import Mathlib
open OMA.S_mo_344015 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_344015.main := by
  intro X m p hp ν Θ ρ t ht hρ s hs b hfin
  change (∑ i, ∫ x, inner ℝ (b i) (s x) * inner ℝ (b i) (s x) ∂law ν ρ t) = _
  rw [← integral_finsetSum Finset.univ (fun i _ => hfin i i)]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [pow_two] using b.sum_sq_inner_right (s x)
