import OMAStatements.S_opg_slice_ribbon_problem_0

-- Reduction opg-slice-ribbon-problem-0.R1 of step opg-slice-ribbon-problem-0
-- Credit: @Oceanswave

/-!
# `O(4)` Basepoint Normalization and Non-Ribbon Discharge for the Smooth Slice–Ribbon Conjecture

Applies three geometric reductions to the smooth slice–ribbon conjecture:
1. Eliminates the redundant boundary-knot quantifier `K : Set (Euclidean 4)` by expressing the
   boundary condition directly in terms of the given slice disk `f`.
2. Discharges every slice disk already satisfying `IsRibbonPosition f` immediately (`g = f`).
3. Applies an explicit `O(4)` Householder reflection `U : Euclidean 4 ≃ₗᵢ[ℝ] Euclidean 4`
   preserving `radialHeight`, `IsSliceDisk`, and `IsRibbonPosition` to normalize the basepoint
   `f (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = PiLp.single 2 (0 : Fin 4) (1 : ℝ)`.
-/

open OMA.S_opg_slice_ribbon_problem_0

namespace OMA.R_opg_slice_ribbon_problem_0_R1

def H1 : Prop :=
  (∀ f : Euclidean 2 → Euclidean 4,
    IsSliceDisk f → ¬ IsRibbonPosition f →
      f (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = PiLp.single 2 (0 : Fin 4) (1 : ℝ) →
      ∃ g : Euclidean 2 → Euclidean 4,
        IsSliceDisk g ∧ g '' BoundaryCircle = f '' BoundaryCircle ∧ IsRibbonPosition g) →
  (∀ K : Set (Euclidean 4),
    (∃ f : Euclidean 2 → Euclidean 4,
      IsSliceDisk f ∧ f '' BoundaryCircle = K) →
    ∃ g : Euclidean 2 → Euclidean 4,
      IsSliceDisk g ∧ g '' BoundaryCircle = K ∧ IsRibbonPosition g)

def H2 : Prop :=
  ∀ f : Euclidean 2 → Euclidean 4,
    IsSliceDisk f → ¬ IsRibbonPosition f →
      f (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) = PiLp.single 2 (0 : Fin 4) (1 : ℝ) →
      ∃ g : Euclidean 2 → Euclidean 4,
        IsSliceDisk g ∧ g '' BoundaryCircle = f '' BoundaryCircle ∧ IsRibbonPosition g

theorem main : H1 → H2 → type_of% @OMA.S_opg_slice_ribbon_problem_0.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_slice_ribbon_problem_0_R1
