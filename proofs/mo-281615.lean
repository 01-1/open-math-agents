import OMAStatements.S_mo_281615
import Mathlib
open OMA.S_mo_281615

private theorem fst_eq {D E : Type*} [TopologicalSpace D] [TotallyDisconnectedSpace D] [TopologicalSpace E] (p : C(unitInterval, D × E)) (s t : unitInterval) : (p s).1 = (p t).1 := by
  have h := (isPreconnected_range (p.continuous.fst)).subsingleton
  exact h ⟨s,rfl⟩ ⟨t,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_281615.main := by
  intro D E _ _ _ _
  apply IsOpenMap.of_sections
  intro p
  let R := Set.range (endpoints (X := D × E))
  let g (z : R) : C(unitInterval, D × E) := ⟨fun t => (z.val.1.1, (p t).2 + (1 - (t : ℝ)) • (z.val.1.2 - (p 0).2) + (t : ℝ) • (z.val.2.2 - (p 1).2)), by fun_prop⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Continuous.continuousAt
    apply ContinuousMap.continuous_of_continuous_uncurry
    unfold Function.uncurry g
    dsimp
    fun_prop
  · ext t : 1
    change ((p 0).1, (p t).2 + (1 - (t : ℝ)) • ((p 0).2 - (p 0).2) + (t : ℝ) • ((p 1).2 - (p 1).2)) = p t
    simp [fst_eq p 0 t]
  · rintro ⟨z,q,rfl⟩
    apply Subtype.ext
    change endpoints (g _) = endpoints q
    simp [endpoints, g, fst_eq q 0 1]
    rw [fst_eq q 1 0]
