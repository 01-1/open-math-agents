import OMAStatements.S_mo_161529
import Mathlib.Topology.MetricSpace.GromovHausdorff

open GromovHausdorff

theorem OMA.solution : type_of% @OMA.S_mo_161529.main := by
  refine ⟨GHSpace, inferInstance, inferInstance, inferInstance, @toGHSpace, ?_, ?_⟩
  · intro y
    exact ⟨y.Rep, inferInstance, inferInstance, inferInstance, y.toGHSpace_rep⟩
  · intro X Z _ _ _ _ _ _
    exact ⟨rfl, toGHSpace_eq_toGHSpace_iff_isometryEquiv⟩