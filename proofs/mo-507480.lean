import OMAStatements.S_mo_507480
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_507480

theorem OMA.solution : type_of% @OMA.S_mo_507480.main := by
  intro C D _ _ _ _ _ _ _ _ S T E _ h A B Z i p hp
  apply h
  obtain ⟨w, ⟨k⟩, ⟨c⟩⟩ := T.pair hp
  have w' : E.inverse.map i ≫ E.inverse.map p = 0 := by
    rw [← Functor.map_comp, w, Functor.map_zero]
  refine ⟨w', ⟨?_⟩, ⟨?_⟩⟩
  · exact KernelFork.mapIsLimit (KernelFork.ofι i w) k E.inverse
  · exact CokernelCofork.mapIsColimit (CokernelCofork.ofπ p w) c E.inverse
