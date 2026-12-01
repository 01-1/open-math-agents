import OMAStatements.S_mo_391426
import Mathlib
open OMA.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k G
  constructor
  · intro M
    constructor
    · intro hm
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_filter.mp ht).2
    · intro hm
      let e : ↥M ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hm.1)
      let t : Fin k → Edge n := fun i => (e.symm i).val
      have h : edges t = M := by
        ext a
        constructor
        · intro ha
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact (e.symm i).property
        · intro ha
          apply Finset.mem_image.mpr
          refine ⟨e ⟨a, ha⟩, Finset.mem_univ _, ?_⟩
          simp [t]
      apply Finset.mem_image.mpr
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm ▸ hm⟩, h⟩
  · simp [candidates, Edge, Fintype.card_fun, pow_mul, pow_two]
