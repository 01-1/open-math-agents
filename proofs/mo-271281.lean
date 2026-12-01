import OMAStatements.S_mo_271281
import Mathlib
open Set TopologicalSpace
theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    choose V hVo hVb hN using h
    have cov : (univ : Set B) ⊆ ⋃ b, V b := fun b _ => mem_iUnion.mpr ⟨b, hVb b⟩
    obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (univ : Set B)).elim_finite_subcover V hVo cov
    let F : t → Set A := fun b => f ⁻¹' V b
    letI : ∀ b : t, NoetherianSpace (F b) := fun b => hN b
    have he : (⋃ b, F b) = univ := by
      apply eq_univ_of_forall
      intro x
      have hh := ht (mem_univ (f x))
      simp only [mem_iUnion, exists_prop] at hh
      obtain ⟨b,hb,hx⟩ := hh
      exact mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩
    have hu := NoetherianSpace.iUnion F
    rw [he] at hu
    exact (Homeomorph.Set.univ A).symm.isInducing.noetherianSpace
  · intro h b
    letI := h
    exact ⟨univ, isOpen_univ, mem_univ _, inferInstance⟩
