import OMAStatements.S_mo_34741
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  constructor
  · intro H _ F hb ht hs hm hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using ht
    · simpa using hb
    · intro u hu v hv
      have h := hd _ (hs _ hu _ hv)
      change (u ⊓ v)ᶜ ∈ F
      simpa only [compl_sup, ← compl_compl_inf_distrib, compl_compl_compl] using h
    · intro s j hsub hj
      apply hm ((fun x : H => xᶜ) '' s)
      · rintro _ ⟨x,hx,rfl⟩
        exact hsub hx
      · constructor
        · rintro _ ⟨x,hx,rfl⟩
          exact compl_le_compl (hj.1 hx)
        · intro b h
          apply le_compl_iff_disjoint_left.mpr
          apply Disjoint.symm
          apply le_compl_iff_disjoint_left.mp
          apply hj.2
          intro x hx
          exact le_compl_iff_disjoint_left.mpr (le_compl_iff_disjoint_left.mp (h (Set.mem_image_of_mem _ hx))).symm
  · intros
    simpa using ‹_ ∈ _›
