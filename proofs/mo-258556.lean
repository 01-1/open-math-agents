import OMAStatements.S_mo_258556
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258556.main := by
  classical
  intro n a b c ha hb hba hac hcn
  let Good := fun F : Finset (Finset (Fin n)) => (∀ S ∈ F, S.card = a) ∧
    (∀ S ∈ F, ∀ U ∈ F, S ≠ U → b ≤ (symmDiff S U).card)
  let L := Finset.univ.filter Good
  have memL (F : Finset (Finset (Fin n))) : F ∈ L ↔ Good F := by simp [L]
  have he : (∅ : Finset (Finset (Fin n))) ∈ L := (memL _).2 ⟨by simp, by simp⟩
  obtain ⟨F,hF,hm⟩ := Finset.exists_max_image L Finset.card ⟨∅,he⟩
  obtain ⟨hw,hd⟩ := (memL F).1 hF
  refine ⟨F,hw,hd,?_⟩
  intro T ht
  obtain ⟨U,hUT,hU⟩ := Finset.exists_subset_card_eq (hac.trans ht)
  by_contra! hbad
  have sep (S) (hs : S ∈ F) : b ≤ (symmDiff S U).card := by
    have hsmall := hbad S hs
    have hle := Finset.card_le_card (Finset.inter_subset_inter_left (s := S) hUT)
    have h1 := Finset.card_sdiff_add_card_inter S U
    have h2 := Finset.card_sdiff_add_card_inter U S
    rw [Finset.inter_comm U S] at h2
    have dis : Disjoint (S \ U) (U \ S) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint dis]
    have := hw S hs
    omega
  have hu : U ∉ F := by
    intro hh
    have := sep U hh
    simp at this
    omega
  have hg : Good (insert U F) := by
    constructor
    · intro S hs
      rcases Finset.mem_insert.mp hs with rfl | hold
      · exact hU
      · exact hw _ hold
    · intro S hs V hv hne
      rcases Finset.mem_insert.mp hs with hsu | hold
      · subst S
        rcases Finset.mem_insert.mp hv with hvu | vold
        · exact (hne hvu.symm).elim
        · rw [symmDiff_comm]; exact sep _ vold
      · rcases Finset.mem_insert.mp hv with hvu | vold
        · rw [hvu]; exact sep _ hold
        · exact hd _ hold _ vold hne
  have hmax := hm _ ((memL _).2 hg)
  rw [Finset.card_insert_of_notMem hu] at hmax
  omega
