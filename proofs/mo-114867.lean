import OMAStatements.S_mo_114867

theorem OMA.solution : type_of% @OMA.S_mo_114867.main := by
  intro X _ A
  constructor
  · intro h U V hU hV ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
    by_contra hne
    have hsub : A ⊆ Uᶜ ∪ Vᶜ := by
      intro z hz
      by_contra hz'
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz'
      exact hne ⟨z, ⟨hz, hz'.1⟩, hz'.2⟩
    rcases h Uᶜ Vᶜ hU.isClosed_compl hV.isClosed_compl hsub with h1 | h1
    · exact h1 hxA hxU
    · exact h1 hyA hyV
  · intro h F₁ F₂ h1 h2 hA
    by_contra hne
    simp only [not_or, Set.not_subset] at hne
    obtain ⟨⟨x, hxA, hx1⟩, ⟨y, hyA, hy2⟩⟩ := hne
    obtain ⟨z, ⟨hzA, hz1⟩, hz2⟩ := h F₁ᶜ F₂ᶜ h1.isOpen_compl h2.isOpen_compl ⟨x, hxA, hx1⟩ ⟨y, hyA, hy2⟩
    rcases hA hzA with h | h
    · exact hz1 h
    · exact hz2 h
