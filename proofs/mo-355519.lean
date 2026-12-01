import OMAStatements.S_mo_355519

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨fun s => ?_, fun s t => ?_, fun s p hp => ?_, fun s t hs ht => ?_⟩
  · unfold OMA.S_mo_355519.Face
    simp only [Finset.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · rintro i ⟨p, hp, rfl⟩; exact (hx p hp).1
      · rintro j ⟨p, hp, rfl⟩; exact (hx p hp).2
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, fun p hp => ⟨h1 _ ⟨p, hp, rfl⟩, h2 _ ⟨p, hp, rfl⟩⟩⟩
  · unfold OMA.S_mo_355519.Face
    simp only [Finset.mem_disjSum]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (Sum.inl i) (Or.inl ⟨i, hi, rfl⟩),
        fun j hj => hx (Sum.inr j) (Or.inr ⟨j, hj, rfl⟩)⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, ?_⟩
      rintro (i | j) h
      · rcases h with ⟨a, ha, he⟩ | ⟨b, _, he⟩
        · obtain rfl := Sum.inl_injective he; exact h1 _ ha
        · cases he
      · rcases h with ⟨a, _, he⟩ | ⟨b, hb, he⟩
        · cases he
        · obtain rfl := Sum.inr_injective he; exact h2 _ hb
  · simp only [Finset.mem_product, Finset.mem_image]
    exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  · constructor
    · ext i
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨ha, _⟩, rfl⟩; exact ha
      · intro hi
        obtain ⟨b, hb⟩ := ht
        exact ⟨i, b, ⟨hi, hb⟩, rfl⟩
    · ext j
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨a, b, ⟨_, hb⟩, rfl⟩; exact hb
      · intro hj
        obtain ⟨a, ha⟩ := hs
        exact ⟨a, j, ⟨ha, hj⟩, rfl⟩
