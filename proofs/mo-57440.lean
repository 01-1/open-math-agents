import OMAStatements.S_mo_57440

open OMA.S_mo_57440

theorem OMA.solution : type_of% @OMA.S_mo_57440.main := by
  intro q
  constructor
  · intro S hS
    by_contra hlt
    replace hlt : S.card < q := Nat.lt_of_not_ge hlt
    have h1 : (S.image Prod.fst).card < (Finset.univ : Finset (Fin q)).card := by
      calc (S.image Prod.fst).card ≤ S.card := Finset.card_image_le
        _ < q := hlt
        _ = (Finset.univ : Finset (Fin q)).card := (Finset.card_fin q).symm
    have h2 : (S.image Prod.snd).card < (Finset.univ : Finset (Fin q)).card := by
      calc (S.image Prod.snd).card ≤ S.card := Finset.card_image_le
        _ < q := hlt
        _ = (Finset.univ : Finset (Fin q)).card := (Finset.card_fin q).symm
    obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
    obtain ⟨y, hy, hrc⟩ := hS (r, c)
    rcases hrc with rfl | rfl
    · exact hr (Finset.mem_image_of_mem Prod.fst hy)
    · exact hc (Finset.mem_image_of_mem Prod.snd hy)
  · refine ⟨Finset.univ.image (fun i : Fin q => (i, i)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
    · intro x
      exact ⟨(x.1, x.1), Finset.mem_image_of_mem _ (Finset.mem_univ x.1), Or.inl rfl⟩
