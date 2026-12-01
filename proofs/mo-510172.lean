import OMAStatements.S_mo_510172

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ t _ _ _ _ _
  refine ⟨t, inferInstance, inferInstance, ?_⟩
  by_cases hG : Nontrivial G
  · have : ∃ e : G, 0 < e := by
      obtain ⟨x, y, hxy⟩ := hG.exists_pair_ne
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨y - x, sub_pos.mpr hlt⟩
      · exact ⟨x - y, sub_pos.mpr hgt⟩
    obtain ⟨e, he⟩ := this
    have : NoMaxOrder G := ⟨fun x => ⟨x + e, lt_add_of_pos_right x he⟩⟩
    have : NoMinOrder G := ⟨fun x => ⟨x - e, sub_lt_self x he⟩⟩
    refine LocallyCompactSpace.mk (fun x n hn => ?_)
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨l', hl1, hl2⟩ := exists_between hl
    obtain ⟨u', hu1, hu2⟩ := exists_between hu
    refine ⟨Set.Icc l' u', Filter.mem_of_superset (Ioo_mem_nhds hl2 hu1) Set.Ioo_subset_Icc_self,
      ?_, isCompact_Icc⟩
    exact fun y hy => hsub ⟨lt_of_lt_of_le hl1 hy.1, lt_of_le_of_lt hy.2 hu2⟩
  · rw [not_nontrivial_iff_subsingleton] at hG
    refine LocallyCompactSpace.mk (fun x n hn => ?_)
    exact ⟨{x}, Filter.mem_of_superset Filter.univ_mem fun y _ => Subsingleton.elim y x,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩
