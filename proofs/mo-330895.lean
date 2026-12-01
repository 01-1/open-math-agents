import OMAStatements.S_mo_330895

open OMA.S_mo_330895

theorem OMA.solution : type_of% @OMA.S_mo_330895.main := by
  intro ε hε
  refine ⟨4, by norm_num, by norm_num, {1}, ?_, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    rw [primalityRadii, Finset.mem_filter, Finset.mem_range]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro a ha b hb c hc d hd _
    simp only [Finset.mem_singleton] at ha hb hc hd
    left
    exact ⟨ha.trans hc.symm, hb.trans hd.symm⟩
  · have hg4 : g 4 = 1 := by
      have hset : primalityRadii 4 = {1} := by
        ext r
        rw [primalityRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hr5, hpos, hsub, hadd⟩
          interval_cases r
          · rfl
          · exact absurd hadd (by decide)
          · exact absurd hsub (by decide)
          · exact absurd hsub (by decide)
        · rintro rfl
          exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      rw [g, hset, Finset.card_singleton]
    rw [hg4, Finset.card_singleton]
    push_cast
    linarith
