import OMAStatements.S_mo_378857

theorem OMA.solution : type_of% @OMA.S_mo_378857.main := by
  refine ⟨?_, ?_⟩
  · intro ι R _ _ _ U
    classical
    rw [Matrix.permanent]
    unfold OMA.S_mo_378857.matchings
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  · refine ⟨!![2, 5; 2, 2], ?_, ?_, ?_⟩
    · decide
    · unfold OMA.S_mo_378857.matchings
      have hnz : ∀ i j : Fin 2, (!![2, 5; 2, 2] : Matrix (Fin 2) (Fin 2) (ZMod 7)) i j ≠ 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> simp <;> decide
      have key : ∀ s : Finset (Equiv.Perm (Fin 2)), (∀ σ, σ ∈ s) → s.card = 2 := by
        intro s hs
        rw [Finset.eq_univ_of_forall hs, Finset.card_univ, Fintype.card_perm]; rfl
      apply key
      intro σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun j => hnz (σ j) j
    · rw [Matrix.permanent]
      decide
