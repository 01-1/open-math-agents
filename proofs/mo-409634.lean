import OMAStatements.S_mo_409634

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_409634.main := by
  intro k _ n m d L _
  classical
  apply le_antisymm
  · refine le_iInf fun c => Ideal.radical_mono ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : L i (c i) ∈ Ideal.span (range fun i => L i (c i)) :=
      Ideal.subset_span ⟨i, rfl⟩
    show ∏ j, L i j ∈ Ideal.span (range fun i => L i (c i))
    rw [← Finset.mul_prod_erase Finset.univ (L i) (Finset.mem_univ (c i))]
    exact Ideal.mul_mem_right _ _ hmem
  · intro x hx
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hIP, hP⟩
    have hex : ∀ i, ∃ j, L i j ∈ P := by
      intro i
      have : ∏ j : Fin (d i), L i j ∈ P := hIP (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨j, _, hj⟩ := (hP.prod_mem_iff).mp this
      exact ⟨j, hj⟩
    choose c hc using hex
    have hJ : Ideal.span (range fun i => L i (c i)) ≤ P := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hc i
    have := (Submodule.mem_iInf _).mp hx c
    exact ((Ideal.radical_mono hJ).trans hP.radical.le) this
