import OMAStatements.S_mo_267604

/-!
# Proof for mo-267604

Constructs the two matroids `L` and `R` via `IndepMatroid.ofFinset` by proving
the finite subset and augmentation axioms for `extensionIndep`, and rules out
any common extension `P` by showing `{6, 7}` is an independent set inside the
closures of both `{0, 1}` and `{2, 3}`, forcing `{0, 1, 2}` to have rank `≤ 2`.
-/

private lemma extIndep_empty (side : Bool) : OMA.S_mo_267604.extensionIndep side ∅ := by
  unfold OMA.S_mo_267604.extensionIndep
  cases side <;> decide

private lemma forbidden_card (side : Bool) :
    ∀ F ∈ OMA.S_mo_267604.forbidden side, F.card = 3 := by
  cases side
  · intro F hF
    simp only [OMA.S_mo_267604.forbidden, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl <;> decide
  · intro F hF
    simp only [OMA.S_mo_267604.forbidden, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hF
    rcases hF with rfl | rfl <;> decide

private lemma extIndep_subset (side : Bool) :
    ∀ ⦃I J : Finset (Fin 8)⦄,
      OMA.S_mo_267604.extensionIndep side J → I ⊆ J → OMA.S_mo_267604.extensionIndep side I := by
  intro I J ⟨hJ_sub, hJ_card, hJ_forb⟩ hIJ
  refine ⟨hIJ.trans hJ_sub, (Finset.card_le_card hIJ).trans hJ_card, ?_⟩
  intro hI_forb
  have hI_card : I.card = 3 := forbidden_card side I hI_forb
  have hIJ_eq : I = J := Finset.eq_of_subset_of_card_le hIJ (by omega)
  exact hJ_forb (hIJ_eq ▸ hI_forb)

private lemma forbidden_unique_ext (side : Bool) {I : Finset (Fin 8)} (hI : I.card = 2)
    {e₁ e₂ : Fin 8} (he₁ : e₁ ∉ I) (he₂ : e₂ ∉ I)
    (hf₁ : insert e₁ I ∈ OMA.S_mo_267604.forbidden side)
    (hf₂ : insert e₂ I ∈ OMA.S_mo_267604.forbidden side) : e₁ = e₂ := by
  have hsub₁ : I ⊆ insert e₁ I := Finset.subset_insert e₁ I
  have hsub₂ : I ⊆ insert e₂ I := Finset.subset_insert e₂ I
  have hf_disj :
      ∀ F₁ ∈ OMA.S_mo_267604.forbidden side, ∀ F₂ ∈ OMA.S_mo_267604.forbidden side,
        F₁ ≠ F₂ → (F₁ ∩ F₂).card ≤ 1 := by
    cases side
    · intro F₁ h1 F₂ h2 hne
      simp only [OMA.S_mo_267604.forbidden, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · intro F₁ h1 F₂ h2 hne
      simp only [OMA.S_mo_267604.forbidden, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | exact absurd rfl hne | decide
  have hEq : insert e₁ I = insert e₂ I := by
    by_contra hne
    have hinter := hf_disj _ hf₁ _ hf₂ hne
    have hle : I.card ≤ (insert e₁ I ∩ insert e₂ I).card :=
      Finset.card_le_card (Finset.subset_inter hsub₁ hsub₂)
    omega
  have he₁_mem : e₁ ∈ insert e₂ I := hEq ▸ Finset.mem_insert_self e₁ I
  rcases Finset.mem_insert.mp he₁_mem with rfl | he₁I
  · rfl
  · exact absurd he₁I he₁

private lemma extIndep_aug (side : Bool) :
    ∀ ⦃I J : Finset (Fin 8)⦄,
      OMA.S_mo_267604.extensionIndep side I → OMA.S_mo_267604.extensionIndep side J →
      I.card < J.card → ∃ e ∈ J, e ∉ I ∧ OMA.S_mo_267604.extensionIndep side (insert e I) := by
  intro I J ⟨hI_sub, hI_card, _⟩ ⟨hJ_sub, hJ_card, hJ_forb⟩ hlt
  have hsdiff_pos : 0 < (J \ I).card := by
    have hsum : (J \ I).card + (J ∩ I).card = J.card := Finset.card_sdiff_add_card_inter J I
    have hsub : (J ∩ I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
    omega
  by_cases hI2 : I.card ≤ 1
  · obtain ⟨e, he⟩ := Finset.card_pos.mp hsdiff_pos
    rcases Finset.mem_sdiff.mp he with ⟨heJ, heI⟩
    refine ⟨e, heJ, heI, Finset.insert_subset_iff.mpr ⟨hJ_sub heJ, hI_sub⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem heI]
      omega
    · intro hf
      have hc : (insert e I).card = 3 := forbidden_card side (insert e I) hf
      rw [Finset.card_insert_of_notMem heI] at hc
      omega
  · have hI_eq2 : I.card = 2 := by omega
    have hJ_eq3 : J.card = 3 := by omega
    by_cases hIJ_sub : I ⊆ J
    · obtain ⟨e, he⟩ := Finset.card_pos.mp hsdiff_pos
      rcases Finset.mem_sdiff.mp he with ⟨heJ, heI⟩
      have h_ins_eq : insert e I = J := by
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨heJ, hIJ_sub⟩) ?_
        rw [Finset.card_insert_of_notMem heI]
        omega
      refine ⟨e, heJ, heI, Finset.insert_subset_iff.mpr ⟨hJ_sub heJ, hI_sub⟩, ?_, ?_⟩
      · rw [h_ins_eq]
        omega
      · rwa [h_ins_eq]
    · have hinter_lt : (I ∩ J).card ≤ 1 := by
        have hlt_inter : (I ∩ J).card < I.card :=
          Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_not_subset fun h =>
            hIJ_sub (h.trans Finset.inter_subset_right))
        omega
      have hsdiff_ge2 : 2 ≤ (J \ I).card := by
        have hsum : (J \ I).card + (J ∩ I).card = J.card := Finset.card_sdiff_add_card_inter J I
        rw [Finset.inter_comm] at hsum
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (J \ I).card)
      rcases Finset.mem_sdiff.mp he₁ with ⟨he₁J, he₁I⟩
      rcases Finset.mem_sdiff.mp he₂ with ⟨he₂J, he₂I⟩
      by_cases hf₁ : insert e₁ I ∈ OMA.S_mo_267604.forbidden side
      · refine ⟨e₂, he₂J, he₂I, Finset.insert_subset_iff.mpr ⟨hJ_sub he₂J, hI_sub⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem he₂I]
          omega
        · intro hf₂
          exact hne (forbidden_unique_ext side hI_eq2 he₁I he₂I hf₁ hf₂)
      · refine ⟨e₁, he₁J, he₁I, Finset.insert_subset_iff.mpr ⟨hJ_sub he₁J, hI_sub⟩, ?_, hf₁⟩
        rw [Finset.card_insert_of_notMem he₁I]
        omega

private def mkMatroid (side : Bool) : Matroid (Fin 8) :=
  (IndepMatroid.ofFinset (OMA.S_mo_267604.ground side : Set (Fin 8))
    (OMA.S_mo_267604.extensionIndep side)
    (extIndep_empty side)
    (extIndep_subset side)
    (extIndep_aug side)
    (fun _ h => Finset.coe_subset.mpr h.1)).matroid

theorem OMA.solution : type_of% @OMA.S_mo_267604.main := by
  refine ⟨mkMatroid false, mkMatroid true, rfl, rfl, ?_, ?_, ?_⟩
  · intro I
    simp [mkMatroid]
  · intro I
    simp [mkMatroid]
  · rintro ⟨P, hPL, hPR⟩
    have hP_L : ∀ I : Finset (Fin 8), (I : Set (Fin 8)) ⊆ OMA.S_mo_267604.ground false →
        (P.Indep (I : Set (Fin 8)) ↔ OMA.S_mo_267604.extensionIndep false I) := by
      intro I hI
      have h1 : (P.restrict (OMA.S_mo_267604.ground false : Set (Fin 8))).Indep (I : Set (Fin 8)) ↔
          P.Indep (I : Set (Fin 8)) := by
        rw [Matroid.restrict_indep_iff, and_iff_left hI]
      rw [← h1, hPL]
      simp [mkMatroid]
    have hP_R : ∀ I : Finset (Fin 8), (I : Set (Fin 8)) ⊆ OMA.S_mo_267604.ground true →
        (P.Indep (I : Set (Fin 8)) ↔ OMA.S_mo_267604.extensionIndep true I) := by
      intro I hI
      have h1 : (P.restrict (OMA.S_mo_267604.ground true : Set (Fin 8))).Indep (I : Set (Fin 8)) ↔
          P.Indep (I : Set (Fin 8)) := by
        rw [Matroid.restrict_indep_iff, and_iff_left hI]
      rw [← h1, hPR]
      simp [mkMatroid]
    have h_indep_of_L : ∀ I : Finset (Fin 8), OMA.S_mo_267604.extensionIndep false I →
        P.Indep (I : Set (Fin 8)) := fun I hI => (hP_L I (Finset.coe_subset.mpr hI.1)).mpr hI
    have h_indep_of_R : ∀ I : Finset (Fin 8), OMA.S_mo_267604.extensionIndep true I →
        P.Indep (I : Set (Fin 8)) := fun I hI => (hP_R I (Finset.coe_subset.mpr hI.1)).mpr hI
    have h_not_indep_of_L : ∀ I : Finset (Fin 8),
        (I : Set (Fin 8)) ⊆ OMA.S_mo_267604.ground false →
        ¬ OMA.S_mo_267604.extensionIndep false I → ¬ P.Indep (I : Set (Fin 8)) :=
      fun I hsub hno hp => hno ((hP_L I hsub).mp hp)
    have h_not_indep_of_R : ∀ I : Finset (Fin 8),
        (I : Set (Fin 8)) ⊆ OMA.S_mo_267604.ground true →
        ¬ OMA.S_mo_267604.extensionIndep true I → ¬ P.Indep (I : Set (Fin 8)) :=
      fun I hsub hno hp => hno ((hP_R I hsub).mp hp)
    have h6_indep : P.Indep ({6} : Set (Fin 8)) := by
      simpa using h_indep_of_L {6} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h7_indep : P.Indep ({7} : Set (Fin 8)) := by
      simpa using h_indep_of_R {7} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h6_E : (6 : Fin 8) ∈ P.E := h6_indep.subset_ground (Set.mem_singleton 6)
    have h7_E : (7 : Fin 8) ∈ P.E := h7_indep.subset_ground (Set.mem_singleton 7)
    have h45_indep : P.Indep ({4, 5} : Set (Fin 8)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        h_indep_of_L {4, 5} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h456_not : ¬ P.Indep (insert (6 : Fin 8) {4, 5}) := by
      have hset : (insert (6 : Fin 8) {4, 5} : Set (Fin 8)) =
          (({4, 5, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
        ext x; simp only [Set.mem_insert_iff, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_singleton_iff]; tauto
      rw [hset]
      exact h_not_indep_of_L {4, 5, 6} (Finset.coe_subset.mpr (by decide))
        (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h457_indep : P.Indep (insert (7 : Fin 8) {4, 5}) := by
      have hset : (insert (7 : Fin 8) {4, 5} : Set (Fin 8)) =
          (({4, 5, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
        ext x; simp only [Set.mem_insert_iff, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_singleton_iff]; tauto
      rw [hset]
      exact h_indep_of_R {4, 5, 7} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h6_cl45 : (6 : Fin 8) ∈ P.closure {4, 5} := by
      rw [h45_indep.mem_closure_iff, Matroid.dep_iff]
      exact Or.inl ⟨h456_not, Set.insert_subset_iff.mpr ⟨h6_E, h45_indep.subset_ground⟩⟩
    have h7_ncl45 : (7 : Fin 8) ∉ P.closure {4, 5} := by
      rw [h45_indep.mem_closure_iff]
      rintro (hdep | hmem)
      · exact hdep.not_indep h457_indep
      · simp at hmem
    have h7_ncl6 : (7 : Fin 8) ∉ P.closure {6} := by
      intro h76
      have hsub := P.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr h6_cl45)
      exact h7_ncl45 (hsub h76)
    have h67_indep : P.Indep ({6, 7} : Set (Fin 8)) := by
      have hset : ({6, 7} : Set (Fin 8)) = insert 7 {6} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      by_contra hnot
      apply h7_ncl6
      rw [h6_indep.mem_closure_iff, Matroid.dep_iff]
      exact Or.inl ⟨hnot, Set.insert_subset_iff.mpr ⟨h7_E, h6_indep.subset_ground⟩⟩
    have h_mem_closure67 : ∀ {a b : Fin 8}, P.Indep ({a, b} : Set (Fin 8)) →
        ({6, 7} : Set (Fin 8)) ⊆ P.closure {a, b} → a ∉ ({6, 7} : Set (Fin 8)) →
        a ∈ P.closure {6, 7} := by
      intro a b hab_indep h67_sub ha_not
      by_contra ha_ncl
      have ha_E : a ∈ P.E := hab_indep.subset_ground (by simp)
      have ha67_indep : P.Indep (insert a {6, 7}) := by
        by_contra hnot
        apply ha_ncl
        rw [h67_indep.mem_closure_iff, Matroid.dep_iff]
        exact Or.inl ⟨hnot, Set.insert_subset_iff.mpr ⟨ha_E, h67_indep.subset_ground⟩⟩
      have ha67_sub : insert a {6, 7} ⊆ P.closure {a, b} :=
        Set.insert_subset (P.subset_closure {a, b} hab_indep.subset_ground (by simp)) h67_sub
      have hle := ha67_indep.encard_le_eRk_of_subset ha67_sub
      rw [P.eRk_closure_eq] at hle
      have hcard3 : (insert a ({6, 7} : Set (Fin 8))).encard = 3 := by
        rw [Set.encard_insert_of_notMem ha_not, Set.encard_pair (by decide : (6 : Fin 8) ≠ 7)]
        norm_num
      have hpair_le : ({a, b} : Set (Fin 8)).encard ≤ 2 := by
        calc ({a, b} : Set (Fin 8)).encard
            ≤ ({b} : Set (Fin 8)).encard + 1 := Set.encard_insert_le ({b} : Set (Fin 8)) a
          _ = 2 := by rw [Set.encard_singleton]; norm_num
      have hle2 : P.eRk ({a, b} : Set (Fin 8)) ≤ 2 :=
        (P.eRk_le_encard {a, b}).trans hpair_le
      have h32 : (3 : ℕ∞) ≤ 2 := hcard3 ▸ hle.trans hle2
      exact absurd h32 (by decide)
    have h01_indep : P.Indep ({0, 1} : Set (Fin 8)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        h_indep_of_L {0, 1} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h23_indep : P.Indep ({2, 3} : Set (Fin 8)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        h_indep_of_L {2, 3} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h67_01 : ({6, 7} : Set (Fin 8)) ⊆ P.closure {0, 1} := by
      intro x hx
      rcases hx with rfl | rfl
      · rw [h01_indep.mem_closure_iff, Matroid.dep_iff]
        refine Or.inl ⟨?_, Set.insert_subset_iff.mpr ⟨h6_E, h01_indep.subset_ground⟩⟩
        have hset : (insert (6 : Fin 8) {0, 1} : Set (Fin 8)) =
            (({0, 1, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
          ext y; simp only [Set.mem_insert_iff, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_singleton_iff]; tauto
        rw [hset]
        exact h_not_indep_of_L {0, 1, 6} (Finset.coe_subset.mpr (by decide))
          (by unfold OMA.S_mo_267604.extensionIndep; decide)
      · rw [h01_indep.mem_closure_iff, Matroid.dep_iff]
        refine Or.inl ⟨?_, Set.insert_subset_iff.mpr ⟨h7_E, h01_indep.subset_ground⟩⟩
        have hset : (insert (7 : Fin 8) {0, 1} : Set (Fin 8)) =
            (({0, 1, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
          ext y; simp only [Set.mem_insert_iff, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_singleton_iff]; tauto
        rw [hset]
        exact h_not_indep_of_R {0, 1, 7} (Finset.coe_subset.mpr (by decide))
          (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h67_23 : ({6, 7} : Set (Fin 8)) ⊆ P.closure {2, 3} := by
      intro x hx
      rcases hx with rfl | rfl
      · rw [h23_indep.mem_closure_iff, Matroid.dep_iff]
        refine Or.inl ⟨?_, Set.insert_subset_iff.mpr ⟨h6_E, h23_indep.subset_ground⟩⟩
        have hset : (insert (6 : Fin 8) {2, 3} : Set (Fin 8)) =
            (({2, 3, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
          ext y; simp only [Set.mem_insert_iff, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_singleton_iff]; tauto
        rw [hset]
        exact h_not_indep_of_L {2, 3, 6} (Finset.coe_subset.mpr (by decide))
          (by unfold OMA.S_mo_267604.extensionIndep; decide)
      · rw [h23_indep.mem_closure_iff, Matroid.dep_iff]
        refine Or.inl ⟨?_, Set.insert_subset_iff.mpr ⟨h7_E, h23_indep.subset_ground⟩⟩
        have hset : (insert (7 : Fin 8) {2, 3} : Set (Fin 8)) =
            (({2, 3, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
          ext y; simp only [Set.mem_insert_iff, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_singleton_iff]; tauto
        rw [hset]
        exact h_not_indep_of_R {2, 3, 7} (Finset.coe_subset.mpr (by decide))
          (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have h0_cl : (0 : Fin 8) ∈ P.closure {6, 7} :=
      h_mem_closure67 h01_indep h67_01 (by decide)
    have h1_cl : (1 : Fin 8) ∈ P.closure {6, 7} := by
      have h10_indep : P.Indep ({1, 0} : Set (Fin 8)) := by
        simpa [Set.pair_comm] using h01_indep
      have h67_10 : ({6, 7} : Set (Fin 8)) ⊆ P.closure {1, 0} := by
        simpa [Set.pair_comm] using h67_01
      exact h_mem_closure67 h10_indep h67_10 (by decide)
    have h2_cl : (2 : Fin 8) ∈ P.closure {6, 7} :=
      h_mem_closure67 h23_indep h67_23 (by decide)
    have h012_sub : ({0, 1, 2} : Set (Fin 8)) ⊆ P.closure {6, 7} := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact h0_cl
      · exact h1_cl
      · exact h2_cl
    have h012_indep : P.Indep ({0, 1, 2} : Set (Fin 8)) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using
        h_indep_of_L {0, 1, 2} (by unfold OMA.S_mo_267604.extensionIndep; decide)
    have hle := h012_indep.encard_le_eRk_of_subset h012_sub
    rw [P.eRk_closure_eq] at hle
    have hcard3 : ({0, 1, 2} : Set (Fin 8)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by decide), Set.encard_pair (by decide : (1 : Fin 8) ≠ 2)]
      norm_num
    have hpair_le : ({6, 7} : Set (Fin 8)).encard ≤ 2 := by
      calc ({6, 7} : Set (Fin 8)).encard
          ≤ ({7} : Set (Fin 8)).encard + 1 := Set.encard_insert_le ({7} : Set (Fin 8)) (6 : Fin 8)
        _ = 2 := by rw [Set.encard_singleton]; norm_num
    have hle2 : P.eRk ({6, 7} : Set (Fin 8)) ≤ 2 :=
      (P.eRk_le_encard {6, 7}).trans hpair_le
    have h32 : (3 : ℕ∞) ≤ 2 := hcard3 ▸ hle.trans hle2
    exact absurd h32 (by decide)
