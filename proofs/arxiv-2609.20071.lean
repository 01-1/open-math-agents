import OMAStatements.S_arxiv_2609_20071
-- Credit: @Oceanswave

/-! Distinct rows share at most one column, so their 2-column subsets are pairwise disjoint
among the 15 pairs of `Fin 6`; using all 15 pairs plus singletons attains the first bound. -/

open scoped Classical
open OMA.S_arxiv_2609_20071 (RectangleFree)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20071.main := by
  let P : Finset (Finset (Fin 6)) := (Finset.univ : Finset (Fin 6)).powersetCard 2
  have hPcard : P.card = 15 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  refine ⟨fun m S hS => ?_, fun q => ?_⟩
  · have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i => (S i).powersetCard 2) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun t hti htj => by
        rw [Finset.mem_powersetCard] at hti htj
        have hle := Finset.card_le_card (Finset.subset_inter hti.1 htj.1)
        have h1 := hS hij; omega
    have hpair : ∑ i : Fin m, (S i).card.choose 2 ≤ 15 :=
      calc ∑ i : Fin m, (S i).card.choose 2
          = ∑ i : Fin m, ((S i).powersetCard 2).card := by simp only [Finset.card_powersetCard]
        _ = (Finset.univ.biUnion (fun i : Fin m => (S i).powersetCard 2)).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ P.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ =>
            Finset.powersetCard_mono (Finset.subset_univ (S i)))
        _ = 15 := hPcard
    have hstep : ∀ k : ℕ, (k + 1).choose 2 = k + k.choose 2 := fun k => by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    have hle1 : ∀ k : ℕ, k ≤ 1 + k.choose 2 := fun k => by
      induction k with | zero => simp | succ k _ => rw [hstep]; omega
    have hle2 : ∀ k : ℕ, 2 * k ≤ 3 + k.choose 2 := fun k => by
      induction k with | zero => simp | succ k ih => rw [hstep]; omega
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle1 (S i).card
    have hs2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle2 (S i).card
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hs1 hs2
    rw [← Finset.mul_sum] at hs2
    simp only [smul_eq_mul] at hs1 hs2; omega
  · have hPf : Fintype.card P = 15 := by rw [Fintype.card_coe]; exact hPcard
    let e : Fin 15 ≃ P := (Fintype.equivFinOfCardEq hPf).symm
    let S : Fin (15 + q) → Finset (Fin 6) := fun i =>
      if h : i.val < 15 then (e ⟨i.val, h⟩).val else {0}
    refine ⟨S, fun i j hij => ?_, ?_⟩
    · by_cases hi : i.val < 15
      · by_cases hj : j.val < 15
        · simp only [S, dif_pos hi, dif_pos hj]
          have hci := (Finset.mem_powersetCard.mp (e ⟨i.val, hi⟩).2).2
          have hcj := (Finset.mem_powersetCard.mp (e ⟨j.val, hj⟩).2).2
          by_contra hgt
          have hgt' : 2 ≤ ((e ⟨i.val, hi⟩).val ∩ (e ⟨j.val, hj⟩).val).card := Nat.lt_of_not_ge hgt
          have heqi : (e ⟨i.val, hi⟩).val ∩ (e ⟨j.val, hj⟩).val = (e ⟨i.val, hi⟩).val :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have heqj : (e ⟨i.val, hi⟩).val ∩ (e ⟨j.val, hj⟩).val = (e ⟨j.val, hj⟩).val :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hij' : (⟨i.val, hi⟩ : Fin 15) = ⟨j.val, hj⟩ :=
            e.injective (Subtype.ext (heqi.symm.trans heqj))
          exact hij (Fin.ext (Fin.mk.inj hij'))
        · simp only [S, dif_neg hj]
          exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      · simp only [S, dif_neg hi]
        exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    · rw [Fin.sum_univ_add]
      have hL : ∀ i : Fin 15, (S (Fin.castAdd q i)).card = 2 := fun i => by
        simp only [S, Fin.val_castAdd, dif_pos i.isLt]
        exact (Finset.mem_powersetCard.mp (e ⟨i.val, i.isLt⟩).2).2
      have hR : ∀ i : Fin q, (S (Fin.natAdd 15 i)).card = 1 := fun i => by
        have hnot : ¬ (Fin.natAdd 15 i).val < 15 := by rw [Fin.val_natAdd]; omega
        simp only [S, dif_neg hnot, Finset.card_singleton]
      simp [hL, hR]; omega
