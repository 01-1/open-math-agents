import OMAStatements.S_mo_361651

open MeasureTheory
open scoped ENNReal

private lemma unif_Ioo {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) :
    OMA.S_mo_361651.unif n (Set.Ioo a b) =
      ENNReal.ofReal ((n : ℝ) * (min (1 / (n : ℝ)) b - a)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hnR
  rw [OMA.S_mo_361651.unif, ProbabilityTheory.cond_apply measurableSet_Ioo,
    Set.Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo, sub_zero, max_eq_right ha,
    ← ENNReal.ofReal_inv_of_pos hinv, one_div, inv_inv,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]

private lemma unif_Ioo_zero {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 1 / (n : ℝ) ≤ a) :
    OMA.S_mo_361651.unif n (Set.Ioo a b) = 0 := by
  have hnonneg : 0 ≤ a := le_trans (one_div_nonneg.mpr (Nat.cast_nonneg n)) ha
  rw [unif_Ioo hn hnonneg]
  have hle : (n : ℝ) * (min (1 / (n : ℝ)) b - a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (sub_nonpos.mpr (le_trans (min_le_left _ _) ha))
  exact ENNReal.ofReal_eq_zero.mpr hle

private lemma fail_odd_or_pos (N : Set ℕ) (h1 : 1 ∈ N) (h3 : 3 ∈ N) (hpos : ∀ n ∈ N, 0 < n) :
    OMA.S_mo_361651.FailsCondition5 N := by
  let A : Set ℝ := Set.Ioo (1 / 5 : ℝ) (2 / 3)
  let B : Set ℝ := Set.Ioo (1 / 5 : ℝ) (1 / 3) ∪ Set.Ioo (2 / 3 : ℝ) 1
  refine ⟨A, B, measurableSet_Ioo, measurableSet_Ioo.union measurableSet_Ioo, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hA : OMA.S_mo_361651.upper N A ≤ ENNReal.ofReal (3 / 5) := by
      refine iSup₂_le fun n hnN => ?_
      have hn : 0 < n := hpos n hnN
      dsimp only [A]
      by_cases h5 : 5 ≤ n
      · have h5' : 1 / (n : ℝ) ≤ 1 / 5 := by
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (Nat.cast_le.mpr h5)
        rw [unif_Ioo_zero hn h5']
        exact bot_le
      · rw [unif_Ioo hn (by norm_num)]
        interval_cases n <;> apply ENNReal.ofReal_le_ofReal <;> norm_num
    have hB : OMA.S_mo_361651.upper N B ≤ ENNReal.ofReal (7 / 15) := by
      refine iSup₂_le fun n hnN => ?_
      have hn : 0 < n := hpos n hnN
      dsimp only [B]
      refine le_trans (measure_union_le _ _) ?_
      by_cases h5 : 5 ≤ n
      · have h5' : 1 / (n : ℝ) ≤ 1 / 5 := by
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (Nat.cast_le.mpr h5)
        rw [unif_Ioo_zero hn h5', unif_Ioo_zero hn (le_trans h5' (by norm_num)), add_zero]
        exact bot_le
      · interval_cases n
        · rw [unif_Ioo (by norm_num) (by norm_num), unif_Ioo (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          norm_num
        all_goals
          rw [unif_Ioo (by norm_num) (by norm_num), unif_Ioo_zero (by norm_num) (by norm_num),
            add_zero]
          apply ENNReal.ofReal_le_ofReal
          norm_num
    have hAB_union : ENNReal.ofReal (4 / 5) ≤ OMA.S_mo_361651.upper N (A ∪ B) := by
      refine le_trans ?_ (le_iSup₂ (f := fun n _ => OMA.S_mo_361651.unif n (A ∪ B)) 1 h1)
      have hdisj : Disjoint (Set.Ioo (1 / 5 : ℝ) (2 / 3)) (Set.Ioo (2 / 3 : ℝ) 1) :=
        Set.disjoint_iff_forall_ne.mpr fun x hx y hy hxy => by linarith [hx.2, hy.1]
      have hsub : Set.Ioo (1 / 5 : ℝ) (2 / 3) ∪ Set.Ioo (2 / 3 : ℝ) 1 ⊆ A ∪ B :=
        Set.union_subset Set.subset_union_left
          (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
      refine le_trans ?_ (measure_mono hsub)
      rw [measure_union hdisj measurableSet_Ioo,
        unif_Ioo (by norm_num) (by norm_num), unif_Ioo (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    have hAB_inter : ENNReal.ofReal (2 / 5) ≤ OMA.S_mo_361651.upper N (A ∩ B) := by
      refine le_trans ?_ (le_iSup₂ (f := fun n _ => OMA.S_mo_361651.unif n (A ∩ B)) 3 h3)
      have hsub : Set.Ioo (1 / 5 : ℝ) (1 / 3) ⊆ A ∩ B :=
        Set.subset_inter (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) Set.subset_union_left
      refine le_trans ?_ (measure_mono hsub)
      rw [unif_Ioo (by norm_num) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    have hsum1 : OMA.S_mo_361651.upper N A + OMA.S_mo_361651.upper N B ≤
        ENNReal.ofReal (16 / 15) := by
      refine le_trans (add_le_add hA hB) ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    have hsum2 : ENNReal.ofReal (6 / 5) ≤
        OMA.S_mo_361651.upper N (A ∪ B) + OMA.S_mo_361651.upper N (A ∩ B) := by
      refine le_trans ?_ (add_le_add hAB_union hAB_inter)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    have hlt : ENNReal.ofReal (16 / 15) < ENNReal.ofReal (6 / 5) :=
      ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact lt_of_le_of_lt hsum1 (lt_of_lt_of_le hlt hsum2)

theorem OMA.solution : type_of% @OMA.S_mo_361651.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact fail_odd_or_pos _ (by decide) (by decide) fun n hn => Nat.pos_of_ne_zero (by
      rintro rfl; exact absurd hn (by decide))
  · let A : Set ℝ := Set.Ioo (1 / 10 : ℝ) (1 / 3)
    let B : Set ℝ := Set.Ioo (1 / 10 : ℝ) (1 / 6) ∪ Set.Ioo (1 / 3 : ℝ) (1 / 2)
    refine ⟨A, B, measurableSet_Ioo, measurableSet_Ioo.union measurableSet_Ioo, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      rcases hx with hx | hx
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · let N : Set ℕ := {n : ℕ | 0 < n ∧ Even n}
      have hA : OMA.S_mo_361651.upper N A ≤ ENNReal.ofReal (3 / 5) := by
        refine iSup₂_le fun n ⟨hn, heven⟩ => ?_
        dsimp only [A]
        by_cases h10 : 10 ≤ n
        · have h10' : 1 / (n : ℝ) ≤ 1 / 10 := by
            simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) (Nat.cast_le.mpr h10)
          rw [unif_Ioo_zero hn h10']
          exact bot_le
        · rw [unif_Ioo hn (by norm_num)]
          interval_cases n <;> first
            | exact absurd heven (by decide)
            | (apply ENNReal.ofReal_le_ofReal; norm_num)
      have hB : OMA.S_mo_361651.upper N B ≤ ENNReal.ofReal (7 / 15) := by
        refine iSup₂_le fun n ⟨hn, heven⟩ => ?_
        dsimp only [B]
        refine le_trans (measure_union_le _ _) ?_
        by_cases h10 : 10 ≤ n
        · have h10' : 1 / (n : ℝ) ≤ 1 / 10 := by
            simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) (Nat.cast_le.mpr h10)
          rw [unif_Ioo_zero hn h10', unif_Ioo_zero hn (le_trans h10' (by norm_num)), add_zero]
          exact bot_le
        · interval_cases n
          all_goals try exact absurd heven (by decide)
          · rw [unif_Ioo (by norm_num) (by norm_num), unif_Ioo (by norm_num) (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            apply ENNReal.ofReal_le_ofReal
            norm_num
          all_goals
            rw [unif_Ioo (by norm_num) (by norm_num), unif_Ioo_zero (by norm_num) (by norm_num),
              add_zero]
            apply ENNReal.ofReal_le_ofReal
            norm_num
      have hAB_union : ENNReal.ofReal (4 / 5) ≤ OMA.S_mo_361651.upper N (A ∪ B) := by
        refine le_trans ?_
          (le_iSup₂ (f := fun n _ => OMA.S_mo_361651.unif n (A ∪ B)) 2 ⟨by norm_num, by decide⟩)
        have hdisj : Disjoint (Set.Ioo (1 / 10 : ℝ) (1 / 3)) (Set.Ioo (1 / 3 : ℝ) (1 / 2)) :=
          Set.disjoint_iff_forall_ne.mpr fun x hx y hy hxy => by linarith [hx.2, hy.1]
        have hsub : Set.Ioo (1 / 10 : ℝ) (1 / 3) ∪ Set.Ioo (1 / 3 : ℝ) (1 / 2) ⊆ A ∪ B :=
          Set.union_subset Set.subset_union_left
            (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        refine le_trans ?_ (measure_mono hsub)
        rw [measure_union hdisj measurableSet_Ioo,
          unif_Ioo (by norm_num) (by norm_num), unif_Ioo (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num
      have hAB_inter : ENNReal.ofReal (2 / 5) ≤ OMA.S_mo_361651.upper N (A ∩ B) := by
        refine le_trans ?_
          (le_iSup₂ (f := fun n _ => OMA.S_mo_361651.unif n (A ∩ B)) 6 ⟨by norm_num, by decide⟩)
        have hsub : Set.Ioo (1 / 10 : ℝ) (1 / 6) ⊆ A ∩ B :=
          Set.subset_inter (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) Set.subset_union_left
        refine le_trans ?_ (measure_mono hsub)
        rw [unif_Ioo (by norm_num) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num
      have hsum1 : OMA.S_mo_361651.upper N A + OMA.S_mo_361651.upper N B ≤
          ENNReal.ofReal (16 / 15) := by
        refine le_trans (add_le_add hA hB) ?_
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num
      have hsum2 : ENNReal.ofReal (6 / 5) ≤
          OMA.S_mo_361651.upper N (A ∪ B) + OMA.S_mo_361651.upper N (A ∩ B) := by
        refine le_trans ?_ (add_le_add hAB_union hAB_inter)
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        norm_num
      have hlt : ENNReal.ofReal (16 / 15) < ENNReal.ofReal (6 / 5) :=
        ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
      exact lt_of_le_of_lt hsum1 (lt_of_lt_of_le hlt hsum2)
  · exact fail_odd_or_pos _ (by norm_num) (by norm_num) fun _ hn => hn
