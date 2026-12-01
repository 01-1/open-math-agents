import OMAStatements.S_mo_351565

open MeasureTheory Set
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351565.main) := by
  intro hmain
  let q : ℕ → ℚ := fun n => (Encodable.decode (α := ℚ) n).getD 0
  let rad : ℕ → ℝ := fun n => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n
  let U : Set ℝ := ⋃ n : ℕ, Set.Ioo ((q n : ℝ) - rad n) ((q n : ℝ) + rad n)
  have hU_open : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  let E : Set ℝ := Set.Icc 0 1 \ U
  have hE_meas : MeasurableSet E := measurableSet_Icc.diff hU_open.measurableSet
  let f : ℝ → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hE_meas
  obtain ⟨A, hA_null, hA⟩ := hmain 1 zero_lt_one f hf_meas
  have hU_vol : volume U ≤ 1 / 2 := by
    have h_tsum_real : (∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 / 2 := by
      rw [tsum_mul_left, tsum_geometric_two]
      norm_num
    calc
      volume U ≤ ∑' n : ℕ, volume (Set.Ioo ((q n : ℝ) - rad n) ((q n : ℝ) + rad n)) :=
        measure_iUnion_le _
      _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        refine tsum_congr fun n => ?_
        rw [Real.volume_Ioo]
        congr 1
        simp only [rad]
        ring
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_two).mul_left _)]
      _ = ENNReal.ofReal (1 / 2) := by rw [h_tsum_real]
      _ = 1 / 2 := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have hE_vol : (1 / 2 : ℝ≥0∞) ≤ volume E := by
    have hIcc : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ E ∪ U := fun x hx => by
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl ⟨hx, hxU⟩
    have hle : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ volume E + 1 / 2 := by
      calc
        (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
        _ = volume (Set.Icc (0 : ℝ) 1) := hIcc.symm
        _ ≤ volume (E ∪ U) := measure_mono hsub
        _ ≤ volume E + volume U := measure_union_le E U
        _ ≤ volume E + 1 / 2 := add_le_add_right hU_vol _
    exact ENNReal.le_of_add_le_add_right (by simp) hle
  let bad : Set ℝ := ({0} : Set ℝ) ∪ (A ∩ Set.Icc 0 1)
  have hbad_null : volume bad = 0 := by
    have hle : volume bad ≤ volume ({0} : Set ℝ) + volume (A ∩ Set.Icc 0 1) :=
      measure_union_le _ _
    rw [measure_singleton, hA_null, zero_add] at hle
    exact le_bot_iff.mp hle
  have hE_diff_ne : (E \ bad).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hE_sub : E ⊆ bad := Set.sdiff_eq_empty.mp h_empty
    have hle : (1 / 2 : ℝ≥0∞) ≤ 0 := hE_vol.trans ((measure_mono hE_sub).trans hbad_null.le)
    norm_num at hle
  obtain ⟨t, htE, ht_not_bad⟩ := hE_diff_ne
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := htE.1
  have ht_ne0 : t ≠ 0 := fun h => ht_not_bad (Or.inl h)
  have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 (Ne.symm ht_ne0)
  have ht_not_A : t ∉ A := fun h => ht_not_bad (Or.inr ⟨h, ht_Icc⟩)
  obtain ⟨δ, hδ_pos, N, hN_null, hN⟩ := hA t ht_Icc ht_not_A (1 / 2) (by norm_num)
  let a : ℝ := max 0 (t - δ)
  have ha_lt_t : a < t := max_lt ht_pos (sub_lt_self t hδ_pos)
  obtain ⟨r, har, hrt⟩ := exists_rat_btwn ha_lt_t
  let W : Set ℝ := U ∩ Set.Ioo a t
  have hW_open : IsOpen W := hU_open.inter isOpen_Ioo
  have hW_ne : W.Nonempty := by
    refine ⟨(r : ℝ), ?_, har, hrt⟩
    refine Set.mem_iUnion.mpr ⟨Encodable.encode r, ?_⟩
    have hq : q (Encodable.encode r) = r := by
      simp [q, Encodable.encodek]
    rw [hq]
    have hrad_pos : 0 < rad (Encodable.encode r) := by positivity
    exact ⟨sub_lt_self _ hrad_pos, lt_add_of_pos_right _ hrad_pos⟩
  have hW_pos : 0 < volume W := hW_open.measure_pos volume hW_ne
  have hW_sub : W ⊆ N ∩ Set.Icc 0 1 := by
    intro s ⟨hsU, hsa, hst⟩
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left 0 (t - δ)).trans hsa.le, hst.le.trans ht_Icc.2⟩
    have hs_gt : t - δ < s := (le_max_right 0 (t - δ)).trans_lt hsa
    refine ⟨?_, hs_Icc⟩
    by_contra hsN
    have hlt := hN s hs_Icc hs_gt hst.le hsN
    have hft : f t = 1 := Set.indicator_of_mem htE _
    have hs_not_E : s ∉ E := fun hsE => hsE.2 hsU
    have hfs : f s = 0 := Set.indicator_of_notMem hs_not_E _
    rw [hft, hfs] at hlt
    norm_num at hlt
  have hW_le : volume W ≤ 0 := (measure_mono hW_sub).trans hN_null.le
  exact (lt_of_lt_of_le hW_pos hW_le).false
