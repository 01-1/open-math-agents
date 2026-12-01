import OMAStatements.S_mo_429948

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq
  let r (n i : ℕ) : ℝ := 1 / (2 ^ (i + 2) * ((n : ℝ) + 1))
  let I (n i : ℕ) := Ioo ((q i : ℝ) - r n i) ((q i : ℝ) + r n i)
  let U (n : ℕ) := ⋃ i, I n i
  change IsGδ (⋂ n, U n) ∧ volume (⋂ n, U n) = 0 ∧
    Dense ((⋂ n, U n) \ range ((↑) : ℚ → ℝ))
  have ho (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun _ => isOpen_Ioo
  have hd (n : ℕ) : Dense (U n) := by
    apply Rat.isDenseEmbedding_coe_real.dense.mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨i, rfl⟩ := hq a
    apply mem_iUnion.2
    have hr : 0 < r n i := by dsimp [r]; positivity
    exact ⟨i, sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  have hg : IsGδ (⋂ n, U n) := IsGδ.iInter fun n => (ho n).isGδ
  refine ⟨hg, ?_, ?_⟩
  · have hv (n : ℕ) : volume (⋂ n, U n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      calc
        volume (⋂ n, U n) ≤ volume (U n) := measure_mono (iInter_subset U n)
        _ ≤ ∑' i, volume (I n i) := measure_iUnion_le _
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          have hlen (i : ℕ) :
              volume (I n i) = ENNReal.ofReal ((1 / 2 : ℝ)^i * (1 / (2 * ((n : ℝ) + 1)))) := by
            dsimp [I]
            rw [Real.volume_Ioo]
            congr 1
            simp only [r, pow_add, one_div, inv_pow]
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp
            <;> ring
          simp_rw [hlen]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
              (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _), tsum_mul_right,
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          <;> ring
    by_contra hn
    have hf : volume (⋂ n, U n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hv 0)
    have hp := ENNReal.toReal_pos hn hf
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (volume (⋂ n, U n)).toReal)
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hv n)
    rw [ENNReal.toReal_ofReal (by positivity)] at hb
    have hnp : 0 < (n : ℝ) + 1 := by positivity
    have h₁ := (le_div_iff₀ hnp).1 hb
    have h₂ := (div_lt_iff₀ hp).1 hn
    nlinarith
  · exact Dense.inter_of_Gδ hg IsGδ.setOfPred_irrational
      (dense_iInter_of_isOpen_nat ho hd) dense_irrational
