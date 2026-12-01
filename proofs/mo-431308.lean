import OMAStatements.S_mo_431308

namespace OMA.X_mo_431308

open MeasureTheory Set Filter OMA.S_mo_431308
open scoped Topology

noncomputable def h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

lemma h_pos (n : ℕ) : 0 < h n := by unfold h; positivity

lemma h_le (n : ℕ) : h n ≤ 1 / 2 := by
  unfold h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

noncomputable def bump (n : ℕ) (t : ℝ) : ℝ := 6 / h n ^ 3 * t * (h n - t)

noncomputable def g (n : ℕ) : ℝ → ℝ := (Icc 0 (h n)).indicator (bump n)

noncomputable def k (n : ℕ) (t : ℝ) : ℂ := (g n t : ℂ)

lemma g_nonneg (n : ℕ) (t : ℝ) : 0 ≤ g n t := by
  unfold g
  apply Set.indicator_nonneg
  intro t ht
  unfold bump
  have := h_pos n
  have h1 : 0 ≤ t := ht.1
  have h2 : 0 ≤ h n - t := by linarith [ht.2]
  positivity

lemma bump_cont (n : ℕ) : Continuous (bump n) := by unfold bump; fun_prop

lemma g_int (n : ℕ) : Integrable (g n) := by
  unfold g
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (bump_cont n).integrableOn_Icc

lemma sub_dom (n : ℕ) : Icc 0 (h n) ⊆ Ico (0:ℝ) 1 := by
  intro t ht
  exact ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith [h_le n])⟩

lemma g_integral (n : ℕ) : ∫ t in Ico (0 : ℝ) 1, g n t = 1 := by
  unfold g
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right (sub_dom n),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (h_pos n).le]
  unfold bump
  have hp := h_pos n
  have e : (fun t => 6 / h n ^ 3 * t * (h n - t)) =
      fun t => (6 / h n ^ 2) * t - (6 / h n ^ 3) * t ^ 2 := by
    funext t; field_simp
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · field_simp; ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _

lemma tail_zero (n : ℕ) (δ : ℝ) (hδ : h n ≤ δ) : tail k n δ = 0 := by
  unfold tail
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have h1 : δ < |t| := ht.2.1
  have h0 : 0 ≤ t := ht.1.1
  rw [abs_of_nonneg h0] at h1
  have : t ∉ Icc 0 (h n) := fun hm => by linarith [hm.2]
  simp [k, g, Set.indicator_of_notMem this]

lemma eventually_h_le (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, h n ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold h
  rw [div_le_iff₀ (by positivity)]
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hδ] at hN
  nlinarith

end OMA.X_mo_431308

open MeasureTheory Set Filter OMA.X_mo_431308 in
theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨k, 1 / 2, ⟨?_, ?_, ?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro n
    exact (g_int n).ofReal.integrableOn
  · intro n
    unfold k
    rw [integral_complex_ofReal, g_integral]; simp
  · refine ⟨1, fun n => le_of_eq ?_⟩
    have : (fun t => ‖k n t‖) = fun t => g n t := by
      funext t; simp [k, abs_of_nonneg (g_nonneg n t)]
    rw [this, g_integral]
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_h_le δ hδ.1] with n hn
    exact (tail_zero n δ hn).symm
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ, eventually_ge_atTop 1] with n hn hn1
    refine (tail_zero n (δ n) ?_).symm
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hr : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
        _ = n := Real.rpow_one _
    have hpos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    refine le_trans ?_ hn.1.le
    unfold h
    rw [div_le_div_iff₀ (by positivity) hpos]
    linarith
