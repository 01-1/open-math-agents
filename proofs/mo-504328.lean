import OMAStatements.S_mo_504328

open OMA.S_mo_504328 Filter

theorem OMA.solution : type_of% @OMA.S_mo_504328.main := by
  intro X _ _ _ _ hc x hx u hu ht
  have hdef : deficits X 2 = {1} := by
    ext d
    constructor
    · rintro ⟨a, b, ha, hb, hsub, rfl⟩
      have hab : a = -b := eq_of_norm_eq_of_norm_add_eq (by rw [ha, norm_neg, hb])
        (by rw [← sub_eq_add_neg, hsub, ha, norm_neg, hb]; norm_num)
      simp [hab]
    · rintro rfl
      refine ⟨x, -x, hx, by simp [hx], ?_, by simp⟩
      rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by norm_num), hx]
      norm_num
  have hm2 : modulus X 2 = 1 := by simp [modulus, hdef]
  let ε : ℕ → ℝ := fun n => ‖u n + x‖
  have hmem : ∀ n, ε n ∈ Set.Icc (0 : ℝ) 2 := fun n =>
    ⟨norm_nonneg _, (norm_add_le (u n) x).trans (by rw [hu n, hx]; norm_num)⟩
  have hle : ∀ n, modulus X (ε n) ≤ 1 - ‖u n - x‖ / 2 := fun n => by
    refine csInf_le ⟨0, ?_⟩
      ⟨u n, -x, hu n, by simp [hx], by simp [ε, sub_neg_eq_add], by simp [sub_eq_add_neg]⟩
    rintro d ⟨a, b, ha, hb, -, rfl⟩
    have : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by rw [ha, hb]; norm_num)
    linarith
  have hle1 : ∀ n, 1 - ‖u n - x‖ / 2 ≤ 1 := fun n => by
    have := norm_nonneg (u n - x)
    linarith
  have hm_tendsto : Tendsto (fun n => modulus X (ε n)) atTop (nhds 1) := by
    rw [← hm2]
    exact (hc 2 (by norm_num)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hmem))
  have hmid : Tendsto (fun n => 1 - ‖u n - x‖ / 2) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hm_tendsto tendsto_const_nhds hle hle1
  have hsub : (fun n => ‖u n - x‖) = (fun n => 2 * (1 - (1 - ‖u n - x‖ / 2))) := by
    ext n; ring
  rw [hsub]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hmid).const_mul 2
