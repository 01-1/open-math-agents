import OMAStatements.S_mo_408317

namespace OMA.S_mo_408317.Proof

open OMA.S_mo_408317

private lemma Q_nonneg {r : ℚ} (hr : 0 < r) : 0 ≤ Q r := by
  unfold Q
  split_ifs with h1
  · exact le_rfl
  · have hnum : (0 : ℝ) < (r.num : ℝ) := by
      exact_mod_cast Rat.num_pos.mpr hr
    have hden : (0 : ℝ) < (r.den : ℝ) := by
      exact_mod_cast r.den_pos
    have hne : (r.num : ℤ) ≠ (r.den : ℤ) := by
      intro heq
      apply h1
      rw [← Rat.num_div_den r, heq]
      push_cast
      exact div_self (by exact_mod_cast r.den_nz)
    have habs_pos : (0 : ℝ) < |((r.num - r.den : ℤ) : ℝ)| := by
      rw [abs_pos]
      exact_mod_cast sub_ne_zero.mpr hne
    have habs_lt : |((r.num - r.den : ℤ) : ℝ)| < ((r.num + r.den : ℤ) : ℝ) := by
      push_cast
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have hlog_lt : Real.log |((r.num - r.den : ℤ) : ℝ)| <
        Real.log ((r.num + r.den : ℤ) : ℝ) :=
      Real.log_lt_log habs_pos habs_lt
    exact one_div_nonneg.mpr (sub_nonneg.mpr hlog_lt.le)

private lemma Q_eq_of_one_lt {r : ℚ} (hr : 1 < r) :
    Q r = 1 / Real.log (((r : ℝ) + 1) / ((r : ℝ) - 1)) := by
  unfold Q
  rw [if_neg hr.ne']
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hr_cast : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hnum_gt_den : (r.den : ℝ) < (r.num : ℝ) := by
    have h := hr_cast
    rw [Rat.cast_def] at h
    simpa using (lt_div_iff₀ hden_pos).mp h
  have hsub_pos : (0 : ℝ) < (r.num : ℝ) - (r.den : ℝ) := sub_pos.mpr hnum_gt_den
  have hadd_pos : (0 : ℝ) < (r.num : ℝ) + (r.den : ℝ) := by linarith
  have habs : |((r.num - r.den : ℤ) : ℝ)| = (r.num : ℝ) - (r.den : ℝ) := by
    push_cast
    exact abs_of_pos hsub_pos
  have hratio : (((r : ℝ) + 1) / ((r : ℝ) - 1)) =
      ((r.num : ℝ) + (r.den : ℝ)) / ((r.num : ℝ) - (r.den : ℝ)) := by
    rw [Rat.cast_def]
    field_simp [hden_pos.ne']
  rw [habs, hratio, Real.log_div hadd_pos.ne' hsub_pos.ne']
  push_cast
  rfl

private lemma Q_le_of_one_lt {r : ℚ} {M : ℝ} (hr : 1 < r) (hM1 : 1 < M)
    (hbound : M ≤ ((r : ℝ) + 1) / ((r : ℝ) - 1)) :
    Q r ≤ 1 / Real.log M := by
  rw [Q_eq_of_one_lt hr]
  have hM_pos : 0 < M := lt_trans zero_lt_one hM1
  have hlog_M : 0 < Real.log M := Real.log_pos hM1
  have hlog_le : Real.log M ≤ Real.log (((r : ℝ) + 1) / ((r : ℝ) - 1)) :=
    Real.log_le_log hM_pos hbound
  exact one_div_le_one_div_of_le hlog_M hlog_le

end OMA.S_mo_408317.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408317.main) := by
  intro h
  have hC2_pos : 0 < OMA.S_mo_408317.C 2 := h.1 2 (by norm_num) (by norm_num)
  let S : Set ℝ :=
    {s : ℝ | ∃ l : List (ℚ × ℕ), (∀ x ∈ l, 0 < x.1) ∧
      (l.map (fun x => x.1 ^ x.2)).prod = (2 : ℚ) ∧
      s = (l.map (fun x => OMA.S_mo_408317.Q x.1)).sum}
  have hbdd : BddBelow S := by
    refine ⟨0, fun s hs => ?_⟩
    rcases hs with ⟨l, hl_pos, _, rfl⟩
    exact List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact OMA.S_mo_408317.Proof.Q_nonneg (hl_pos x hx)
  have hle : OMA.S_mo_408317.C 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp Real.tendsto_log_atTop) (2 / ε + 1))
    obtain ⟨m, hm1, hmM⟩ : ∃ m : ℕ, 1 ≤ m ∧ M ≤ (2 * m : ℝ) := by
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨max k 1, le_max_right _ _, ?_⟩
      have h1 : M ≤ (k : ℝ) := hk.le
      have h2 : (k : ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast le_max_left k 1
      have h3 : ((max k 1 : ℕ) : ℝ) ≤ 2 * ((max k 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm2_gt1 : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hlog_ge : 2 / ε < Real.log (2 * (m : ℝ)) := by
      have := hM (2 * (m : ℝ)) hmM
      linarith
    have hlog_pos : 0 < Real.log (2 * (m : ℝ)) := by
      have : 0 < 2 / ε := div_pos zero_lt_two hε
      linarith
    let r₁ : ℚ := ((m : ℚ) + 1) / (m : ℚ)
    have hr₁_gt1 : 1 < r₁ := by
      dsimp [r₁]
      rw [one_lt_div (by exact_mod_cast hm1)]
      linarith
    have hex_pow : ∃ k : ℕ, (2 : ℚ) < r₁ ^ (k + 1) := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 : ℚ) hr₁_gt1
      refine ⟨N, lt_of_lt_of_le hN ?_⟩
      exact pow_le_pow_right₀ hr₁_gt1.le (Nat.le_succ N)
    classical
    let t : ℕ := Nat.find hex_pow
    have ht_gt : (2 : ℚ) < r₁ ^ (t + 1) := Nat.find_spec hex_pow
    have ht_le : r₁ ^ t ≤ (2 : ℚ) := by
      cases ht : t with
      | zero => simp
      | succ k =>
        have hk : ¬ (2 : ℚ) < r₁ ^ (k + 1) :=
          Nat.find_min hex_pow (by change k < t; rw [ht]; exact Nat.lt_succ_self k)
        exact not_lt.mp hk
    let r₂ : ℚ := 2 / r₁ ^ t
    have hr₁_pos : 0 < r₁ := lt_trans zero_lt_one hr₁_gt1
    have hr₂_ge1 : 1 ≤ r₂ := by
      dsimp [r₂]
      exact (one_le_div (pow_pos hr₁_pos t)).mpr ht_le
    have hr₂_lt_r₁ : r₂ < r₁ := by
      dsimp [r₂]
      rw [div_lt_iff₀ (pow_pos hr₁_pos t)]
      simpa [pow_succ'] using ht_gt
    have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one hr₂_ge1
    have hQ1 : OMA.S_mo_408317.Q r₁ ≤ 1 / Real.log (2 * (m : ℝ)) := by
      refine OMA.S_mo_408317.Proof.Q_le_of_one_lt hr₁_gt1 hm2_gt1 ?_
      have hr₁_cast : (r₁ : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by
        dsimp [r₁]; push_cast; rfl
      rw [hr₁_cast]
      have hcalc : (((m : ℝ) + 1) / (m : ℝ) + 1) / (((m : ℝ) + 1) / (m : ℝ) - 1) =
          2 * (m : ℝ) + 1 := by
        field_simp [hm_pos.ne']
        ring
      rw [hcalc]
      linarith
    have hQ2 : OMA.S_mo_408317.Q r₂ ≤ 1 / Real.log (2 * (m : ℝ)) := by
      rcases eq_or_lt_of_le hr₂_ge1 with hr2_eq | hr2_gt1
      · rw [← hr2_eq]
        simp only [OMA.S_mo_408317.Q, ↓reduceIte]
        exact one_div_nonneg.mpr hlog_pos.le
      · refine OMA.S_mo_408317.Proof.Q_le_of_one_lt hr2_gt1 hm2_gt1 ?_
        have hr2_cast_gt1 : (1 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr2_gt1
        have hr2_cast_lt : (r₂ : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := by
          have : (r₂ : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₂_lt_r₁
          simpa [r₁] using this
        have hsub_pos : 0 < (r₂ : ℝ) - 1 := sub_pos.mpr hr2_cast_gt1
        have hsub_lt : (r₂ : ℝ) - 1 < 1 / (m : ℝ) := by
          have : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
            field_simp [hm_pos.ne']
            ring
          linarith
        have hnum_gt : 2 < (r₂ : ℝ) + 1 := by linarith
        rw [le_div_iff₀ hsub_pos]
        have hmul : 2 * (m : ℝ) * ((r₂ : ℝ) - 1) < 2 * (m : ℝ) * (1 / (m : ℝ)) :=
          mul_lt_mul_of_pos_left hsub_lt (by linarith)
        have hm_inv : 2 * (m : ℝ) * (1 / (m : ℝ)) = 2 := by
          field_simp [hm_pos.ne']
        linarith
    have hmem : OMA.S_mo_408317.Q r₁ + OMA.S_mo_408317.Q r₂ ∈ S := by
      refine ⟨[(r₁, t), (r₂, 1)], ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      · simp [r₂, pow_one, mul_div_cancel₀ _ (pow_pos hr₁_pos t).ne']
      · simp
    have hsInf_le : OMA.S_mo_408317.C 2 ≤ OMA.S_mo_408317.Q r₁ + OMA.S_mo_408317.Q r₂ :=
      csInf_le hbdd hmem
    have hsum_le : OMA.S_mo_408317.Q r₁ + OMA.S_mo_408317.Q r₂ ≤ 2 / Real.log (2 * (m : ℝ)) := by
      linarith [show (1 / Real.log (2 * (m : ℝ))) + (1 / Real.log (2 * (m : ℝ))) =
        2 / Real.log (2 * (m : ℝ)) by ring]
    have hdiv_lt : 2 / Real.log (2 * (m : ℝ)) < ε := by
      rw [div_lt_iff₀ hlog_pos]
      rw [div_lt_iff₀ hε] at hlog_ge
      linarith
    linarith
  linarith
