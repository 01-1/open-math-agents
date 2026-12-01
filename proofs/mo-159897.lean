import OMAStatements.S_mo_159897

namespace OMA.P_mo_159897

open scoped BigOperators Topology
open OMA.S_mo_159897

theorem solution :
    ¬ (∀ (n : ℕ) (E : Set (Fin n → ℝ)) (p : Fin n → ℝ)
        (c : ℕ → Fin n → ℝ),
      IsClosed E → Convex ℝ E →
      (∀ x ∈ E, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1) →
      p ∈ E → (∀ i, 0 < p i) →
      (∀ x ∈ E, x ≠ p → entropy x < entropy p) →
      (∀ i, Filter.Tendsto (fun k => c k i) Filter.atTop (𝓝 (Real.log (p i)))) →
      ∃ q : ℕ → Fin n → ℝ,
        (∀ k, q k ∈ E ∧ ∀ x ∈ E, score x (c k) ≤ score (q k) (c k)) ∧
        Filter.Tendsto q Filter.atTop (𝓝 p)) := by
  intro h
  let E : Set (Fin 2 → ℝ) := { x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 }
  let p : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  let c : ℕ → Fin 2 → ℝ := fun k i =>
    if i = 0 then Real.log (1 / 2 : ℝ) - 1 / ((k : ℝ) + 1) else Real.log (1 / 2 : ℝ)
  have hE_closed : IsClosed E := by
    have h1 : IsClosed { x : Fin 2 → ℝ | ∀ i, 0 ≤ x i } := by
      rw [show { x : Fin 2 → ℝ | ∀ i, 0 ≤ x i } = ⋂ i : Fin 2, { x | 0 ≤ x i } by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { x : Fin 2 → ℝ | (∑ i, x i) = 1 } :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hE_convex : Convex ℝ E := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    have hxsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hysum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
    linear_combination a * hxsum + b * hysum + hab
  have hE_simp : ∀ x ∈ E, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 := fun _ hx => hx
  have hp_mem : p ∈ E := ⟨fun _ => by norm_num, by simp [p]⟩
  have hp_pos : ∀ i, 0 < p i := fun _ => by norm_num
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hp_ent : entropy p = Real.log 2 := by
    simp only [entropy, p, Fin.sum_univ_two, hlog_half]
    ring
  have hE_ent : ∀ x ∈ E, x ≠ p → entropy x < entropy p := by
    intro x hx hne
    rw [hp_ent]
    simp only [entropy, Fin.sum_univ_two]
    have hx0 : 0 ≤ x 0 := hx.1 0
    have hx1 : 0 ≤ x 1 := hx.1 1
    have hxsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hx0_ne : x 0 ≠ 1 / 2 := by
      intro h0
      apply hne
      ext i
      fin_cases i
      · exact h0
      · dsimp [p]; linarith
    have hx1_ne : x 1 ≠ 1 / 2 := by
      intro h1
      apply hne
      ext i
      fin_cases i
      · dsimp [p]; linarith
      · exact h1
    have hlog_2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ t : ℝ, 0 ≤ t → t ≠ 1 / 2 → t * Real.log t > t * (-Real.log 2) + (t - 1 / 2) := by
      intro t ht ht_ne
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [zero_mul, zero_sub]
        linarith
      · have hpos : 0 < 1 / (2 * t) := by positivity
        have hne1 : 1 / (2 * t) ≠ 1 := by
          intro h1
          apply ht_ne
          have h2t : 2 * t = 1 := by
            have := congr_arg (fun z => z * (2 * t)) h1
            field_simp at this
            linarith
          linarith
        have hlt := Real.log_lt_sub_one_of_pos hpos hne1
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) ht_pos.ne'] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt ht_pos
        have hsimp : t * ((2 * t)⁻¹ - 1) = 1 / 2 - t := by
          field_simp [ht_pos.ne']
        rw [hsimp] at hmul
        linarith
    have ht0 := hterm (x 0) hx0 hx0_ne
    have ht1 := hterm (x 1) hx1 hx1_ne
    have hsumlog : x 0 * -Real.log 2 + x 1 * -Real.log 2 = -Real.log 2 := by
      linear_combination -Real.log 2 * hxsum
    linarith
  have hc_lim : ∀ i, Filter.Tendsto (fun k => c k i) Filter.atTop (𝓝 (Real.log (p i))) := by
    intro i
    fin_cases i
    · have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hsub := tendsto_const_nhds (x := Real.log (1 / 2 : ℝ)) |>.sub ht
      simpa [c, p] using hsub
    · simp [c, p]
  obtain ⟨q, hq_opt, hq_lim⟩ := h 2 E p c hE_closed hE_convex hE_simp hp_mem hp_pos hE_ent hc_lim
  let x0 : Fin 2 → ℝ := ![1, 0]
  have hx0_mem : x0 ∈ E := by
    refine ⟨fun i => by fin_cases i <;> norm_num [x0], ?_⟩
    simp [x0, Fin.sum_univ_two]
  have hge1 : ∀ k : ℕ, 1 ≤ q k 0 := by
    intro k
    have hle := (hq_opt k).2 x0 hx0_mem
    have hq_mem := (hq_opt k).1
    have hq_sum : q k 0 + q k 1 = 1 := by simpa [Fin.sum_univ_two] using hq_mem.2
    simp only [score, Fin.sum_univ_two, x0, Matrix.cons_val_zero, Matrix.cons_val_one, c] at hle
    norm_num at hle
    have hsumlog : (q k 0 + q k 1) * Real.log (1 / 2) = Real.log (1 / 2) := by
      rw [hq_sum, one_mul]
    have hdiff : (1 - q k 0) * ((k : ℝ) + 1)⁻¹ ≤ 0 := by
      linarith
    have hinv_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rcases mul_nonpos_iff.mp hdiff with ⟨_, hk0⟩ | ⟨hnum, _⟩
    · linarith
    · linarith
  have hq0_lim : Filter.Tendsto (fun k => q k 0) Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [p] using (tendsto_pi_nhds.mp hq_lim 0)
  have hbad : (1 : ℝ) ≤ 1 / 2 :=
    ge_of_tendsto hq0_lim (Filter.Eventually.of_forall hge1)
  norm_num at hbad

end OMA.P_mo_159897

theorem OMA.solution : type_of% @OMA.S_mo_159897.main := OMA.P_mo_159897.solution
