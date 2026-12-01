import OMAStatements.S_mo_512628

open OMA.S_mo_512628
open Filter Topology

private noncomputable def zseq (j : ℕ) : ℂ := ((2 : ℂ) ^ j)⁻¹

private noncomputable def coeff (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (zseq k - zseq j)

private lemma zseq_ne_of_lt {j k : ℕ} (hjk : j < k) : zseq k ≠ zseq j := by
  intro h
  have hpow : (2 : ℂ) ^ j = (2 : ℂ) ^ k := by
    have hinv : ((2 : ℂ) ^ k)⁻¹ = ((2 : ℂ) ^ j)⁻¹ := h
    exact (inv_inj.mp hinv).symm
  have hnorm : ‖(2 : ℂ) ^ j‖ = ‖(2 : ℂ) ^ k‖ := congrArg norm hpow
  simp only [norm_pow, Complex.norm_ofNat] at hnorm
  have hlt : (2 : ℝ) ^ j < (2 : ℝ) ^ k :=
    pow_lt_pow_right₀ (by norm_num) hjk
  linarith

private lemma coeff_ne_zero (k : ℕ) : coeff k ≠ 0 := by
  rw [coeff, Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (zseq_ne_of_lt (Finset.mem_range.mp hj))

private noncomputable def chooseNext {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖)
    (k : ℕ) (prev : Fin k → B) :
    { x : B // ‖x‖ ≤ (1 / 10 : ℝ) ^ k ∧
      (k : ℝ) + 1 < ‖T (∑ n : Fin k, (∏ j ∈ Finset.range n.val, (zseq k - zseq j)) • prev n) +
        coeff k * T x‖ } := by
  let S : ℂ := T (∑ n : Fin k, (∏ j ∈ Finset.range n.val, (zseq k - zseq j)) • prev n)
  let C : ℝ := (‖S‖ + (k : ℝ) + 1) / ‖coeff k‖ * (10 : ℝ) ^ k
  have hex : ∃ y : B, C * ‖y‖ < ‖T y‖ := by
    by_contra hnot
    push Not at hnot
    exact hT ⟨C, hnot⟩
  let y : B := Classical.choose hex
  have hy : C * ‖y‖ < ‖T y‖ := Classical.choose_spec hex
  have hy_pos : 0 < ‖y‖ := by
    by_contra hnot
    have hy0 : ‖y‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg y)
    have hy_vec : y = 0 := norm_eq_zero.mp hy0
    rw [hy_vec, map_zero, norm_zero, mul_zero] at hy
    simp at hy
  let r : ℝ := (1 / 10 : ℝ) ^ k / ‖y‖
  have hr_pos : 0 < r := by positivity
  let x : B := (r : ℂ) • y
  refine ⟨x, ?_, ?_⟩
  · have hnorm : ‖x‖ = (1 / 10 : ℝ) ^ k := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      dsimp [r]
      field_simp [hy_pos.ne']
    exact hnorm.le
  · have hTx : ‖T x‖ = r * ‖T y‖ := by
      change ‖T ((r : ℂ) • y)‖ = r * ‖T y‖
      rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hcoeff_pos : 0 < ‖coeff k‖ := norm_pos_iff.mpr (coeff_ne_zero k)
    have hmul : (‖S‖ + (k : ℝ) + 1) / ‖coeff k‖ < ‖T x‖ := by
      rw [hTx]
      have hrC : r * (C * ‖y‖) < r * ‖T y‖ := mul_lt_mul_of_pos_left hy hr_pos
      have heq : r * (C * ‖y‖) = (‖S‖ + (k : ℝ) + 1) / ‖coeff k‖ := by
        dsimp [r, C]
        have hpow : (1 / 10 : ℝ) ^ k * (10 : ℝ) ^ k = 1 := by
          rw [← mul_pow]
          norm_num
        field_simp [hy_pos.ne', hcoeff_pos.ne']
        exact hpow
      linarith
    have hprod : ‖S‖ + (k : ℝ) + 1 < ‖coeff k * T x‖ := by
      rw [norm_mul]
      calc ‖S‖ + (k : ℝ) + 1 = ‖coeff k‖ * ((‖S‖ + (k : ℝ) + 1) / ‖coeff k‖) := by
            field_simp [hcoeff_pos.ne']
        _ < ‖coeff k‖ * ‖T x‖ := mul_lt_mul_of_pos_left hmul hcoeff_pos
    have hrev : ‖coeff k * T x‖ - ‖S‖ ≤ ‖S + coeff k * T x‖ := by
      calc ‖coeff k * T x‖ - ‖S‖ = ‖coeff k * T x‖ - ‖-S‖ := by rw [norm_neg]
        _ ≤ ‖coeff k * T x - (-S)‖ := norm_sub_norm_le _ _
        _ = ‖S + coeff k * T x‖ := by rw [sub_neg_eq_add, add_comm]
    linarith

private noncomputable def seqA {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) : ℕ → B
  | k => (chooseNext T hT k (fun i => seqA T hT i.val)).val

private lemma seqA_norm_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) (k : ℕ) :
    ‖seqA T hT k‖ ≤ (1 / 10 : ℝ) ^ k := by
  rw [seqA]
  exact (chooseNext T hT k (fun i => seqA T hT i.val)).2.1

private lemma seqA_large {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖) (k : ℕ) :
    (k : ℝ) + 1 <
      ‖T (∑ n ∈ Finset.range (k + 1), (∏ j ∈ Finset.range n, (zseq k - zseq j)) • seqA T hT n)‖ := by
  have hsum : ∑ n ∈ Finset.range (k + 1), (∏ j ∈ Finset.range n, (zseq k - zseq j)) • seqA T hT n =
      (∑ n : Fin k, (∏ j ∈ Finset.range n.val, (zseq k - zseq j)) • seqA T hT n.val) +
        coeff k • seqA T hT k := by
    rw [Finset.sum_range_succ, Finset.sum_range]
    rfl
  rw [hsum, map_add, map_smul, smul_eq_mul]
  conv_rhs => rw [seqA]
  exact (chooseNext T hT k (fun i => seqA T hT i.val)).2.2

theorem OMA.solution : type_of% @OMA.S_mo_512628.main := by
  intro B _ _ _ T hT
  let U : Set ℂ := Metric.ball (0 : ℂ) 2
  have hU : IsOpen U := Metric.isOpen_ball
  let F : ℕ → ℂ → B := fun n z => (∏ j ∈ Finset.range n, (z - zseq j)) • seqA T hT n
  let f : ℂ → B := fun z => ∑' n : ℕ, F n z
  refine ⟨U, hU, f, ?_, ?_⟩
  · have hu : Summable (fun n : ℕ => (3 / 10 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
      intro n
      apply Differentiable.differentiableOn
      have hprod : Differentiable ℂ (fun z : ℂ => ∏ j ∈ Finset.range n, (z - zseq j)) := by
        fun_prop
      exact hprod.smul_const (seqA T hT n)
    have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ (3 / 10 : ℝ) ^ n := by
      intro n w hw
      have hw_lt : ‖w‖ < 2 := by simpa [U, Metric.mem_ball, Complex.dist_eq] using hw
      have hterm : ∀ j : ℕ, ‖w - zseq j‖ ≤ 3 := fun j => by
        have hz_le : ‖zseq j‖ ≤ 1 := by
          rw [zseq, norm_inv, norm_pow, Complex.norm_ofNat]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        calc ‖w - zseq j‖ ≤ ‖w‖ + ‖zseq j‖ := norm_sub_le w (zseq j)
          _ ≤ 2 + 1 := by linarith
          _ = 3 := by norm_num
      have hprod_le : ‖∏ j ∈ Finset.range n, (w - zseq j)‖ ≤ (3 : ℝ) ^ n := by
        calc ‖∏ j ∈ Finset.range n, (w - zseq j)‖
            = ∏ j ∈ Finset.range n, ‖w - zseq j‖ := norm_prod _ _
          _ ≤ ∏ _j ∈ Finset.range n, (3 : ℝ) :=
              Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hterm j)
          _ = (3 : ℝ) ^ n := by simp
      calc ‖F n w‖ = ‖∏ j ∈ Finset.range n, (w - zseq j)‖ * ‖seqA T hT n‖ := norm_smul _ _
        _ ≤ (3 : ℝ) ^ n * (1 / 10 : ℝ) ^ n :=
            mul_le_mul hprod_le (seqA_norm_le T hT n) (norm_nonneg _) (by positivity)
        _ = (3 / 10 : ℝ) ^ n := by
            rw [← mul_pow]
            norm_num
    exact Complex.differentiableOn_tsum_of_summable_norm hu hf_diff hU hF_le
  · intro hcont
    have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
    have hcont0 : ContinuousAt (fun z => T (f z)) 0 := (hcont 0 h0U).continuousAt (hU.mem_nhds h0U)
    have hz_tend : Tendsto zseq atTop (nhds 0) := by
      have hpow : Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rw [Metric.tendsto_atTop] at hpow ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hpow ε hε
      refine ⟨N, fun j hj => ?_⟩
      have h1 := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)] at h1
      simpa [zseq, Complex.dist_eq, sub_zero, norm_inv, norm_pow, Complex.norm_ofNat, one_div,
        inv_pow] using h1
    have hTf_tend : Tendsto (fun k : ℕ => T (f (zseq k))) atTop (nhds (T (f 0))) :=
      hcont0.tendsto.comp hz_tend
    obtain ⟨K, hK⟩ := (hTf_tend.eventually (Metric.ball_mem_nhds (T (f 0)) zero_lt_one)).exists_forall_of_atTop
    let k : ℕ := max K (Nat.ceil (‖T (f 0)‖ + 1))
    have hkK : K ≤ k := le_max_left _ _
    have hk_dist : dist (T (f (zseq k))) (T (f 0)) < 1 := hK k hkK
    have hk_bound : ‖T (f (zseq k))‖ < ‖T (f 0)‖ + 1 := by
      have h1 : ‖T (f (zseq k)) - T (f 0)‖ < 1 := by simpa [Complex.dist_eq] using hk_dist
      have h2 : ‖T (f (zseq k))‖ - ‖T (f 0)‖ ≤ ‖T (f (zseq k)) - T (f 0)‖ :=
        norm_sub_norm_le _ _
      linarith
    have hf_eq : f (zseq k) = ∑ n ∈ Finset.range (k + 1), F n (zseq k) := by
      dsimp [f]
      refine tsum_eq_sum fun n hn => ?_
      have hkn : k < n := by
        rw [Finset.mem_range] at hn
        omega
      have hmem : k ∈ Finset.range n := Finset.mem_range.mpr hkn
      have hprod0 : ∏ j ∈ Finset.range n, (zseq k - zseq j) = 0 :=
        Finset.prod_eq_zero hmem (sub_self (zseq k))
      simp [F, hprod0]
    have hk_large : (k : ℝ) + 1 < ‖T (f (zseq k))‖ := by
      rw [hf_eq]
      exact seqA_large T hT k
    have hk_ge : ‖T (f 0)‖ + 1 ≤ (k : ℝ) := by
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right K (Nat.ceil (‖T (f 0)‖ + 1)))
    linarith
