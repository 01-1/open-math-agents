import OMAStatements.S_mo_506593

open Finset

namespace OMA.P_mo_506593

private noncomputable def grayW (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | d + 1, i => if i < 2 ^ d then grayW t d i else t * grayW t d (2 ^ (d + 1) - 1 - i)

private lemma grayW_pos {t : ℝ} (ht : 0 < t) : ∀ d i, 0 < grayW t d i
  | 0, _ => by simp [grayW]
  | d + 1, i => by
    simp only [grayW]
    split_ifs
    · exact grayW_pos ht d i
    · exact mul_pos ht (grayW_pos ht d _)

private lemma grayW_sq (q : ℝ) : ∀ d i, grayW (q ^ 2) d i = (grayW q d i) ^ 2
  | 0, _ => by simp [grayW]
  | d + 1, i => by
    simp only [grayW]
    split_ifs
    · exact grayW_sq q d i
    · rw [grayW_sq q d _, mul_pow]

private lemma grayW_sum (t : ℝ) :
    ∀ d, ∑ i ∈ range (2 ^ d), grayW t d i = (1 + t) ^ d
  | 0 => by simp [grayW]
  | d + 1 => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow, sum_range_add]
    have h1 : ∑ i ∈ range (2 ^ d), grayW t (d + 1) i = (1 + t) ^ d := by
      calc ∑ i ∈ range (2 ^ d), grayW t (d + 1) i
          = ∑ i ∈ range (2 ^ d), grayW t d i := by
            refine sum_congr rfl fun i hi => ?_
            rw [mem_range] at hi
            simp [grayW, hi]
        _ = (1 + t) ^ d := grayW_sum t d
    have h2 : ∑ i ∈ range (2 ^ d), grayW t (d + 1) (2 ^ d + i) = t * (1 + t) ^ d := by
      calc ∑ i ∈ range (2 ^ d), grayW t (d + 1) (2 ^ d + i)
          = ∑ i ∈ range (2 ^ d), t * grayW t d (2 ^ d - 1 - i) := by
            refine sum_congr rfl fun i hi => ?_
            rw [mem_range] at hi
            have hnot : ¬ (2 ^ d + i < 2 ^ d) := by omega
            have hsub : 2 ^ (d + 1) - 1 - (2 ^ d + i) = 2 ^ d - 1 - i := by omega
            simp [grayW, hnot, hsub]
        _ = t * ∑ i ∈ range (2 ^ d), grayW t d (2 ^ d - 1 - i) := by rw [← mul_sum]
        _ = t * ∑ i ∈ range (2 ^ d), grayW t d i := by
            congr 1
            rw [sum_range_reflect]
        _ = t * (1 + t) ^ d := by rw [grayW_sum t d]
    rw [h1, h2]
    ring

private lemma grayW_block_sum (t : ℝ) :
    ∀ d s q, s ≤ d → q < 2 ^ (d - s) →
      ∑ j ∈ range (2 ^ s), grayW t d (q * 2 ^ s + j) = (1 + t) ^ s * grayW t (d - s) q
  | 0, s, q, hs, hq => by
    have hs0 : s = 0 := by omega
    subst hs0
    simp [grayW]
  | d + 1, s, q, hs, hq => by
    by_cases hsd : s = d + 1
    · subst hsd
      have hq0 : q = 0 := by
        simp only [Nat.sub_self, pow_zero] at hq
        omega
      subst hq0
      simp only [zero_mul, zero_add, Nat.sub_self, grayW, mul_one]
      exact grayW_sum t (d + 1)
    · have hle : s ≤ d := by omega
      have hsub : d + 1 - s = (d - s) + 1 := by omega
      rw [hsub] at hq ⊢
      by_cases hql : q < 2 ^ (d - s)
      · have hcongr : ∑ j ∈ range (2 ^ s), grayW t (d + 1) (q * 2 ^ s + j) =
            ∑ j ∈ range (2 ^ s), grayW t d (q * 2 ^ s + j) := by
          refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          have hlt : q * 2 ^ s + j < 2 ^ d := by
            have hmul : (q + 1) * 2 ^ s ≤ 2 ^ (d - s) * 2 ^ s :=
              Nat.mul_le_mul_right _ (by omega)
            have hmul' : (q + 1) * 2 ^ s = q * 2 ^ s + 2 ^ s := by ring
            have hpow : 2 ^ (d - s) * 2 ^ s = 2 ^ d := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            omega
          simp [grayW, hlt]
        rw [hcongr, grayW_block_sum t d s q hle hql]
        simp [grayW, hql]
      · have hq' : 2 ^ (d - s + 1) - 1 - q < 2 ^ (d - s) := by
          have : 2 ^ (d - s + 1) = 2 ^ (d - s) + 2 ^ (d - s) := by ring
          omega
        have hcongr : ∑ j ∈ range (2 ^ s), grayW t (d + 1) (q * 2 ^ s + j) =
            ∑ j ∈ range (2 ^ s),
              t * grayW t d ((2 ^ (d - s + 1) - 1 - q) * 2 ^ s + (2 ^ s - 1 - j)) := by
          refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          have hpow : 2 ^ (d - s) * 2 ^ s = 2 ^ d := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          have hpow1 : 2 ^ (d - s + 1) * 2 ^ s = 2 ^ (d + 1) := by
            rw [← pow_add, show d - s + 1 + s = d + 1 by omega]
          have hge : ¬ (q * 2 ^ s + j < 2 ^ d) := by
            have : 2 ^ (d - s) * 2 ^ s ≤ q * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
            omega
          have hidx : 2 ^ (d + 1) - 1 - (q * 2 ^ s + j) =
              (2 ^ (d - s + 1) - 1 - q) * 2 ^ s + (2 ^ s - 1 - j) := by
            have h1 : (q + 1) * 2 ^ s ≤ 2 ^ (d - s + 1) * 2 ^ s :=
              Nat.mul_le_mul_right _ (by omega)
            have hmul' : (q + 1) * 2 ^ s = q * 2 ^ s + 2 ^ s := by ring
            have h2 : (2 ^ (d - s + 1) - 1 - q) * 2 ^ s + (q + 1) * 2 ^ s =
                2 ^ (d - s + 1) * 2 ^ s := by
              rw [← Nat.add_mul, show 2 ^ (d - s + 1) - 1 - q + (q + 1) = 2 ^ (d - s + 1) by omega]
            have h3 : 2 ^ s ≥ 1 := Nat.one_le_two_pow
            omega
          simp [grayW, hge, hidx]
        rw [hcongr, ← mul_sum]
        have hrefl : ∑ j ∈ range (2 ^ s),
              grayW t d ((2 ^ (d - s + 1) - 1 - q) * 2 ^ s + (2 ^ s - 1 - j)) =
            ∑ j ∈ range (2 ^ s),
              grayW t d ((2 ^ (d - s + 1) - 1 - q) * 2 ^ s + j) := by
          exact sum_range_reflect (fun j => grayW t d ((2 ^ (d - s + 1) - 1 - q) * 2 ^ s + j)) (2 ^ s)
        rw [hrefl, grayW_block_sum t d s (2 ^ (d - s + 1) - 1 - q) hle hq']
        simp only [grayW, hql, ↓reduceIte]
        ring

private lemma grayW_adj {t : ℝ} (ht : 1 ≤ t) :
    ∀ d i, i + 1 < 2 ^ d →
      grayW t d (i + 1) ≤ t * grayW t d i ∧ grayW t d i ≤ t * grayW t d (i + 1)
  | 0, i, hi => by simp at hi
  | d + 1, i, hi => by
    have ht0 : 0 < t := by linarith
    by_cases h1 : i + 1 < 2 ^ d
    · have hi0 : i < 2 ^ d := by omega
      simp only [grayW, h1, hi0, ↓reduceIte]
      exact grayW_adj ht d i h1
    · by_cases h2 : i < 2 ^ d
      · have heq : i = 2 ^ d - 1 := by omega
        have hsub : 2 ^ (d + 1) - 1 - (i + 1) = i := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        simp only [grayW, h1, h2, hsub, ↓reduceIte]
        have hpos : 0 < grayW t d i := grayW_pos ht0 d i
        have htt : 1 ≤ t * t := by nlinarith
        constructor
        · exact le_rfl
        · nlinarith
      · set j := 2 ^ (d + 1) - 1 - (i + 1) with hj_def
        have hj1 : j + 1 = 2 ^ (d + 1) - 1 - i := by omega
        have hjlt : j + 1 < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        simp only [grayW, h1, h2, ↓reduceIte]
        rw [← hj_def, ← hj1]
        have ⟨ha, hb⟩ := grayW_adj ht d j hjlt
        constructor
        · have := mul_le_mul_of_nonneg_left hb ht0.le
          linarith
        · have := mul_le_mul_of_nonneg_left ha ht0.le
          linarith

private lemma grayW_le_pow_dist {t : ℝ} (ht : 1 ≤ t) (d : ℕ) :
    ∀ x y, x < 2 ^ d → y < 2 ^ d → grayW t d x ≤ t ^ Nat.dist x y * grayW t d y := by
  have hstep : ∀ k x y, x < 2 ^ d → y < 2 ^ d → Nat.dist x y = k →
      grayW t d x ≤ t ^ k * grayW t d y := by
    intro k
    induction k with
    | zero =>
      intro x y _ _ hdist
      have hxy : x = y := Nat.eq_of_dist_eq_zero hdist
      subst hxy
      simp
    | succ k ih =>
      intro x y hx hy hdist
      by_cases hxy : x ≤ y
      · have hlt : x < y := by
          rw [Nat.dist_eq_sub_of_le hxy] at hdist
          omega
        have hdist' : Nat.dist (x + 1) y = k := by
          rw [Nat.dist_eq_sub_of_le hxy] at hdist
          rw [Nat.dist_eq_sub_of_le (by omega)]
          omega
        have h1 : grayW t d x ≤ t * grayW t d (x + 1) :=
          (grayW_adj ht d x (by omega)).2
        have h2 : grayW t d (x + 1) ≤ t ^ k * grayW t d y :=
          ih (x + 1) y (by omega) hy hdist'
        calc grayW t d x ≤ t * grayW t d (x + 1) := h1
          _ ≤ t * (t ^ k * grayW t d y) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = t ^ (k + 1) * grayW t d y := by rw [pow_succ']; ring
      · have hgt : y < x := by omega
        have hdist' : Nat.dist (x - 1) y = k := by
          rw [Nat.dist_eq_sub_of_le_right (by omega)] at hdist
          rw [Nat.dist_eq_sub_of_le_right (by omega)]
          omega
        have h1 : grayW t d x ≤ t * grayW t d (x - 1) := by
          have := (grayW_adj ht d (x - 1) (by omega)).1
          rwa [Nat.sub_add_cancel (by omega)] at this
        have h2 : grayW t d (x - 1) ≤ t ^ k * grayW t d y :=
          ih (x - 1) y (by omega) hy hdist'
        calc grayW t d x ≤ t * grayW t d (x - 1) := h1
          _ ≤ t * (t ^ k * grayW t d y) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = t ^ (k + 1) * grayW t d y := by rw [pow_succ']; ring
  intro x y hx hy
  exact hstep (Nat.dist x y) x y hx hy rfl

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := (Real.exp_pos _).le
  nlinarith

private lemma grayW_sparse_large_d {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (m : ℕ) :
    ∃ d : ℕ, m ≤ 2 ^ d ∧ OMA.S_mo_506593.SparseAt δ (2 ^ d) (grayW (q ^ 2) d) := by
  set ρ : ℝ := (1 + q) ^ 2 / (2 * (1 + q ^ 2)) with hρ_def
  have hden_pos : 0 < 2 * (1 + q ^ 2) := by positivity
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_lt_one : ρ < 1 := by
    rw [hρ_def, div_lt_one hden_pos]
    nlinarith
  obtain ⟨d₁, hd₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ ^ 3 by positivity) hρ_lt_one
  refine ⟨max m d₁, ?_, ?_⟩
  · calc m ≤ max m d₁ := le_max_left m d₁
      _ ≤ 2 ^ max m d₁ := Nat.le_of_lt Nat.lt_two_pow_self
  · set d := max m d₁
    have hρd : ρ ^ d ≤ δ ^ 3 :=
      (pow_le_pow_of_le_one hρ_nonneg hρ_lt_one.le (le_max_right m d₁)).trans hd₁.le
    classical
    unfold OMA.S_mo_506593.SparseAt
    set S := (range (2 ^ d)).filter
      (fun i => δ * ((∑ j ∈ range (2 ^ d), grayW (q ^ 2) d j) / (2 ^ d : ℕ)) ≤ grayW (q ^ 2) d i)
    have hsum_a : ∑ j ∈ range (2 ^ d), grayW (q ^ 2) d j = (1 + q ^ 2) ^ d :=
      grayW_sum (q ^ 2) d
    have hsum_g : ∑ j ∈ range (2 ^ d), grayW q d j = (1 + q) ^ d :=
      grayW_sum q d
    have hc_pos : 0 < δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ)) := by positivity
    have hmem : ∀ i ∈ S, Real.sqrt (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ))) ≤ grayW q d i := by
      intro i hi
      simp only [S, mem_filter] at hi
      have h1 : δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ)) ≤ (grayW q d i) ^ 2 := by
        have := hi.2
        rw [hsum_a, grayW_sq] at this
        simpa [Nat.cast_pow] using this
      exact Real.sqrt_le_iff.mpr ⟨(grayW_pos (by linarith) d i).le, h1⟩
    have hmarkov : (S.card : ℝ) * Real.sqrt (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ))) ≤ (1 + q) ^ d := by
      calc (S.card : ℝ) * Real.sqrt (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ)))
          = ∑ _i ∈ S, Real.sqrt (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, grayW q d i := sum_le_sum hmem
        _ ≤ ∑ i ∈ range (2 ^ d), grayW q d i :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (grayW_pos (by linarith) d i).le)
        _ = (1 + q) ^ d := hsum_g
    have hsq : ((S.card : ℝ) * Real.sqrt (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ)))) ^ 2 ≤
        ((1 + q) ^ d) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmarkov 2
    rw [mul_pow, Real.sq_sqrt hc_pos.le] at hsq
    have hpow2_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    have hpow1q_pos : (0 : ℝ) < (1 + q ^ 2) ^ d := by positivity
    have hcard_sq : (S.card : ℝ) ^ 2 ≤ (δ * (2 ^ d : ℝ)) ^ 2 := by
      have hρ_eq : ρ ^ d = ((1 + q) ^ d) ^ 2 / ((2 ^ d : ℝ) * (1 + q ^ 2) ^ d) := by
        rw [hρ_def, div_pow, mul_pow, ← pow_mul, mul_comm 2 d, pow_mul]
      have hbound1 : ((1 + q) ^ d) ^ 2 ≤ δ ^ 3 * ((2 ^ d : ℝ) * (1 + q ^ 2) ^ d) := by
        have := (div_le_iff₀ (mul_pos hpow2_pos hpow1q_pos)).mp (hρ_eq ▸ hρd)
        linarith
      have hmul : (S.card : ℝ) ^ 2 * (δ * (1 + q ^ 2) ^ d) ≤
          (δ * (2 ^ d : ℝ)) ^ 2 * (δ * (1 + q ^ 2) ^ d) := by
        have hsq' : (S.card : ℝ) ^ 2 * (δ * (1 + q ^ 2) ^ d) ≤ ((1 + q) ^ d) ^ 2 * (2 ^ d : ℝ) := by
          have : (S.card : ℝ) ^ 2 * (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ))) * (2 ^ d : ℝ) ≤
              ((1 + q) ^ d) ^ 2 * (2 ^ d : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hpow2_pos.le
          have heq : (S.card : ℝ) ^ 2 * (δ * ((1 + q ^ 2) ^ d / (2 ^ d : ℝ))) * (2 ^ d : ℝ) =
              (S.card : ℝ) ^ 2 * (δ * (1 + q ^ 2) ^ d) := by
            field_simp
          linarith
        have hbound2 : ((1 + q) ^ d) ^ 2 * (2 ^ d : ℝ) ≤
            (δ * (2 ^ d : ℝ)) ^ 2 * (δ * (1 + q ^ 2) ^ d) := by
          have := mul_le_mul_of_nonneg_right hbound1 hpow2_pos.le
          linarith
        exact hsq'.trans hbound2
      exact le_of_mul_le_mul_right hmul (mul_pos hδ hpow1q_pos)
    have hcard_le : (S.card : ℝ) ≤ δ * (2 ^ d : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card, mul_pos hδ hpow2_pos]
    simpa [Nat.cast_pow] using hcard_le

private lemma grouped_ratio_le_ten {r : ℝ} (hr : 1 ≤ r) (m d h k : ℕ)
    (hm : 0 < m) (hk : 0 < k) (hhk : h + m * k ≤ 2 ^ d)
    (hrm : r ^ (4 * m + 2) ≤ 2) :
    ∀ i₁ < m, ∀ i₂ < m,
      OMA.S_mo_506593.grouped (grayW r d) h k i₁ ≤
        10 * OMA.S_mo_506593.grouped (grayW r d) h k i₂ := by
  have hr0 : 0 < r := by linarith
  intro i₁ hi₁ i₂ hi₂
  unfold OMA.S_mo_506593.grouped
  by_cases hk1 : k = 1
  · subst hk1
    simp only [range_one, sum_singleton, mul_one, add_zero]
    have hlt1 : h + i₁ < 2 ^ d := by omega
    have hlt2 : h + i₂ < 2 ^ d := by omega
    have hdist : Nat.dist (h + i₁) (h + i₂) ≤ 4 * m + 2 := by
      have : Nat.dist (h + i₁) (h + i₂) = Nat.dist i₁ i₂ := by
        simp [Nat.dist, Nat.add_sub_add_left]
      rw [this]
      by_cases hle : i₁ ≤ i₂
      · rw [Nat.dist_eq_sub_of_le hle]; omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
    have hle := grayW_le_pow_dist hr d (h + i₁) (h + i₂) hlt1 hlt2
    have hpow : r ^ Nat.dist (h + i₁) (h + i₂) ≤ 2 :=
      (pow_le_pow_right₀ hr hdist).trans hrm
    have hpos : 0 < grayW r d (h + i₂) := grayW_pos hr0 d (h + i₂)
    nlinarith
  · have hk2 : 2 ≤ k := by omega
    set s := Nat.log 2 k - 1 with hs_def
    have hlog_ge : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2)
    have hs1 : s + 1 = Nat.log 2 k := Nat.sub_add_cancel hlog_ge
    set L := 2 ^ s with hL_def
    have hL_pos : 0 < L := Nat.two_pow_pos s
    have h2L_le : 2 * L ≤ k := by
      have := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
      rw [← hs1, pow_succ'] at this
      exact this
    have hk_lt_4L : k < 4 * L := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
      rw [← hs1, pow_succ', pow_succ'] at this
      omega
    have hs_le_d : s ≤ d := by
      have h1 : 2 ^ s ≤ 2 ^ d := by
        have : 1 * k ≤ m * k := Nat.mul_le_mul_right k hm
        omega
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
    have hpow_split : 2 ^ (d - s) * L = 2 ^ d := by
      rw [hL_def, ← pow_add, Nat.sub_add_cancel hs_le_d]
    -- Lower bound for i₂ using one contained aligned block q_lo
    set u₂ := h + i₂ * k
    set q_lo := u₂ / L + 1
    have hq_lo_lt : q_lo < 2 ^ (d - s) := by
      have hu₂_end : u₂ + k ≤ 2 ^ d := by
        have : (i₂ + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
        have : u₂ + k = h + (i₂ + 1) * k := by ring
        omega
      have hmod : u₂ / L * L ≤ u₂ := Nat.div_mul_le_self u₂ L
      have hq_end : (q_lo + 1) * L ≤ 2 ^ d := by
        have : (q_lo + 1) * L = u₂ / L * L + 2 * L := by
          simp only [q_lo]; ring
        omega
      have : (q_lo + 1) * L ≤ 2 ^ (d - s) * L := by rwa [hpow_split]
      have := Nat.le_of_mul_le_mul_right this hL_pos
      omega
    have hlower : (1 + r) ^ s * grayW r (d - s) q_lo ≤
        ∑ j ∈ range k, grayW r d (u₂ + j) := by
      rw [← grayW_block_sum r d s q_lo hs_le_d hq_lo_lt]
      have hmod : u₂ / L * L ≤ u₂ := Nat.div_mul_le_self u₂ L
      have hlt_u₂ : u₂ < q_lo * L := by
        have : u₂ % L < L := Nat.mod_lt u₂ hL_pos
        have : u₂ / L * L + u₂ % L = u₂ := Nat.div_add_mod' u₂ L
        have : q_lo * L = u₂ / L * L + L := by simp only [q_lo]; ring
        omega
      have hsub_le : (q_lo + 1) * L ≤ u₂ + k := by
        have : (q_lo + 1) * L = u₂ / L * L + 2 * L := by simp only [q_lo]; ring
        omega
      let off := q_lo * L - u₂
      have hoff : u₂ + off = q_lo * L := Nat.add_sub_of_le (by omega)
      have hmap : ∀ j ∈ range L, off + j ∈ range k := by
        intro j hj
        rw [mem_range] at hj ⊢
        have : (q_lo + 1) * L = q_lo * L + L := by ring
        omega
      calc ∑ j ∈ range L, grayW r d (q_lo * L + j)
          = ∑ j ∈ range L, grayW r d (u₂ + (off + j)) := by
            refine sum_congr rfl fun j _ => ?_
            rw [← add_assoc, hoff]
        _ = ∑ t ∈ (range L).image (fun j => off + j), grayW r d (u₂ + t) := by
            rw [sum_image]
            intro a _ b _ hab
            dsimp only at hab
            omega
        _ ≤ ∑ t ∈ range k, grayW r d (u₂ + t) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => (grayW_pos hr0 d _).le)
            intro t ht
            rcases mem_image.mp ht with ⟨j, hj, rfl⟩
            exact hmap j hj
    -- Upper bound for i₁ using at most 5 covering aligned blocks
    set u₁ := h + i₁ * k
    set Q := (range k).image (fun j => (u₁ + j) / L)
    have hQ_sub : Q ⊆ Ico (u₁ / L) (u₁ / L + 5) := by
      intro q hq
      rcases mem_image.mp hq with ⟨j, hj, rfl⟩
      rw [mem_range] at hj
      rw [mem_Ico]
      constructor
      · exact Nat.div_le_div_right (by omega)
      · have h1 : u₁ < (u₁ / L + 1) * L := by
          have : u₁ % L < L := Nat.mod_lt u₁ hL_pos
          have : u₁ / L * L + u₁ % L = u₁ := Nat.div_add_mod' u₁ L
          have : (u₁ / L + 1) * L = u₁ / L * L + L := by ring
          omega
        have h2 : u₁ + j < (u₁ / L + 5) * L := by
          have : (u₁ / L + 5) * L = (u₁ / L + 1) * L + 4 * L := by ring
          omega
        exact (Nat.div_lt_iff_lt_mul hL_pos).mpr h2
    have hQ_card : Q.card ≤ 5 := by
      calc Q.card ≤ (Ico (u₁ / L) (u₁ / L + 5)).card := card_le_card hQ_sub
        _ = 5 := by simp
    have hQ_bound : ∀ q ∈ Q, q < 2 ^ (d - s) ∧ h / L ≤ q ∧ q ≤ h / L + 4 * m := by
      intro q hq
      rcases mem_image.mp hq with ⟨j, hj, rfl⟩
      rw [mem_range] at hj
      have ht_lt : u₁ + j < h + m * k := by
        have : (i₁ + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
        have : u₁ + k = h + (i₁ + 1) * k := by ring
        omega
      refine ⟨?_, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hL_pos).mpr (by rw [hpow_split]; omega)
      · exact Nat.div_le_div_right (by omega)
      · have h1 : h < (h / L + 1) * L := by
          have : h % L < L := Nat.mod_lt h hL_pos
          have : h / L * L + h % L = h := Nat.div_add_mod' h L
          have : (h / L + 1) * L = h / L * L + L := by ring
          omega
        have hmk : m * k ≤ m * (4 * L) := Nat.mul_le_mul_left m (by omega)
        have h2 : u₁ + j < (h / L + 4 * m + 1) * L := by
          have : (h / L + 4 * m + 1) * L = (h / L + 1) * L + m * (4 * L) := by ring
          omega
        have := (Nat.div_lt_iff_lt_mul hL_pos).mpr h2
        omega
    have hq_lo_range : h / L ≤ q_lo ∧ q_lo ≤ h / L + 4 * m := by
      constructor
      · have : h / L ≤ u₂ / L := Nat.div_le_div_right (by omega)
        omega
      · have hu₂_end : u₂ + k ≤ h + m * k := by
          have : (i₂ + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
          have : u₂ + k = h + (i₂ + 1) * k := by ring
          omega
        have hmod : u₂ / L * L ≤ u₂ := Nat.div_mul_le_self u₂ L
        have hqL : q_lo * L < h + m * k := by
          have : (q_lo + 1) * L = u₂ / L * L + 2 * L := by simp only [q_lo]; ring
          have : (q_lo + 1) * L = q_lo * L + L := by ring
          omega
        have h1 : h < (h / L + 1) * L := by
          have : h % L < L := Nat.mod_lt h hL_pos
          have : h / L * L + h % L = h := Nat.div_add_mod' h L
          have : (h / L + 1) * L = h / L * L + L := by ring
          omega
        have hmk : m * k ≤ m * (4 * L) := Nat.mul_le_mul_left m (by omega)
        have h2 : q_lo * L < (h / L + 4 * m + 1) * L := by
          have : (h / L + 4 * m + 1) * L = (h / L + 1) * L + m * (4 * L) := by ring
          omega
        have := (Nat.mul_lt_mul_right hL_pos).mp h2
        omega
    have hupper : ∑ j ∈ range k, grayW r d (u₁ + j) ≤
        ∑ q ∈ Q, ((1 + r) ^ s * grayW r (d - s) q) := by
      have hpart : ∑ j ∈ range k, grayW r d (u₁ + j) =
          ∑ q ∈ Q, ∑ j ∈ (range k).filter (fun j => (u₁ + j) / L = q), grayW r d (u₁ + j) := by
        symm
        exact sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem _ hj) _
      rw [hpart]
      refine sum_le_sum fun q hq => ?_
      have hq_lt : q < 2 ^ (d - s) := (hQ_bound q hq).1
      rw [← grayW_block_sum r d s q hs_le_d hq_lt]
      set F := (range k).filter (fun j => (u₁ + j) / L = q)
      calc ∑ j ∈ F, grayW r d (u₁ + j)
          = ∑ j ∈ F, grayW r d (q * L + (u₁ + j) % L) := by
            refine sum_congr rfl fun j hj => ?_
            have hdiv : (u₁ + j) / L = q := (mem_filter.mp hj).2
            rw [← hdiv, Nat.div_add_mod']
        _ = ∑ t ∈ F.image (fun j => (u₁ + j) % L), grayW r d (q * L + t) := by
            rw [sum_image]
            intro a ha b hb hab
            have ha_div : (u₁ + a) / L = q := (mem_filter.mp ha).2
            have hb_div : (u₁ + b) / L = q := (mem_filter.mp hb).2
            have ha_eq : q * L + (u₁ + a) % L = u₁ + a := by rw [← ha_div, Nat.div_add_mod']
            have hb_eq : q * L + (u₁ + b) % L = u₁ + b := by rw [← hb_div, Nat.div_add_mod']
            dsimp only at hab
            omega
        _ ≤ ∑ t ∈ range L, grayW r d (q * L + t) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => (grayW_pos hr0 d _).le)
            intro t ht
            rcases mem_image.mp ht with ⟨j, _, rfl⟩
            exact mem_range.mpr (Nat.mod_lt _ hL_pos)
    have hterm : ∀ q ∈ Q,
        (1 + r) ^ s * grayW r (d - s) q ≤ 2 * ((1 + r) ^ s * grayW r (d - s) q_lo) := by
      intro q hq
      have ⟨hq_lt, hq_ge, hq_le⟩ := hQ_bound q hq
      have hdist : Nat.dist q q_lo ≤ 4 * m + 2 := by
        by_cases hle : q ≤ q_lo
        · rw [Nat.dist_eq_sub_of_le hle]; omega
        · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
      have h1 := grayW_le_pow_dist hr (d - s) q q_lo hq_lt hq_lo_lt
      have h2 : r ^ Nat.dist q q_lo ≤ 2 := (pow_le_pow_right₀ hr hdist).trans hrm
      have hpos : 0 < grayW r (d - s) q_lo := grayW_pos hr0 (d - s) q_lo
      have h3 : grayW r (d - s) q ≤ 2 * grayW r (d - s) q_lo := by nlinarith
      have h1r : 0 ≤ (1 + r) ^ s := by positivity
      nlinarith
    calc ∑ j ∈ range k, grayW r d (u₁ + j)
        ≤ ∑ q ∈ Q, ((1 + r) ^ s * grayW r (d - s) q) := hupper
      _ ≤ ∑ _q ∈ Q, (2 * ((1 + r) ^ s * grayW r (d - s) q_lo)) := sum_le_sum hterm
      _ = (Q.card : ℝ) * (2 * ((1 + r) ^ s * grayW r (d - s) q_lo)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (5 : ℝ) * (2 * ((1 + r) ^ s * grayW r (d - s) q_lo)) := by
          have hQ5 : (Q.card : ℝ) ≤ 5 := by exact_mod_cast hQ_card
          have hnn : 0 ≤ 2 * ((1 + r) ^ s * grayW r (d - s) q_lo) := by
            have := (grayW_pos hr0 (d - s) q_lo).le
            positivity
          exact mul_le_mul_of_nonneg_right hQ5 hnn
      _ = 10 * ((1 + r) ^ s * grayW r (d - s) q_lo) := by ring
      _ ≤ 10 * ∑ j ∈ range k, grayW r d (u₂ + j) := by linarith

end OMA.P_mo_506593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506593.main) := by
  intro hC
  obtain ⟨m, hm, δ, hδ, hmain⟩ := hC (1 / 10 : ℝ) (by norm_num)
  set N : ℕ := 4 * m + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set q : ℝ := 1 + 1 / (4 * (N : ℝ))
  have hq : 1 < q := by
    have : (0 : ℝ) < 1 / (4 * (N : ℝ)) := by positivity
    linarith
  have hq_pow : (q ^ 2) ^ N ≤ 2 := by
    have h1 : q ≤ Real.exp (1 / (4 * (N : ℝ))) := by
      have := Real.add_one_le_exp (1 / (4 * (N : ℝ)))
      linarith
    have h2 : (q ^ 2) ^ N = q ^ (2 * N) := by rw [← pow_mul]
    rw [h2]
    calc q ^ (2 * N) ≤ (Real.exp (1 / (4 * (N : ℝ)))) ^ (2 * N) :=
          pow_le_pow_left₀ (by linarith) h1 (2 * N)
      _ = Real.exp ((2 * N : ℕ) * (1 / (4 * (N : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 2 : ℝ) := by
          congr 1
          push_cast
          field_simp
          ring
      _ ≤ 2 := OMA.P_mo_506593.exp_half_le_two
  obtain ⟨d, hmd, hsparse⟩ := OMA.P_mo_506593.grayW_sparse_large_d hq hδ m
  have hpos : ∀ i < 2 ^ d, 0 < OMA.P_mo_506593.grayW (q ^ 2) d i :=
    fun i _ => OMA.P_mo_506593.grayW_pos (by positivity) d i
  obtain ⟨h, k, hk, hhk, hsp_grp⟩ := hmain (2 ^ d) (OMA.P_mo_506593.grayW (q ^ 2) d) hmd hpos hsparse
  have hratio := OMA.P_mo_506593.grouped_ratio_le_ten (by nlinarith : 1 ≤ q ^ 2) m d h k hm hk hhk hq_pow
  classical
  unfold OMA.S_mo_506593.SparseAt at hsp_grp
  set b := OMA.S_mo_506593.grouped (OMA.P_mo_506593.grayW (q ^ 2) d) h k
  have hall : (range m).filter (fun i => (1 / 10 : ℝ) * ((∑ j ∈ range m, b j) / (m : ℝ)) ≤ b i) = range m := by
    rw [Finset.filter_eq_self]
    intro i hi
    rw [mem_range] at hi
    have hsum : ∑ j ∈ range m, b j ≤ (m : ℝ) * (10 * b i) := by
      calc ∑ j ∈ range m, b j
          ≤ ∑ _j ∈ range m, (10 * b i) := sum_le_sum fun j hj => hratio j (mem_range.mp hj) i hi
        _ = (m : ℝ) * (10 * b i) := by rw [sum_const, card_range, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdiv : (∑ j ∈ range m, b j) / (m : ℝ) ≤ 10 * b i :=
      (div_le_iff₀ hm_pos).mpr (by linarith)
    linarith
  rw [hall, card_range] at hsp_grp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith
