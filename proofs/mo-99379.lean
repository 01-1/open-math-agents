import OMAStatements.S_mo_99379
import Mathlib

open OMA.S_mo_99379

private lemma pochhammer_succ (x : ℂ) (n : ℕ) :
    pochhammer x (n + 1) = pochhammer x n * (x + (n : ℂ)) := by
  simp [pochhammer, Finset.prod_range_succ]

private lemma pochhammer_one (n : ℕ) :
    pochhammer 1 n = (Nat.factorial n : ℂ) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [pochhammer_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma coeff_hypergeom2F1_one (w : ℂ) (n : ℕ) :
    PowerSeries.coeff n (hypergeom2F1 1 1 1 w) = w ^ n := by
  simp only [hypergeom2F1, hypergeomPFQ, PowerSeries.coeff_mk, Fin.prod_univ_two,
    Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, pochhammer_one]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma coeff_prod_two_one (n : ℕ) :
    PowerSeries.coeff n (hypergeom2F1 1 1 1 2 * hypergeom2F1 1 1 1 1) =
      (2 : ℂ) ^ (n + 1) - 1 := by
  rw [PowerSeries.coeff_mul]
  simp only [coeff_hypergeom2F1_one, one_pow, mul_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (2 : ℂ) ^ i)]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma pochhammer_ne_zero {x : ℂ} (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) (n : ℕ) :
    pochhammer x n ≠ 0 := by
  unfold pochhammer
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact hx k

private lemma hypergeomPFQ_coeff_recurrence {p q : ℕ} (A : Fin p → ℂ) (B : Fin q → ℂ) (mu : ℂ)
    (hB : ∀ j (n : ℕ), B j + (n : ℂ) ≠ 0) (n : ℕ) :
    PowerSeries.coeff (n + 1) (hypergeomPFQ A B mu) *
        (((n : ℂ) + 1) * ∏ j : Fin q, (B j + (n : ℂ))) =
      PowerSeries.coeff n (hypergeomPFQ A B mu) *
        (mu * ∏ i : Fin p, (A i + (n : ℂ))) := by
  simp only [hypergeomPFQ, PowerSeries.coeff_mk, pochhammer_succ, Finset.prod_mul_distrib,
    pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (∏ j : Fin q, pochhammer (B j) n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pochhammer_ne_zero (hB j) n
  have h2 : (∏ j : Fin q, (B j + (n : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hB j n
  have h3 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

private lemma poly_norm_lower_bound {R : Polynomial ℂ} (hR : R ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c ≤ ‖R.eval (n : ℂ)‖ := by
  set d := R.natDegree
  have hlead : 0 < ‖R.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR)
  by_cases hd : d = 0
  · refine ⟨‖R.leadingCoeff‖, hlead, 0, fun n _ => ?_⟩
    rw [Polynomial.eval_eq_sum_range, show R.natDegree = 0 from hd, Finset.sum_range_one]
    simp [Polynomial.leadingCoeff, show R.natDegree = 0 from hd]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    set L : ℝ := ∑ k ∈ Finset.range d, ‖R.coeff k‖
    obtain ⟨N, hN⟩ := exists_nat_gt ((L + 1) / ‖R.leadingCoeff‖)
    refine ⟨1, one_pos, max N 1, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
    have hnN : (L + 1) / ‖R.leadingCoeff‖ < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
    have hmul : L + 1 < ‖R.leadingCoeff‖ * (n : ℝ) := by
      rwa [div_lt_iff₀ hlead, mul_comm] at hnN
    have heval : R.eval (n : ℂ) =
        R.leadingCoeff * (n : ℂ) ^ d + ∑ k ∈ Finset.range d, R.coeff k * (n : ℂ) ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have htail : ‖∑ k ∈ Finset.range d, R.coeff k * (n : ℂ) ^ k‖ ≤ L * (n : ℝ) ^ (d - 1) := by
      calc ‖∑ k ∈ Finset.range d, R.coeff k * (n : ℂ) ^ k‖
          ≤ ∑ k ∈ Finset.range d, ‖R.coeff k * (n : ℂ) ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range d, ‖R.coeff k‖ * (n : ℝ) ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ∑ k ∈ Finset.range d, ‖R.coeff k‖ * (n : ℝ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hk') (norm_nonneg _)
        _ = L * (n : ℝ) ^ (d - 1) := by rw [← Finset.sum_mul]
    have htri : ‖R.leadingCoeff * (n : ℂ) ^ d‖ ≤
        ‖R.eval (n : ℂ)‖ + ‖∑ k ∈ Finset.range d, R.coeff k * (n : ℂ) ^ k‖ := by
      have := norm_sub_le (R.eval (n : ℂ)) (∑ k ∈ Finset.range d, R.coeff k * (n : ℂ) ^ k)
      have hsub : R.eval (n : ℂ) - ∑ k ∈ Finset.range d, R.coeff k * (n : ℂ) ^ k =
          R.leadingCoeff * (n : ℂ) ^ d := by
        rw [heval, add_sub_cancel_right]
      rwa [hsub] at this
    have hpow : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
    have hnd1 : (1 : ℝ) ≤ (n : ℝ) ^ (d - 1) := one_le_pow₀ hn1
    rw [norm_mul, norm_pow, Complex.norm_natCast, hpow] at htri
    nlinarith

private lemma poly_norm_upper_bound (S : Polynomial ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ‖S.eval (n : ℂ)‖ ≤
      (∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖) * (n : ℝ) ^ S.natDegree := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * (n : ℂ) ^ k‖
      ≤ ∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k * (n : ℂ) ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖ * (n : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ ∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖ * (n : ℝ) ^ S.natDegree := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ S.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hk') (norm_nonneg _)
    _ = (∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖) * (n : ℝ) ^ S.natDegree := by
        rw [← Finset.sum_mul]

theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  intro h
  have h1 : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) ≠ 0 := fun n => by
    rw [add_comm]
    exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨p, q, A, B, mu, hB, heq⟩ := h 1 1 1 1 1 1 2 1 h1 h1 (by norm_num) (by norm_num)
  let Q : Polynomial ℂ := (Polynomial.X + 1) * ∏ j : Fin q, (Polynomial.X + Polynomial.C (B j))
  let P : Polynomial ℂ := Polynomial.C mu * ∏ i : Fin p, (Polynomial.X + Polynomial.C (A i))
  let R : Polynomial ℂ := 2 * Q - P
  let S : Polynomial ℂ := Q - P
  have hrel : ∀ n : ℕ, (2 : ℂ) ^ (n + 1) * R.eval (n : ℂ) = S.eval (n : ℂ) := by
    intro n
    have hrec := hypergeomPFQ_coeff_recurrence A B mu hB n
    rw [← heq, coeff_prod_two_one, coeff_prod_two_one] at hrec
    have hQ : Q.eval (n : ℂ) = ((n : ℂ) + 1) * ∏ j : Fin q, (B j + (n : ℂ)) := by
      simp [Q, Polynomial.eval_prod, add_comm]
    have hP : P.eval (n : ℂ) = mu * ∏ i : Fin p, (A i + (n : ℂ)) := by
      simp [P, Polynomial.eval_prod, add_comm]
    have hR : R.eval (n : ℂ) = 2 * Q.eval (n : ℂ) - P.eval (n : ℂ) := by
      simp [R]
    have hS : S.eval (n : ℂ) = Q.eval (n : ℂ) - P.eval (n : ℂ) := by
      simp [S]
    rw [hR, hS]
    rw [← hQ, ← hP] at hrec
    have hpow : (2 : ℂ) ^ (n + 1 + 1) = 2 * (2 : ℂ) ^ (n + 1) := by ring
    rw [hpow] at hrec
    linear_combination hrec
  by_cases hR0 : R = 0
  · have hR_zero : R.eval 0 = 0 := by simp [hR0]
    have hS_zero : S.eval 0 = 0 := by
      have := hrel 0
      simpa [hR_zero] using this.symm
    have hQ_zero : Q.eval 0 = 0 := by
      have h1' : R.eval 0 = 2 * Q.eval 0 - P.eval 0 := by simp [R]
      have h2' : S.eval 0 = Q.eval 0 - P.eval 0 := by simp [S]
      linear_combination hR_zero - hS_zero - h1' + h2'
    have hQ_ne : Q.eval 0 ≠ 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, zero_add, one_mul, Polynomial.eval_prod, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro j _
      simpa using hB j 0
    exact hQ_ne hQ_zero
  · obtain ⟨c, hc, N, hN⟩ := poly_norm_lower_bound hR0
    set M : ℝ := ∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖
    set D : ℕ := S.natDegree
    have htend : Filter.Tendsto (fun n : ℕ => M * ((n : ℝ) ^ D / (2 : ℝ) ^ n))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)).const_mul M
    have hev : ∀ᶠ n : ℕ in Filter.atTop, M * ((n : ℝ) ^ D / (2 : ℝ) ^ n) < c :=
      htend.eventually (gt_mem_nhds hc)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N', hN'⟩ := hev
    set n := max (max N N') 1
    have hnN : N ≤ n := le_trans (le_max_left N N') (le_max_left _ 1)
    have hnN' : N' ≤ n := le_trans (le_max_right N N') (le_max_left _ 1)
    have hn1 : 1 ≤ n := le_max_right _ 1
    have hlow : c ≤ ‖R.eval (n : ℂ)‖ := hN n hnN
    have hupp : ‖S.eval (n : ℂ)‖ ≤ M * (n : ℝ) ^ D := poly_norm_upper_bound S n hn1
    have hnorm : (2 : ℝ) ^ (n + 1) * ‖R.eval (n : ℂ)‖ = ‖S.eval (n : ℂ)‖ := by
      have := congrArg norm (hrel n)
      simpa [norm_mul, norm_pow] using this
    have hsmall : M * ((n : ℝ) ^ D / (2 : ℝ) ^ n) < c := hN' n hnN'
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsmall' : M * (n : ℝ) ^ D < c * (2 : ℝ) ^ n := by
      have := mul_lt_mul_of_pos_right hsmall h2pos
      have hne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2pos
      rwa [mul_assoc, div_mul_cancel₀ _ hne] at this
    have hpow2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      linarith
    nlinarith
