import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1 of the fixed-cutoff sieve.

/-!
# Reciprocals of primes between K and its square

The Mertens first-theorem bound and the one-step partial summation estimate
below are reused from the merged Romanoff proof submitted by @senamakel
(PR 2471), via `proofs/BalancedPrimes.balanced_primes.R1.H2.lean`,
which credits @ivillar.
-/

namespace OMA.E396Marg

open scoped Classical
open Real Finset Filter

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

/-- Partial summation on an interval with two moving endpoints. -/
theorem mertensG_interval {K N : ℕ} (hK : 2 ≤ K) (hKN : K ≤ N) :
    mertensG N - mertensG K ≤
      (mertens1Const + 1) * (1 / Real.log K - 1 / Real.log N) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := (le_abs_self _).trans (mertensG_step n (hK.trans hn))
    linarith

/-- On the interval from K to K² the log-logarithmic main term is log 2,
and the endpoint and summation errors tend to zero. -/
theorem sum_inv_eventually : ∀ᶠ K : ℕ in atTop,
    (∑ p ∈ (Nat.primesLE (K^2)).filter (K < ·), (1 : ℝ) / p) ≤ 73/100 := by
  have hC : 0 ≤ mertens1Const := by
    unfold mertens1Const
    linarith [primePowerConst_nonneg, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have grow : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, grow.eventually_ge_atTop (100*(3*mertens1Const+1))]
    with K hK large
  have hKN : K ≤ K^2 := by nlinarith
  have ha : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hab : Real.log K ≤ Real.log ((K^2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hKN)
  have hb := lt_of_lt_of_le ha hab
  have direct : Real.log (Real.log ((K^2 : ℕ) : ℝ)) =
      Real.log 2 + Real.log (Real.log K) := by
    push_cast
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact Real.log_mul (by norm_num) ha.ne'
  have sub : Nat.primesLE K ⊆ Nat.primesLE (K^2) := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hKN, (Nat.mem_primesLE.mp hp).2⟩
  have region : (Nat.primesLE (K^2)).filter (K < ·) = Nat.primesLE (K^2) \ Nat.primesLE K := by
    ext p
    by_cases hprime : p.Prime <;> simp [Nat.mem_primesLE, hprime]
  rw [region, Finset.sum_sdiff_eq_sub sub]
  have g : mertensG (K^2) - mertensG K ≤ (mertens1Const+1)/Real.log K := calc
    _ ≤ _ := mertensG_interval hK hKN
    _ ≤ (mertens1Const+1)*(1/Real.log K) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_pos.mpr hb).le) (by linarith)
    _ = _ := by ring
  have hi := (abs_le.mp (abs_sum_log_div_sub_log_le_nat (K^2))).2
  have lo := (abs_le.mp (abs_sum_log_div_sub_log_le_nat K)).1
  have hi' := (div_le_div_of_nonneg_right hi hb.le).trans
    (div_le_div_of_nonneg_left hC ha hab)
  have lo' := div_le_div_of_nonneg_right lo ha.le
  have err : (3*mertens1Const+1)/Real.log K ≤ 1/100 := by
    rw [div_le_iff₀ ha]
    linarith
  unfold mertensG at g
  rw [direct] at g
  rw [neg_div] at lo'
  linarith only [g, hi', lo', err, Real.log_two_lt_d9,
    show (mertens1Const+1)/Real.log K + mertens1Const/Real.log K +
          mertens1Const/Real.log K = (3*mertens1Const+1)/Real.log K by ring]

end OMA.E396Marg



namespace OMA.E396Marg

open scoped Classical

private theorem residue_count (c p W : ℕ) (hc : 0 < c) (hp : 0 < p) :
    (((Finset.Ico W (2*W)).filter (fun u => p ∣ c*(u+1)-1)).card : ℝ)
      ≤ W * ((1 : ℝ) / p) + 1 := by
  classical
  let F := (Finset.Ico W (2*W)).filter (fun u => p ∣ c*(u+1)-1)
  have hcong (u : ℕ) (hu : u ∈ F) : c*(u+1) ≡ 1 [MOD p] := by
    have hpos : 0 < c*(u+1) := Nat.mul_pos hc (by omega)
    exact ((Nat.modEq_iff_dvd' hpos).2 (Finset.mem_filter.mp hu).2).symm
  have hcard : F.card ≤ (W-1)/p+1 := by
    rw [← Finset.card_range ((W-1)/p+1)]
    apply Finset.card_le_card_of_injOn (fun u => (u-W)/p)
    · intro u hu
      have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro u hu v hv heq
      have hU := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
      have hV := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
      have hUV : u+1 ≡ v+1 [MOD p] := by
        have h₁ := (hcong v hv).mul_left (u+1)
        have h₂ := (hcong u hu).mul_left (v+1)
        simp only [mul_one] at h₁ h₂
        convert h₁.symm.trans _ using 1
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h₂
      have hShift : (u-W) ≡ (v-W) [MOD p] := by
        apply Nat.ModEq.add_right_cancel' (W+1)
        simpa only [show u-W+(W+1) = u+1 by omega, show v-W+(W+1) = v+1 by omega]
      change (u-W) % p = (v-W) % p at hShift
      change (u-W)/p = (v-W)/p at heq
      have h₁ := Nat.mod_add_div (u-W) p
      have h₂ := Nat.mod_add_div (v-W) p
      rw [hShift, heq] at h₁
      omega
  have hmul : ((W-1)/p) * p ≤ W := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hmul' : (((W-1)/p : ℕ) : ℝ) * (p : ℝ) ≤ W := by exact_mod_cast hmul
  have hdiv := (le_div_iff₀ (show (0 : ℝ) < p by exact_mod_cast hp)).2 hmul'
  change (F.card : ℝ) ≤ _
  calc
    (F.card : ℝ) ≤ (((W-1)/p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ _ := by simpa [div_eq_mul_inv] using add_le_add_right hdiv 1

theorem bad_bound (c K W : ℕ) (hc : 0 < c) (hW : 0 < W) (hcap : 2*c*W ≤ K^2) :
    ((((Finset.Ico W (2*W)).filter
      (fun u => ∃ k ≤ K, ∃ p : ℕ, p.Prime ∧ K<p ∧ c*(u+1)-1 = p*k)).card : ℝ)
      ≤ W * (∑ p ∈ (Nat.primesLE (K^2)).filter (K < ·), (1:ℝ)/p)
        + ((Nat.primesLE (K^2)).filter (K < ·)).card) := by
  classical
  let S := (Nat.primesLE (K^2)).filter (K < ·)
  let F := fun p : ℕ => (Finset.Ico W (2*W)).filter (fun u => p ∣ c*(u+1)-1)
  let B := (Finset.Ico W (2*W)).filter
    (fun u => ∃ k ≤ K, ∃ p : ℕ, p.Prime ∧ K<p ∧ c*(u+1)-1 = p*k)
  have hsub : B ⊆ S.biUnion F := by
    intro u hu
    obtain ⟨hI, k, _, p, hp, hK, heq⟩ := Finset.mem_filter.mp hu
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
    have hdiv : p ∣ c*(u+1)-1 := ⟨k, heq⟩
    have hlo' := Nat.mul_le_mul_right (u+1) (show 1 ≤ c by omega)
    have hhi' := Nat.mul_le_mul_left c (show u+1 ≤ 2*W by omega)
    have hcap' : c*(2*W) ≤ K^2 := by simpa only [mul_assoc, mul_comm, mul_left_comm] using hcap
    have hpos : 0 < c*(u+1)-1 := by
      simp only [one_mul] at hlo'
      omega
    have hpbound := Nat.le_of_dvd hpos hdiv
    apply Finset.mem_biUnion.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hK⟩,
      Finset.mem_filter.mpr ⟨hI, hdiv⟩⟩
  have hnat : B.card ≤ ∑ p ∈ S, (F p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  change (B.card : ℝ) ≤ (W : ℝ) * (∑ p ∈ S, (1:ℝ)/p) + S.card
  calc
    (B.card : ℝ) ≤ ∑ p ∈ S, ((F p).card : ℝ) := by exact_mod_cast hnat
    _ ≤ ∑ p ∈ S, ((W : ℝ) * (1/p) + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      exact residue_count c p W hc (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp

end OMA.E396Marg


open Finset Filter Real
open scoped Classical

namespace OMA.E396Marg

private theorem prime_count_weighted (K : ℕ) (hK : 1 ≤ K) :
    (((Nat.primesLE (K^2)).filter (K < ·)).card : ℝ) * Real.log K ≤
      Real.log 4 * (K^2 : ℕ) := by
  let P := (Nat.primesLE (K^2)).filter (K < ·)
  calc
    (P.card : ℝ) * Real.log K = ∑ p ∈ P, Real.log K := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, Real.log p := by
      apply Finset.sum_le_sum
      intro p hp
      have hlt : K < p := (Finset.mem_filter.mp hp).2
      exact Real.log_le_log (by exact_mod_cast (show 0 < K by omega)) (by exact_mod_cast hlt.le)
    _ ≤ ∑ p ∈ Nat.primesLE (K^2), Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ = Chebyshev.theta (K^2 : ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)

theorem marginal_for_linear_forms
    (hinv : ∀ᶠ K : ℕ in atTop,
      (∑ p ∈ (Nat.primesLE (K^2)).filter (K < ·), (1:ℝ)/p) ≤ 74/100)
    (hcount : ∀ c K W : ℕ, 0 < c → 0 < W → 2*c*W ≤ K^2 →
      (((Finset.Ico W (2*W)).filter (fun u => ∃ k ≤ K, ∃ p : ℕ,
        p.Prime ∧ K<p ∧ c*(u+1)-1 = p*k)).card : ℝ) ≤
        W * (∑ p ∈ (Nat.primesLE (K^2)).filter (K < ·), (1:ℝ)/p) +
          ((Nat.primesLE (K^2)).filter (K < ·)).card)
    (A : ℕ) (hA : 0 < A) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ c : ℕ, 0 < c → c ≤ A →
      let K := 2 * A * s
      let W := K * s
      4 * (((Finset.Ico W (2*W)).filter (fun u => ∃ k ≤ K, ∃ p : ℕ,
        p.Prime ∧ K<p ∧ c*(u+1)-1 = p*k)).card) ≤ 3 * W := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (200 * (A : ℝ) * Real.log 4)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hinv.and hlog)
  refine ⟨max 2 N, ?_⟩
  intro s hs c hc hAc
  let K := 2 * A * s
  let W := K * s
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hscale : 1 ≤ 2 * A := by omega
  have hsK : s ≤ K := by simpa [K] using Nat.mul_le_mul_right s hscale
  have hK : 2 ≤ K := hs2.trans hsK
  have hW : 0 < W := Nat.mul_pos (by omega) (by omega)
  have hrel : K^2 = 2*A*W := by dsimp [W,K]; ring
  have hcap : 2*c*W ≤ K^2 := by rw [hrel]; gcongr
  obtain ⟨hr, hl⟩ := hN K ((le_max_right _ _).trans (hs.trans hsK))
  change 200 * (A : ℝ) * Real.log 4 ≤ Real.log K at hl
  have hpr := prime_count_weighted K (by omega)
  have hrelR : ((K^2 : ℕ) : ℝ) = 2 * (A : ℝ) * (W : ℝ) := by exact_mod_cast hrel
  rw [hrelR] at hpr
  let C : ℝ := ((Nat.primesLE (K^2)).filter (K < ·)).card
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change C * Real.log K ≤ _ at hpr
  have hprod := (mul_le_mul_of_nonneg_left hl hC).trans hpr
  have hpos : 0 < (A : ℝ) * Real.log 4 := mul_pos (by exact_mod_cast hA) (Real.log_pos (by norm_num))
  have hcprime : 100 * C ≤ (W : ℝ) := by
    apply le_of_mul_le_mul_right (a := (A : ℝ) * Real.log 4) _ hpos
    linarith only [hprod]
  have hb := hcount c K W hc hW hcap
  let bad := (Finset.Ico W (2*W)).filter (fun u => ∃ k ≤ K, ∃ p : ℕ,
    p.Prime ∧ K<p ∧ c*(u+1)-1 = p*k)
  change (bad.card : ℝ) ≤ _ + C at hb
  change 4 * bad.card ≤ 3 * W
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ (W : ℝ) by positivity)
  exact_mod_cast (show (4 : ℝ) * bad.card ≤ 3 * (W : ℝ) by linarith only [hb, hm, hcprime])

end OMA.E396Marg

open Finset Filter Real
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro B _
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos 18)) (Nat.factorial_pos B)
  have hsums : ∀ᶠ K : ℕ in atTop,
      (∑ p ∈ (Nat.primesLE (K^2)).filter (K < ·), (1:ℝ)/p) ≤ 74/100 :=
    OMA.E396Marg.sum_inv_eventually.mono (fun _ h => h.trans (by norm_num))
  obtain ⟨s₀, hs₀⟩ := OMA.E396Marg.marginal_for_linear_forms hsums
    OMA.E396Marg.bad_bound A hA
  refine ⟨s₀, ?_⟩
  intro s hs
  dsimp only
  intro i hi
  let c := (M / (i+1)) * B.factorial
  have hiM : i + 1 ≤ M := by
    have hf := Nat.factorial_pos 18
    change i + 1 ≤ 2431 * Nat.factorial 18
    omega
  have hc : 0 < c := Nat.mul_pos (Nat.div_pos hiM (by omega)) (Nat.factorial_pos _)
  have hcA : c ≤ A := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  simpa only [c, A, M, Nat.mul_assoc] using hs₀ s hs c hc hcA
