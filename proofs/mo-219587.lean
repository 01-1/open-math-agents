import OMAStatements.S_mo_219587

open OMA.S_mo_219587 Real Finset

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact h1
  have h3 : Real.exp (1 / 2) < 2 := by
    nlinarith [Real.exp_pos (1 / 2)]
  have h4 := Real.log_lt_log (Real.exp_pos (1 / 2)) h3
  rw [Real.log_exp] at h4
  exact h4.le

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_exp] at h2

private lemma log_le_quarter {u : ℝ} (hu : 16 ≤ u) : Real.log u ≤ u / 4 := by
  have hu0 : 0 < u := by linarith
  have h1 : u = (u / 16) * (2 : ℝ) ^ 4 := by ring
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 : Real.log (u / 16) ≤ u / 16 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 := log_two_le_one
  norm_num at *
  linarith

private lemma log_add_one_le_quarter {u : ℝ} (hu : 17 ≤ u) : Real.log (u + 1) ≤ u / 4 := by
  have h1 : u + 1 = ((u + 1) / 8) * (2 : ℝ) ^ 3 := by ring
  rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h2 : Real.log ((u + 1) / 8) ≤ (u + 1) / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 := log_two_le_one
  norm_num at *
  linarith

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have h1 : u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu.le).symm
  conv_lhs => rw [h1]
  rw [Real.log_pow]
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  norm_num
  linarith

private lemma add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ]
    omega

private lemma beta_le_card_divisors (n : ℕ) (α : ℝ) : beta n α ≤ (Nat.divisors n).card := by
  unfold beta
  set S : Set ℕ :=
    {k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (n : ℝ) - (n : ℝ) ^ (1 / α) ∧ k = sigmaA a n α}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]
    simp
  · refine csSup_le hS ?_
    rintro k ⟨a, -, -, rfl⟩
    exact Finset.card_filter_le _ _

private lemma card_divisors_le_rpow {N n : ℕ} (hn0 : 1 ≤ n) (hnN : n ≤ N)
    (hN32 : 32 ≤ N) (ht : 16 ≤ Real.log (Real.log (N : ℝ))) :
    ((Nat.divisors n).card : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / Real.log (Real.log (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL0_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set L0 : ℝ := Real.log (N : ℝ)
  set t : ℝ := Real.log L0
  have ht_pos : 0 < t := by linarith
  have hL0_ge : 17 ≤ L0 := by
    have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    rw [Real.exp_log hL0_pos] at h1
    linarith
  set M : ℝ := L0 / t ^ 2
  have hM_pos : 0 < M := by positivity
  have hlogM : t / 2 ≤ Real.log M := by
    have h1 : Real.log M = Real.log L0 - Real.log (t ^ 2) :=
      Real.log_div hL0_pos.ne' (by positivity)
    rw [h1, Real.log_pow]
    have h2 := log_le_quarter ht
    norm_num
    linarith
  have hn_ne : n ≠ 0 := by omega
  set S := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ M)
  set B := n.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ M))
  have hcard : ((Nat.divisors n).card : ℝ) =
      (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ)) *
      (∏ p ∈ B, ((n.factorization p + 1 : ℕ) : ℝ)) := by
    rw [Nat.card_divisors hn_ne, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p : ℕ => (p : ℝ) ≤ M)]
    push_cast
    rfl
  have hS_pos : 0 < ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun p _ => by positivity
  have hB_pos : 0 < ∏ p ∈ B, ((n.factorization p + 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun p _ => by positivity
  have hS_log : Real.log (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ)) ≤ 2 * L0 / t := by
    have hterm : ∀ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) ≤ L0 ^ 2 := by
      intro p hp
      have hpf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hpow_le : 2 ^ n.factorization p ≤ N := by
        calc 2 ^ n.factorization p ≤ p ^ n.factorization p :=
              Nat.pow_le_pow_left hp_prime.two_le _
          _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
          _ ≤ N := hnN
      have hpow_le_r : (2 : ℝ) ^ n.factorization p ≤ (N : ℝ) := by exact_mod_cast hpow_le
      have hlog_pow := Real.log_le_log (by positivity) hpow_le_r
      rw [Real.log_pow] at hlog_pow
      have hhalf := half_le_log_two
      have he : (n.factorization p : ℝ) ≤ 2 * L0 := by nlinarith
      push_cast
      nlinarith
    have hprod_le : ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) ≤ (L0 ^ 2) ^ S.card := by
      calc ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ ∏ _p ∈ S, (L0 ^ 2) := Finset.prod_le_prod (fun _ _ => by positivity) hterm
        _ = (L0 ^ 2) ^ S.card := by rw [Finset.prod_const]
    have hScard_le : (S.card : ℝ) ≤ M := by
      have hsub : S ⊆ Finset.Icc 1 ⌊M⌋₊ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hpM⟩
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, Nat.le_floor hpM⟩
      have hcard_nat : S.card ≤ ⌊M⌋₊ := by
        calc S.card ≤ (Finset.Icc 1 ⌊M⌋₊).card := Finset.card_le_card hsub
          _ = ⌊M⌋₊ := by simp
      exact (Nat.cast_le.mpr hcard_nat).trans (Nat.floor_le hM_pos.le)
    calc Real.log (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ Real.log ((L0 ^ 2) ^ S.card) := Real.log_le_log hS_pos hprod_le
      _ = (S.card : ℝ) * (2 * t) := by
          rw [Real.log_pow, Real.log_pow]
          dsimp only [t]
          norm_num
      _ ≤ M * (2 * t) := by gcongr
      _ = 2 * L0 / t := by
          dsimp only [M]
          field_simp
  have hB_log : Real.log (∏ p ∈ B, ((n.factorization p + 1 : ℕ) : ℝ)) ≤ 2 * L0 / t := by
    set E : ℕ := ∑ p ∈ B, n.factorization p
    have hprod_le : ∏ p ∈ B, ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by
      calc ∏ p ∈ B, ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ ∏ p ∈ B, (2 : ℝ) ^ n.factorization p := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
            exact_mod_cast add_one_le_two_pow (n.factorization p)
        _ = (2 : ℝ) ^ E := by rw [Finset.prod_pow_eq_pow_sum]
    have hME_le : M ^ E ≤ (N : ℝ) := by
      have h1 : M ^ E ≤ ∏ p ∈ B, (p : ℝ) ^ n.factorization p := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        have hpM : M < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
        exact pow_le_pow_left₀ hM_pos.le hpM.le _
      have h2 : ∏ p ∈ B, p ^ n.factorization p ≤ n := by
        have hsub : B ⊆ n.primeFactors := Finset.filter_subset _ _
        calc ∏ p ∈ B, p ^ n.factorization p
            ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
              Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
                Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
          _ = n := by
              conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn_ne]
              rw [Nat.prod_factorization_eq_prod_primeFactors]
      calc M ^ E ≤ ∏ p ∈ B, (p : ℝ) ^ n.factorization p := h1
        _ = ((∏ p ∈ B, p ^ n.factorization p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (n : ℝ) := by exact_mod_cast h2
        _ ≤ (N : ℝ) := by exact_mod_cast hnN
    have hE_le : (E : ℝ) ≤ 2 * L0 / t := by
      have h1 := Real.log_le_log (by positivity) hME_le
      rw [Real.log_pow] at h1
      have h2 : (E : ℝ) * (t / 2) ≤ L0 := calc
        (E : ℝ) * (t / 2) ≤ (E : ℝ) * Real.log M := by gcongr
        _ ≤ L0 := h1
      rw [le_div_iff₀ ht_pos]
      linarith
    calc Real.log (∏ p ∈ B, ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ Real.log ((2 : ℝ) ^ E) := Real.log_le_log hB_pos hprod_le
      _ = (E : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (2 * L0 / t) * 1 := by gcongr; exact log_two_le_one
      _ = 2 * L0 / t := by ring
  have hlog_card : Real.log ((Nat.divisors n).card : ℝ) ≤ (4 / t) * L0 := by
    rw [hcard, Real.log_mul hS_pos.ne' hB_pos.ne']
    have h4 : 2 * L0 / t + 2 * L0 / t = (4 / t) * L0 := by ring
    linarith
  have hcard_pos : (0 : ℝ) < ((Nat.divisors n).card : ℝ) := by
    have : 1 ∈ Nat.divisors n := Nat.one_mem_divisors.mpr hn_ne
    have : 0 < (Nat.divisors n).card := Finset.card_pos.mpr ⟨1, this⟩
    exact_mod_cast this
  rw [Real.rpow_def_of_pos hNpos]
  calc ((Nat.divisors n).card : ℝ)
      = Real.exp (Real.log ((Nat.divisors n).card : ℝ)) := (Real.exp_log hcard_pos).symm
    _ ≤ Real.exp ((4 / t) * L0) := Real.exp_le_exp.mpr hlog_card
    _ = Real.exp (L0 * (4 / t)) := by ring_nf

private lemma gamma_le_rpow {N : ℕ} (α : ℝ)
    (hN32 : 32 ≤ N) (ht : 16 ≤ Real.log (Real.log (N : ℝ))) :
    (gamma N α : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / Real.log (Real.log (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrhs_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / Real.log (Real.log (N : ℝ))) :=
    Real.rpow_nonneg hNpos.le _
  unfold gamma
  have hsup : ∀ n ∈ Finset.range N,
      (beta n α : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / Real.log (Real.log (N : ℝ))) := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_range.mp hn).le
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have hb0 : beta 0 α = 0 := by
        have h := beta_le_card_divisors 0 α
        simp at h
        exact h
      rw [hb0]
      simpa using hrhs_nonneg
    · exact (Nat.cast_le.mpr (beta_le_card_divisors n α)).trans
        (card_divisors_le_rpow hn0 hnN hN32 ht)
  rcases Finset.eq_empty_or_nonempty (Finset.range N) with hE | hNE
  · rw [hE, Finset.sup_empty]
    simpa using hrhs_nonneg
  · obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range N) hNE (fun n => beta n α)
    rw [hmax]
    exact hsup n hn

private lemma card_divisors_primorial (T : ℕ) :
    (Nat.divisors (primorial T)).card = 2 ^ Nat.primeCounting T := by
  rw [Nat.card_divisors (primorial_ne_zero T), primeFactors_primorial]
  have hprod : ∏ p ∈ Nat.primesLE T, ((primorial T).factorization p + 1) =
      ∏ _p ∈ Nat.primesLE T, 2 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hdvd : p ∣ primorial T := hp_prime.dvd_primorial_iff.mpr (Nat.le_of_mem_primesLE hp)
    rw [Nat.factorization_eq_one_of_squarefree (squarefree_primorial T) hp_prime hdvd]
  rw [hprod, Finset.prod_const, Nat.primesLE_card_eq_primeCounting]

private lemma lower_bound_at {α : ℝ} (hα : 2 ≤ α) {N : ℕ}
    (hN32 : 32 ≤ N)
    (ht : 16 ≤ Real.log (Real.log (N : ℝ)))
    (hlog1 : 72 * α ≤ Real.log (N : ℝ))
    (hlog2 : (128 * α) ^ 2 ≤ Real.log (N : ℝ)) :
    (N : ℝ) ^ ((1 / (128 * α)) / Real.log (Real.log (N : ℝ))) ≤ (gamma N α : ℝ) := by
  have hα_pos : 0 < α := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set L0 : ℝ := Real.log (N : ℝ)
  set t : ℝ := Real.log L0
  have hL0_pos : 0 < L0 := by linarith
  have ht_pos : 0 < t := by linarith
  have hlog4_ge : 1 ≤ Real.log 4 := by
    rw [log_four_eq]
    linarith [half_le_log_two]
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [log_four_eq]
    linarith [log_two_le_one]
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hlog_half : L0 / 2 ≤ Real.log ((N : ℝ) / 2) := by
    rw [Real.log_div hN_pos.ne' (by positivity)]
    have := log_two_le_one
    linarith
  set x : ℝ := Real.log ((N : ℝ) / 2) / (α * Real.log 4)
  have hx_ge_18 : 18 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ (by positivity)]
    have h1 : α * Real.log 4 ≤ 2 * α := by nlinarith
    nlinarith
  have hx_ge_ratio : L0 / (4 * α) ≤ x := by
    dsimp only [x]
    calc L0 / (4 * α) = (L0 / 2) / (2 * α) := by ring
      _ ≤ Real.log ((N : ℝ) / 2) / (α * Real.log 4) := by
          refine div_le_div₀ (by linarith) hlog_half (by positivity) (by nlinarith)
  set T : ℕ := ⌊x⌋₊
  have hT_ge_18 : 18 ≤ T := Nat.le_floor hx_ge_18
  have hT_le_x : (T : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hT_ge_half_x : x / 2 ≤ (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    linarith
  have hT_ge_ratio : L0 / (8 * α) ≤ (T : ℝ) := by
    calc L0 / (8 * α) = (L0 / (4 * α)) / 2 := by ring
      _ ≤ x / 2 := by linarith
      _ ≤ (T : ℝ) := hT_ge_half_x
  have hT_le_L0 : (T : ℝ) ≤ L0 := by
    have hlog_le : Real.log ((N : ℝ) / 2) ≤ L0 :=
      Real.log_le_log (by positivity) (by linarith)
    have hden : 1 ≤ α * Real.log 4 := by nlinarith
    calc (T : ℝ) ≤ x := hT_le_x
      _ ≤ Real.log ((N : ℝ) / 2) / 1 := by
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
      _ ≤ L0 := by simpa using hlog_le
  set P : ℕ := primorial T
  have hP_pos : 0 < P := primorial_pos T
  have hP_ge_2 : 2 ≤ P := by
    calc 2 = primorial 2 := primorial_two.symm
      _ ≤ primorial T := primorial_mono (by omega)
  have hP_rpow_le : (P : ℝ) ^ α ≤ (N : ℝ) / 2 := by
    have h1 : (P : ℝ) ≤ (4 : ℝ) ^ T := by exact_mod_cast primorial_le_four_pow T
    have h2 : (P : ℝ) ^ α ≤ ((4 : ℝ) ^ T) ^ α := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
    have h3 : ((4 : ℝ) ^ T) ^ α = Real.exp ((T : ℝ) * (α * Real.log 4)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring
    have h4 : (T : ℝ) * (α * Real.log 4) ≤ Real.log ((N : ℝ) / 2) := by
      exact (le_div_iff₀ (by positivity)).mp hT_le_x
    calc (P : ℝ) ^ α ≤ Real.exp ((T : ℝ) * (α * Real.log 4)) := h3 ▸ h2
      _ ≤ Real.exp (Real.log ((N : ℝ) / 2)) := Real.exp_le_exp.mpr h4
      _ = (N : ℝ) / 2 := Real.exp_log (by positivity)
  have hP_le_quarter : (P : ℝ) ≤ (N : ℝ) / 4 := by
    have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge_2
    have hsq : (P : ℝ) ^ (2 : ℝ) ≤ (P : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hα
    have h2P : 2 * (P : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    linarith
  set m : ℕ := (N - 1) / P
  set n : ℕ := P * m
  have hn_lt_N : n < N := by
    have h1 : P * m ≤ N - 1 := Nat.mul_div_le (N - 1) P
    omega
  have hn_ge_half : (N : ℝ) / 2 ≤ (n : ℝ) := by
    have h1 : N - 1 < P * (m + 1) := Nat.lt_mul_div_succ (N - 1) hP_pos
    have h2 : (N : ℝ) - 1 < (n : ℝ) + (P : ℝ) := by
      have h1r : ((N - 1 : ℕ) : ℝ) < ((P * (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_add] at h1r
      push_cast [n] at h1r ⊢
      linarith
    have hN_ge_32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN32
    linarith
  have hn_ne : n ≠ 0 := by
    have : (16 : ℝ) ≤ (n : ℝ) := by
      have hN_ge_32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN32
      linarith
    intro h0
    rw [h0] at this
    norm_num at this
  have hP_le_nrpow : (P : ℝ) ≤ (n : ℝ) ^ (1 / α) := by
    have h1 : (P : ℝ) ^ α ≤ (n : ℝ) := hP_rpow_le.trans hn_ge_half
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / α by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h2
    exact h2
  have ha_valid : (2 : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 / α) := by
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by
      have hN_ge_32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN32
      linarith
    have hr1 : (n : ℝ) ^ (1 / α) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      exact one_div_le_one_div_of_le (by positivity) hα
    have hr2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / 4 := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    linarith
  set k : ℕ := Nat.primeCounting T
  have hsub : (Nat.divisors P).erase 1 ⊆
      (Nat.divisors n).filter (fun d : ℕ => (2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 + (n : ℝ) ^ (1 / α)) := by
    intro d hd
    rw [Finset.mem_erase] at hd
    rcases hd with ⟨hd_ne1, hd_div⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hd_dvd_P : d ∣ P := Nat.dvd_of_mem_divisors hd_div
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_div
    have hd_ge2 : 2 ≤ d := by omega
    have hd_le_P : d ≤ P := Nat.divisor_le hd_div
    refine ⟨⟨dvd_mul_of_dvd_left hd_dvd_P m, hn_ne⟩, by exact_mod_cast hd_ge2, ?_⟩
    have hd_le_Pr : (d : ℝ) ≤ (P : ℝ) := by exact_mod_cast hd_le_P
    linarith
  have hsigma_ge : 2 ^ k - 1 ≤ sigmaA 2 n α := by
    have h1mem : 1 ∈ Nat.divisors P := Nat.one_mem_divisors.mpr (primorial_ne_zero T)
    have hcard_erase : ((Nat.divisors P).erase 1).card = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem h1mem, card_divisors_primorial]
    rw [← hcard_erase]
    exact Finset.card_le_card hsub
  have hbeta_ge : sigmaA 2 n α ≤ beta n α := by
    unfold beta
    refine le_csSup ?_ ⟨2, by norm_num, ha_valid, rfl⟩
    refine ⟨(Nat.divisors n).card, ?_⟩
    rintro _ ⟨a, -, -, rfl⟩
    exact Finset.card_filter_le _ _
  have hgamma_ge : 2 ^ k - 1 ≤ gamma N α := by
    calc 2 ^ k - 1 ≤ sigmaA 2 n α := hsigma_ge
      _ ≤ beta n α := hbeta_ge
      _ ≤ gamma N α := Finset.le_sup (f := fun j => beta j α) (Finset.mem_range.mpr hn_lt_N)
  have hk_ge_ratio : L0 / (32 * α * t) ≤ (k : ℝ) := by
    have hpi := Chebyshev.pi_ge T
    have hT_r : (18 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_18
    have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
    have hlogT_le_t : Real.log (T : ℝ) ≤ t := Real.log_le_log (by linarith) hT_le_L0
    have hnum : (T : ℝ) / 4 ≤ (T : ℝ) * Real.log 2 - Real.log ((T : ℝ) + 1) := by
      have h1 := log_add_one_le_quarter (show (17 : ℝ) ≤ (T : ℝ) by linarith)
      have h2 := half_le_log_two
      nlinarith
    have hk1 : ((T : ℝ) / 4) / t ≤ (k : ℝ) := by
      calc ((T : ℝ) / 4) / t
          ≤ ((T : ℝ) / 4) / Real.log (T : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogT_pos hlogT_le_t
        _ ≤ ((T : ℝ) * Real.log 2 - Real.log ((T : ℝ) + 1)) / Real.log (T : ℝ) :=
            div_le_div_of_nonneg_right hnum hlogT_pos.le
        _ ≤ (k : ℝ) := by simpa [k] using hpi
    calc L0 / (32 * α * t) = ((L0 / (8 * α)) / 4) / t := by ring
      _ ≤ ((T : ℝ) / 4) / t := by gcongr
      _ ≤ (k : ℝ) := hk1
  have hk_ge_2_r : (2 : ℝ) ≤ (k : ℝ) := by
    have hsqrt_ge : 128 * α ≤ Real.sqrt L0 := by
      rw [Real.le_sqrt (by positivity) hL0_pos.le]
      exact hlog2
    have ht_le : t ≤ 2 * Real.sqrt L0 := log_le_two_sqrt hL0_pos
    have hL0_sq : L0 = Real.sqrt L0 * Real.sqrt L0 := (Real.mul_self_sqrt hL0_pos.le).symm
    have h1 : (2 : ℝ) ≤ L0 / (32 * α * t) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 * (32 * α * t) ≤ 2 * (32 * α * (2 * Real.sqrt L0)) := by gcongr
        _ = (128 * α) * Real.sqrt L0 := by ring
        _ ≤ Real.sqrt L0 * Real.sqrt L0 := by gcongr
        _ = L0 := hL0_sq.symm
    linarith
  have hk_ge_2 : 2 ≤ k := by exact_mod_cast hk_ge_2_r
  have hpow_le_gamma : (2 : ℝ) ^ (k - 1) ≤ (gamma N α : ℝ) := by
    have hnat : 2 ^ (k - 1) ≤ 2 ^ k - 1 := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      conv_rhs => rw [hk1, pow_succ]
      omega
    exact_mod_cast hnat.trans hgamma_ge
  have hksub : L0 / (64 * α * t) ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hhalf_ratio : L0 / (64 * α * t) = (L0 / (32 * α * t)) / 2 := by ring
    linarith
  rw [Real.rpow_def_of_pos hN_pos]
  calc Real.exp (L0 * ((1 / (128 * α)) / t))
      ≤ Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        have hhalf := half_le_log_two
        calc L0 * ((1 / (128 * α)) / t)
            = (L0 / (64 * α * t)) * (1 / 2) := by ring
          _ ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by gcongr
    _ = (2 : ℝ) ^ (k - 1) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ (gamma N α : ℝ) := hpow_le_gamma

theorem OMA.solution : type_of% @OMA.S_mo_219587.main := by
  intro α hα
  refine ⟨1 / (128 * α), 4, by positivity, by positivity, ?_⟩
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog :
      Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ ((1 / (128 * α)) / Real.log (Real.log (N : ℝ))) ≤ (gamma N α : ℝ) ∧
        (gamma N α : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / Real.log (Real.log (N : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 32,
      hloglog.eventually_ge_atTop 16,
      hlog.eventually_ge_atTop (72 * α),
      hlog.eventually_ge_atTop ((128 * α) ^ 2)] with N hN32 ht hlog1 hlog2
    exact ⟨lower_bound_at hα hN32 ht hlog1 hlog2, gamma_le_rpow α hN32 ht⟩
  exact Filter.eventually_atTop.mp hev
