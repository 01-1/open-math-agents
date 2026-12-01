import OMAStatements.S_mo_50339

namespace OMA.P_mo_50339

open Polynomial Real Complex Finset

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ j ∈ range (2 * m), f j = ∑ r ∈ range m, (f (2 * r) + f (2 * r + 1))
  | 0 => by simp
  | m + 1 => by
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_two_mul f m, sum_range_succ]
      abel

private lemma I_pow_two_mul (r : ℕ) : (Complex.I : ℂ) ^ (2 * r) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
  rw [pow_mul, Complex.I_sq]
  norm_cast

private lemma I_pow_two_mul_add_one (r : ℕ) :
    (Complex.I : ℂ) ^ (2 * r + 1) = (((-1 : ℝ) ^ r : ℝ) : ℂ) * Complex.I := by
  rw [pow_succ, I_pow_two_mul]

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma re_one_add_I_mul_pow_two_mul (t : ℝ) (m : ℕ) :
    ((1 + Complex.I * (t : ℂ)) ^ (2 * m)).re =
      ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * ((2 * m).choose (2 * r) : ℝ) * (t ^ 2) ^ r := by
  rw [add_comm (1 : ℂ), add_pow]
  simp only [one_pow, mul_one, mul_pow]
  rw [sum_range_succ, sum_range_two_mul, Complex.add_re, complex_re_sum]
  have h1 : ∀ r : ℕ,
      (Complex.I ^ (2 * r) * (t : ℂ) ^ (2 * r) * (((2 * m).choose (2 * r) : ℕ) : ℂ)).re =
        (-1 : ℝ) ^ r * ((2 * m).choose (2 * r) : ℝ) * (t ^ 2) ^ r := by
    intro r
    have heq :
        Complex.I ^ (2 * r) * (t : ℂ) ^ (2 * r) * (((2 * m).choose (2 * r) : ℕ) : ℂ) =
          ((((-1 : ℝ) ^ r * ((2 * m).choose (2 * r) : ℝ) * (t ^ 2) ^ r : ℝ)) : ℂ) := by
      rw [I_pow_two_mul]
      push_cast
      rw [pow_mul]
      ring
    rw [heq, Complex.ofReal_re]
  have h2 : ∀ r : ℕ,
      (Complex.I ^ (2 * r + 1) * (t : ℂ) ^ (2 * r + 1) *
        (((2 * m).choose (2 * r + 1) : ℕ) : ℂ)).re = 0 := by
    intro r
    have heq :
        Complex.I ^ (2 * r + 1) * (t : ℂ) ^ (2 * r + 1) *
          (((2 * m).choose (2 * r + 1) : ℕ) : ℂ) =
          ((((-1 : ℝ) ^ r * t ^ (2 * r + 1) * ((2 * m).choose (2 * r + 1) : ℝ) : ℝ)) : ℂ) *
            Complex.I := by
      rw [I_pow_two_mul_add_one]
      push_cast
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Complex.add_re, h1, h2, add_zero]
  rw [sum_range_succ, add_comm]

private lemma im_one_add_I_mul_pow_two_mul_add_one (t : ℝ) (m : ℕ) :
    ((1 + Complex.I * (t : ℂ)) ^ (2 * m + 1)).im =
      t * ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * ((2 * m + 1).choose (2 * r + 1) : ℝ) * (t ^ 2) ^ r := by
  rw [add_comm (1 : ℂ), add_pow]
  simp only [one_pow, mul_one, mul_pow]
  have hlen : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [hlen, sum_range_two_mul, complex_im_sum]
  have h1 : ∀ r : ℕ,
      (Complex.I ^ (2 * r) * (t : ℂ) ^ (2 * r) *
        (((2 * m + 1).choose (2 * r) : ℕ) : ℂ)).im = 0 := by
    intro r
    have heq :
        Complex.I ^ (2 * r) * (t : ℂ) ^ (2 * r) *
          (((2 * m + 1).choose (2 * r) : ℕ) : ℂ) =
          ((((-1 : ℝ) ^ r * t ^ (2 * r) * ((2 * m + 1).choose (2 * r) : ℝ) : ℝ)) : ℂ) := by
      rw [I_pow_two_mul]
      push_cast
      ring
    rw [heq, Complex.ofReal_im]
  have h2 : ∀ r : ℕ,
      (Complex.I ^ (2 * r + 1) * (t : ℂ) ^ (2 * r + 1) *
        (((2 * m + 1).choose (2 * r + 1) : ℕ) : ℂ)).im =
        t * ((-1 : ℝ) ^ r * ((2 * m + 1).choose (2 * r + 1) : ℝ) * (t ^ 2) ^ r) := by
    intro r
    have heq :
        Complex.I ^ (2 * r + 1) * (t : ℂ) ^ (2 * r + 1) *
          (((2 * m + 1).choose (2 * r + 1) : ℕ) : ℂ) =
          ((((t * ((-1 : ℝ) ^ r * ((2 * m + 1).choose (2 * r + 1) : ℝ) * (t ^ 2) ^ r)) : ℝ)) : ℂ) *
            Complex.I := by
      rw [I_pow_two_mul_add_one]
      push_cast
      rw [pow_succ, pow_mul]
      ring
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Complex.add_im, h1, h2, zero_add, mul_sum]

private lemma cos_add_I_sin_pow (θ : ℝ) (n : ℕ) :
    (Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ)) ^ n =
      Complex.cos ((n * θ : ℝ) : ℂ) + Complex.I * Complex.sin ((n * θ : ℝ) : ℂ) := by
  have h1 : Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, mul_comm (Complex.sin (θ : ℂ)) Complex.I]
  have h2 : Complex.cos ((n * θ : ℝ) : ℂ) + Complex.I * Complex.sin ((n * θ : ℝ) : ℂ) =
      Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, mul_comm (Complex.sin ((n * θ : ℝ) : ℂ)) Complex.I]
  rw [h1, h2, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma cos_add_I_sin_eq_cos_mul_one_add_I_tan (θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) =
      (Real.cos θ : ℂ) * (1 + Complex.I * (Real.tan θ : ℂ)) := by
  rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_cos]
  have hc : Complex.cos (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  field_simp [hc]

private lemma coeff_sum_C_mul_X_pow (s : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    (∑ r ∈ s, C (c r) * X ^ r).coeff j = if j ∈ s then c j else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, coeff_add, coeff_C_mul_X_pow, ih]
      by_cases hj : j = a
      · subst hj; simp [ha]
      · simp [hj]

private lemma prod_X_sub_C_monic {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ k ∈ s, (X - C (f k))).Monic :=
  monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (f k)

private lemma prod_X_sub_C_natDegree {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    (∏ k ∈ s, (X - C (f k))).natDegree = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, card_insert_of_notMem ha]
      have hm1 : (X - C (f a)).Monic := monic_X_sub_C (f a)
      have hm2 : (∏ k ∈ s, (X - C (f k))).Monic := prod_X_sub_C_monic s f
      rw [hm1.natDegree_mul' hm2.ne_zero, natDegree_X_sub_C, ih, add_comm]

private lemma coeff_X_sub_C_mul (c : ℝ) (p : Polynomial ℝ) (n : ℕ) :
    ((X - C c) * p).coeff (n + 1) = p.coeff n - c * p.coeff (n + 1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

private lemma prod_X_sub_C_coeff_pred {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    1 ≤ s.card → (∏ k ∈ s, (X - C (f k))).coeff (s.card - 1) = - ∑ k ∈ s, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      intro _
      rw [prod_insert ha, card_insert_of_notMem ha, sum_insert ha]
      rcases eq_empty_or_nonempty s with rfl | hs
      · simp
      · have hs1 : 1 ≤ s.card := card_pos.mpr hs
        have ihs := ih hs1
        have hdeg : (∏ k ∈ s, (X - C (f k))).natDegree = s.card := prod_X_sub_C_natDegree s f
        have hmon : (∏ k ∈ s, (X - C (f k))).Monic := prod_X_sub_C_monic s f
        have hcs : (∏ k ∈ s, (X - C (f k))).coeff s.card = 1 := by
          rw [← hdeg]
          exact hmon.leadingCoeff
        have hsub : s.card + 1 - 1 = (s.card - 1) + 1 := by omega
        rw [hsub, coeff_X_sub_C_mul]
        have hsub2 : s.card - 1 + 1 = s.card := by omega
        rw [hsub2, ihs, hcs]
        ring

private lemma prod_X_sub_C_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    2 ≤ s.card →
      (∑ k ∈ s, f k) ^ 2 - 2 * (∏ k ∈ s, (X - C (f k))).coeff (s.card - 2) =
        ∑ k ∈ s, (f k) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      intro hcard
      rw [card_insert_of_notMem ha] at hcard
      have hs1 : 1 ≤ s.card := by omega
      rcases eq_or_lt_of_le hs1 with hs_eq | hs_gt
      · obtain ⟨b, hb⟩ := card_eq_one.mp hs_eq.symm
        subst hb
        have hab : a ≠ b := by
          intro h; subst h; exact ha (mem_singleton_self a)
        simp only [prod_insert ha, prod_singleton, sum_insert ha, sum_singleton,
          card_insert_of_notMem ha, card_singleton]
        have h0 : ((X - C (f a)) * (X - C (f b))).coeff (1 + 1 - 2) = f a * f b := by
          rw [show 1 + 1 - 2 = 0 by norm_num, sub_mul, mul_sub, mul_sub]
          simp [coeff_sub]
        rw [h0]
        ring
      · have hs2 : 2 ≤ s.card := hs_gt
        have ihs := ih hs2
        have hpred := prod_X_sub_C_coeff_pred s f hs1
        rw [prod_insert ha, card_insert_of_notMem ha, sum_insert ha, sum_insert ha]
        have hsub : s.card + 1 - 2 = (s.card - 2) + 1 := by omega
        have hsub2 : s.card - 2 + 1 = s.card - 1 := by omega
        rw [hsub, coeff_X_sub_C_mul, hsub2, hpred]
        linarith

private lemma prod_X_sub_C_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : Set.InjOn f s) (Q : Polynomial ℝ) (hroots : ∀ k ∈ s, Q.IsRoot (f k)) :
    ∏ k ∈ s, (X - C (f k)) ∣ Q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hf_s : Set.InjOn f s := hf.mono (subset_insert a s)
      have hroots_s : ∀ k ∈ s, Q.IsRoot (f k) := fun k hk => hroots k (mem_insert_of_mem hk)
      obtain ⟨R, hR⟩ := ih hf_s hroots_s
      have ha_root : Q.IsRoot (f a) := hroots a (mem_insert_self a s)
      rw [IsRoot, hR, eval_mul] at ha_root
      have hprod_ne : (∏ k ∈ s, (X - C (f k))).eval (f a) ≠ 0 := by
        rw [eval_prod, Finset.prod_ne_zero_iff]
        intro k hk
        rw [eval_sub, eval_X, eval_C, sub_ne_zero]
        intro heq
        have hk_eq : a = k := hf (mem_insert_self a s) (mem_insert_of_mem hk) heq
        subst hk_eq
        exact ha hk
      have hR_root : R.IsRoot (f a) := (mul_eq_zero.mp ha_root).resolve_left hprod_ne
      obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr hR_root
      rw [prod_insert ha]
      refine ⟨T, ?_⟩
      rw [hR, hT]
      ring

private lemma eq_C_mul_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : Set.InjOn f s) (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ s.card)
    (hQ : Q ≠ 0) (hroots : ∀ k ∈ s, Q.IsRoot (f k)) :
    Q = C (Q.coeff s.card) * ∏ k ∈ s, (X - C (f k)) := by
  set P := ∏ k ∈ s, (X - C (f k))
  have hdvd : P ∣ Q := prod_X_sub_C_dvd s f hf Q hroots
  obtain ⟨R, hR⟩ := hdvd
  have hPmon : P.Monic := prod_X_sub_C_monic s f
  have hPdeg : P.natDegree = s.card := prod_X_sub_C_natDegree s f
  have hRne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hQ hR
  have hdeg_mul : Q.natDegree = P.natDegree + R.natDegree := by
    rw [hR]
    exact natDegree_mul hPmon.ne_zero hRne
  have hRdeg : R.natDegree = 0 := by omega
  set c := R.coeff 0
  have hRC : R = C c := eq_C_of_natDegree_eq_zero hRdeg
  have hQeq : Q = C c * P := by rw [hR, hRC, mul_comm]
  have hPc : P.coeff s.card = 1 := by rw [← hPdeg]; exact hPmon.leadingCoeff
  have hQc : Q.coeff s.card = c := by
    conv_lhs => rw [hQeq]
    rw [coeff_C_mul, hPc, mul_one]
  rw [hQc]
  exact hQeq

private lemma two_mul_choose_two (m : ℕ) : (2 * m).choose 2 = m * (2 * m - 1) := by
  rw [Nat.choose_two_right]
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma six_mul_two_mul_choose_four (m : ℕ) :
    6 * (2 * m).choose 4 = m * (2 * m - 1) * (m - 1) * (2 * m - 3) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * m) 4
  have h4 : Nat.factorial 4 = 24 := by norm_num
  have hLHS : 4 * (6 * (2 * m).choose 4) = 24 * (2 * m).choose 4 := by ring
  have hdesc_val : (2 * m).descFactorial 4 =
      2 * m * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    ring
  have htwo : 2 * m - 2 = 2 * (m - 1) := by omega
  rw [htwo] at hdesc_val
  have hRHS : 2 * m * (2 * m - 1) * (2 * (m - 1)) * (2 * m - 3) =
      4 * (m * (2 * m - 1) * (m - 1) * (2 * m - 3)) := by ring
  rw [hdesc, h4, ← hLHS, hRHS] at hdesc_val
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) hdesc_val

private lemma part1_and_part3 (m : ℕ) :
    (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2 =
        (m : ℝ) * (2 * (m : ℝ) - 1)) ∧
    (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 4 =
        (m : ℝ) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) / 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let θ : ℕ → ℝ := fun k => Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))
    let f : ℕ → ℝ := fun k => Real.tan (θ k) ^ 2
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1 : 1 ≤ m := hm
    have hθ_mem : ∀ k ∈ Icc 1 m, θ k ∈ Set.Ioo 0 (Real.pi / 2) := by
      intro k hk
      rw [mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
      have hnum : 0 < 2 * (k : ℝ) - 1 := by linarith
      refine ⟨?_, ?_⟩
      · dsimp [θ]
        positivity
      · dsimp [θ]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
    have htan_pos : ∀ k ∈ Icc 1 m, 0 < Real.tan (θ k) := fun k hk =>
      Real.tan_pos_of_pos_of_lt_pi_div_two (hθ_mem k hk).1 (hθ_mem k hk).2
    have hcos_ne : ∀ k ∈ Icc 1 m, Real.cos (θ k) ≠ 0 := by
      intro k hk
      have hmem := hθ_mem k hk
      have hpos : 0 < Real.cos (θ k) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
      exact hpos.ne'
    have hf_inj : Set.InjOn f (Icc 1 m) := by
      have hlt_ne : ∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j < k → f j ≠ f k := by
        intro j hj k hk hjlt
        have hjltR : (j : ℝ) < k := by exact_mod_cast hjlt
        have hθ_lt : θ j < θ k := by
          dsimp [θ]
          gcongr
        have hj_mem : θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, (hθ_mem j hj).1], (hθ_mem j hj).2⟩
        have hk_mem : θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, (hθ_mem k hk).1], (hθ_mem k hk).2⟩
        have htan_lt : Real.tan (θ j) < Real.tan (θ k) :=
          Real.strictMonoOn_tan hj_mem hk_mem hθ_lt
        have hsq_lt : Real.tan (θ j) ^ 2 < Real.tan (θ k) ^ 2 := by
          nlinarith [htan_pos j hj, htan_pos k hk]
        exact hsq_lt.ne
      intro j hj k hk hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd hjk (hlt_ne j hj k hk hlt)
      · rfl
      · exact absurd hjk.symm (hlt_ne k hk j hj hgt)
    let Q : Polynomial ℝ :=
      ∑ r ∈ range (m + 1), C ((-1 : ℝ) ^ r * ((2 * m).choose (2 * r) : ℝ)) * X ^ r
    have hQ_coeff : ∀ j : ℕ,
        Q.coeff j = if j ∈ range (m + 1) then (-1 : ℝ) ^ j * ((2 * m).choose (2 * j) : ℝ) else 0 :=
      fun j => coeff_sum_C_mul_X_pow (range (m + 1)) _ j
    have hQ_cm : Q.coeff m = (-1 : ℝ) ^ m := by
      rw [hQ_coeff m, if_pos (mem_range.mpr (Nat.lt_succ_self m)), Nat.choose_self]
      norm_num
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hQ_cm
      exact (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hQ_cm.symm
    have hQ_deg : Q.natDegree ≤ m := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le m, fun r hr => ?_⟩
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hr))
    have hQ_roots : ∀ k ∈ Icc 1 m, Q.IsRoot (f k) := by
      intro k hk
      rw [IsRoot]
      have heval : Q.eval (f k) =
          ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * ((2 * m).choose (2 * r) : ℝ) * (f k) ^ r := by
        simp [Q, eval_finsetSum, eval_mul, eval_pow, eval_X]
      rw [heval]
      dsimp [f]
      rw [← re_one_add_I_mul_pow_two_mul (Real.tan (θ k)) m]
      have hpow : (Real.cos (θ k) : ℂ) ^ (2 * m) * (1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m) =
          Complex.cos (((2 * m : ℕ) * θ k : ℝ) : ℂ) +
            Complex.I * Complex.sin (((2 * m : ℕ) * θ k : ℝ) : ℂ) := by
        rw [← mul_pow, ← cos_add_I_sin_eq_cos_mul_one_add_I_tan (θ k) (hcos_ne k hk),
          cos_add_I_sin_pow]
      have hre := congr_arg Complex.re hpow
      have hangle : ((2 * m : ℕ) * θ k : ℝ) = Real.pi / 2 + ((k - 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [θ]
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        push_cast [hk1]
        field_simp [hm_pos.ne']
        ring
      have hcos_zero : Real.cos (((2 * m : ℕ) * θ k : ℝ)) = 0 := by
        rw [hangle, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
      have hLHS_re :
          ((Real.cos (θ k) : ℂ) ^ (2 * m) * (1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m)).re =
            Real.cos (θ k) ^ (2 * m) * ((1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m)).re := by
        have hcast : ((Real.cos (θ k) : ℂ) ^ (2 * m)) = ((Real.cos (θ k) ^ (2 * m) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hRHS_re :
          (Complex.cos (((2 * m : ℕ) * θ k : ℝ) : ℂ) +
            Complex.I * Complex.sin (((2 * m : ℕ) * θ k : ℝ) : ℂ)).re =
              Real.cos (((2 * m : ℕ) * θ k : ℝ)) := by
        rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hLHS_re, hRHS_re, hcos_zero] at hre
      exact (mul_eq_zero.mp hre).resolve_left (pow_ne_zero (2 * m) (hcos_ne k hk))
    have hcard : (Icc 1 m).card = m := by simp
    have hQ_fac := eq_C_mul_prod_X_sub_C (Icc 1 m) f hf_inj Q (by simpa [hcard] using hQ_deg) hQ_ne hQ_roots
    rw [hcard, hQ_cm] at hQ_fac
    have hpart1 : ∑ k ∈ Icc 1 m, f k = (m : ℝ) * (2 * (m : ℝ) - 1) := by
      have hpred := prod_X_sub_C_coeff_pred (Icc 1 m) f (by simpa [hcard] using hm1)
      rw [hcard] at hpred
      have hc1 : Q.coeff (m - 1) = (-1 : ℝ) ^ m * (∏ k ∈ Icc 1 m, (X - C (f k))).coeff (m - 1) := by
        conv_lhs => rw [hQ_fac]
        rw [coeff_C_mul]
      rw [hpred] at hc1
      have hQ_cm1 : Q.coeff (m - 1) = (-1 : ℝ) ^ (m - 1) * ((2 * m).choose (2 * (m - 1)) : ℝ) := by
        rw [hQ_coeff (m - 1), if_pos (mem_range.mpr (by omega))]
      have hch : (2 * m).choose (2 * (m - 1)) = m * (2 * m - 1) := by
        have hsymm : 2 * (m - 1) ≤ 2 * m := by omega
        rw [← Nat.choose_symm hsymm]
        have h2 : 2 * m - 2 * (m - 1) = 2 := by omega
        rw [h2, two_mul_choose_two]
      rw [hch] at hQ_cm1
      have hpow_m : (-1 : ℝ) ^ m = (-1 : ℝ) * (-1 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [hpow_m] at hc1
      have hnz : (-1 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have heq : ((-1 : ℝ) * (-1 : ℝ) ^ (m - 1)) * (- ∑ k ∈ Icc 1 m, f k) =
          (-1 : ℝ) ^ (m - 1) * ((m * (2 * m - 1) : ℕ) : ℝ) := hc1.symm.trans hQ_cm1
      have heq2 : ∑ k ∈ Icc 1 m, f k = ((m * (2 * m - 1) : ℕ) : ℝ) := by
        have hmul : (-1 : ℝ) ^ (m - 1) * ∑ k ∈ Icc 1 m, f k =
            (-1 : ℝ) ^ (m - 1) * ((m * (2 * m - 1) : ℕ) : ℝ) := by linarith
        exact mul_left_cancel₀ hnz hmul
      rw [heq2]
      push_cast [show 1 ≤ 2 * m by omega]
      ring
    refine ⟨hpart1, ?_⟩
    rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
    · subst hm_eq1
      simp only [Icc_self, sum_singleton, Nat.cast_one]
      have hpi4 : Real.pi * (2 * (1 : ℝ) - 1) / (4 * (1 : ℝ)) = Real.pi / 4 := by ring
      rw [hpi4, Real.tan_pi_div_four]
      norm_num
    · have hm_ge2 : 2 ≤ m := hm2
      have hsq := prod_X_sub_C_sum_sq (Icc 1 m) f (by simpa [hcard] using hm_ge2)
      rw [hcard] at hsq
      have hc2 : Q.coeff (m - 2) = (-1 : ℝ) ^ m * (∏ k ∈ Icc 1 m, (X - C (f k))).coeff (m - 2) := by
        conv_lhs => rw [hQ_fac]
        rw [coeff_C_mul]
      have hQ_cm2 : Q.coeff (m - 2) = (-1 : ℝ) ^ (m - 2) * ((2 * m).choose (2 * (m - 2)) : ℝ) := by
        rw [hQ_coeff (m - 2), if_pos (mem_range.mpr (by omega))]
      have hch4 : (2 * m).choose (2 * (m - 2)) = (2 * m).choose 4 := by
        have hsymm : 2 * (m - 2) ≤ 2 * m := by omega
        rw [← Nat.choose_symm hsymm]
        congr 1
        omega
      rw [hch4] at hQ_cm2
      have hpow_m2 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 2) := by
        conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
        norm_num
      have hcoeff_val : (∏ k ∈ Icc 1 m, (X - C (f k))).coeff (m - 2) =
          ((2 * m).choose 4 : ℝ) := by
        have h1 : (-1 : ℝ) ^ m * (∏ k ∈ Icc 1 m, (X - C (f k))).coeff (m - 2) =
            (-1 : ℝ) ^ m * ((2 * m).choose 4 : ℝ) := by
          rw [← hc2, hQ_cm2, hpow_m2]
        exact mul_left_cancel₀ (pow_ne_zero m (by norm_num)) h1
      have hch4_real : 6 * ((2 * m).choose 4 : ℝ) =
          (m : ℝ) * (2 * (m : ℝ) - 1) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 3) := by
        have hnat := six_mul_two_mul_choose_four m
        have hcast := congr_arg (Nat.cast : ℕ → ℝ) hnat
        push_cast [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega] at hcast
        exact hcast
      have hsum_f_sq : ∑ k ∈ Icc 1 m, (f k) ^ 2 =
          ∑ k ∈ Icc 1 m, Real.tan (θ k) ^ 4 := by
        refine sum_congr rfl fun k _ => ?_
        dsimp [f]; ring
      rw [← hsum_f_sq, ← hsq, hpart1, hcoeff_val]
      linarith

private lemma part2 (m : ℕ) :
    ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2 =
      (m : ℝ) * (2 * (m : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let θ : ℕ → ℝ := fun k => Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)
    let f : ℕ → ℝ := fun k => Real.tan (θ k) ^ 2
    have hm1 : 1 ≤ m := hm
    have hθ_mem : ∀ k ∈ Icc 1 m, θ k ∈ Set.Ioo 0 (Real.pi / 2) := by
      intro k hk
      rw [mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
      refine ⟨?_, ?_⟩
      · dsimp [θ]; positivity
      · dsimp [θ]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
    have htan_pos : ∀ k ∈ Icc 1 m, 0 < Real.tan (θ k) := fun k hk =>
      Real.tan_pos_of_pos_of_lt_pi_div_two (hθ_mem k hk).1 (hθ_mem k hk).2
    have hcos_ne : ∀ k ∈ Icc 1 m, Real.cos (θ k) ≠ 0 := by
      intro k hk
      have hmem := hθ_mem k hk
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩).ne'
    have hf_inj : Set.InjOn f (Icc 1 m) := by
      have hlt_ne : ∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j < k → f j ≠ f k := by
        intro j hj k hk hjlt
        have hjltR : (j : ℝ) < k := by exact_mod_cast hjlt
        have hθ_lt : θ j < θ k := by
          dsimp [θ]
          gcongr
        have hj_mem : θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, (hθ_mem j hj).1], (hθ_mem j hj).2⟩
        have hk_mem : θ k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, (hθ_mem k hk).1], (hθ_mem k hk).2⟩
        have htan_lt : Real.tan (θ j) < Real.tan (θ k) :=
          Real.strictMonoOn_tan hj_mem hk_mem hθ_lt
        have hsq_lt : Real.tan (θ j) ^ 2 < Real.tan (θ k) ^ 2 := by
          nlinarith [htan_pos j hj, htan_pos k hk]
        exact hsq_lt.ne
      intro j hj k hk hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd hjk (hlt_ne j hj k hk hlt)
      · rfl
      · exact absurd hjk.symm (hlt_ne k hk j hj hgt)
    let P : Polynomial ℝ :=
      ∑ r ∈ range (m + 1), C ((-1 : ℝ) ^ r * ((2 * m + 1).choose (2 * r + 1) : ℝ)) * X ^ r
    have hP_coeff : ∀ j : ℕ,
        P.coeff j = if j ∈ range (m + 1) then (-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ) else 0 :=
      fun j => coeff_sum_C_mul_X_pow (range (m + 1)) _ j
    have hP_cm : P.coeff m = (-1 : ℝ) ^ m := by
      rw [hP_coeff m, if_pos (mem_range.mpr (Nat.lt_succ_self m)), Nat.choose_self]
      norm_num
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hP_cm
      exact (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) hP_cm.symm
    have hP_deg : P.natDegree ≤ m := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le m, fun r hr => ?_⟩
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hr))
    have hP_roots : ∀ k ∈ Icc 1 m, P.IsRoot (f k) := by
      intro k hk
      rw [IsRoot]
      have heval : P.eval (f k) =
          ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * ((2 * m + 1).choose (2 * r + 1) : ℝ) * (f k) ^ r := by
        simp [P, eval_finsetSum, eval_mul, eval_pow, eval_X]
      rw [heval]
      dsimp [f]
      have him := im_one_add_I_mul_pow_two_mul_add_one (Real.tan (θ k)) m
      have hpow : (Real.cos (θ k) : ℂ) ^ (2 * m + 1) *
          (1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m + 1) =
          Complex.cos (((2 * m + 1 : ℕ) * θ k : ℝ) : ℂ) +
            Complex.I * Complex.sin (((2 * m + 1 : ℕ) * θ k : ℝ) : ℂ) := by
        rw [← mul_pow, ← cos_add_I_sin_eq_cos_mul_one_add_I_tan (θ k) (hcos_ne k hk),
          cos_add_I_sin_pow]
      have hpow_im := congr_arg Complex.im hpow
      have hangle : ((2 * m + 1 : ℕ) * θ k : ℝ) = (k : ℝ) * Real.pi := by
        dsimp [θ]
        push_cast
        have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]
      have hsin_zero : Real.sin (((2 * m + 1 : ℕ) * θ k : ℝ)) = 0 := by
        rw [hangle, Real.sin_nat_mul_pi]
      have hLHS_im :
          ((Real.cos (θ k) : ℂ) ^ (2 * m + 1) *
            (1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m + 1)).im =
            Real.cos (θ k) ^ (2 * m + 1) *
              ((1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m + 1)).im := by
        have hcast : ((Real.cos (θ k) : ℂ) ^ (2 * m + 1)) =
            ((Real.cos (θ k) ^ (2 * m + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hRHS_im :
          (Complex.cos (((2 * m + 1 : ℕ) * θ k : ℝ) : ℂ) +
            Complex.I * Complex.sin (((2 * m + 1 : ℕ) * θ k : ℝ) : ℂ)).im =
              Real.sin (((2 * m + 1 : ℕ) * θ k : ℝ)) := by
        rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hLHS_im, hRHS_im, hsin_zero] at hpow_im
      have him_zero : ((1 + Complex.I * (Real.tan (θ k) : ℂ)) ^ (2 * m + 1)).im = 0 :=
        (mul_eq_zero.mp hpow_im).resolve_left (pow_ne_zero _ (hcos_ne k hk))
      rw [him] at him_zero
      exact (mul_eq_zero.mp him_zero).resolve_left (htan_pos k hk).ne'
    have hcard : (Icc 1 m).card = m := by simp
    have hP_fac := eq_C_mul_prod_X_sub_C (Icc 1 m) f hf_inj P (by simpa [hcard] using hP_deg) hP_ne hP_roots
    rw [hcard, hP_cm] at hP_fac
    have hpred := prod_X_sub_C_coeff_pred (Icc 1 m) f (by simpa [hcard] using hm1)
    rw [hcard] at hpred
    have hc1 : P.coeff (m - 1) = (-1 : ℝ) ^ m * (∏ k ∈ Icc 1 m, (X - C (f k))).coeff (m - 1) := by
      conv_lhs => rw [hP_fac]
      rw [coeff_C_mul]
    rw [hpred] at hc1
    have hP_cm1 : P.coeff (m - 1) =
        (-1 : ℝ) ^ (m - 1) * ((2 * m + 1).choose (2 * (m - 1) + 1) : ℝ) := by
      rw [hP_coeff (m - 1), if_pos (mem_range.mpr (by omega))]
    have hch : (2 * m + 1).choose (2 * (m - 1) + 1) = m * (2 * m + 1) := by
      have hsymm : 2 * (m - 1) + 1 ≤ 2 * m + 1 := by omega
      rw [← Nat.choose_symm hsymm]
      have h2 : 2 * m + 1 - (2 * (m - 1) + 1) = 2 := by omega
      rw [h2, Nat.choose_two_right]
      have hmul : (2 * m + 1) * (2 * m + 1 - 1) / 2 = m * (2 * m + 1) := by
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]
        rw [show (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      exact hmul
    rw [hch] at hP_cm1
    have hpow_m : (-1 : ℝ) ^ m = (-1 : ℝ) * (-1 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow_m] at hc1
    have hnz : (-1 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq : ((-1 : ℝ) * (-1 : ℝ) ^ (m - 1)) * (- ∑ k ∈ Icc 1 m, f k) =
        (-1 : ℝ) ^ (m - 1) * ((m * (2 * m + 1) : ℕ) : ℝ) := hc1.symm.trans hP_cm1
    have heq2 : ∑ k ∈ Icc 1 m, f k = ((m * (2 * m + 1) : ℕ) : ℝ) := by
      have hmul : (-1 : ℝ) ^ (m - 1) * ∑ k ∈ Icc 1 m, f k =
          (-1 : ℝ) ^ (m - 1) * ((m * (2 * m + 1) : ℕ) : ℝ) := by linarith
      exact mul_left_cancel₀ hnz hmul
    rw [heq2]
    push_cast
    ring

theorem solution :
    ∀ m : ℕ,
      (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2 =
          (m : ℝ) * (2 * (m : ℝ) - 1)) ∧
      (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2 =
          (m : ℝ) * (2 * (m : ℝ) + 1)) ∧
      (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 4 =
          (m : ℝ) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) / 3) := by
  intro m
  obtain ⟨h1, h3⟩ := part1_and_part3 m
  exact ⟨h1, part2 m, h3⟩

end OMA.P_mo_50339

theorem OMA.solution : type_of% @OMA.S_mo_50339.main := OMA.P_mo_50339.solution
