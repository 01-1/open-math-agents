import OMAStatements.S_mo_484780

/-!
# Proof for mo-484780

Encodes prime indicators in the base-8 expansion `a = ∑' k, d k / 8 ^ (k + 1)`
where `d k = 5` if `k.Prime` and `d k = 1` otherwise, so that for every
`n : ℕ` the fractional part of `8 ^ n * a` lies in `[5/8, 5/7] ⊂ (1/2, 1)`
when `n` is prime and in `[1/8, 3/14] ⊂ (0, 1/2)` otherwise.
-/

private lemma positivePart_nonneg (x : ℝ) : 0 ≤ OMA.S_mo_484780.positivePart x := by
  unfold OMA.S_mo_484780.positivePart
  rw [Real.sqrt_sq_eq_abs]
  have h : 0 ≤ x + |x| := by linarith [neg_le_abs x]
  linarith

private lemma positivePart_eq_zero_iff (x : ℝ) :
    OMA.S_mo_484780.positivePart x = 0 ↔ x ≤ 0 := by
  unfold OMA.S_mo_484780.positivePart
  rw [Real.sqrt_sq_eq_abs]
  constructor
  · intro h
    by_contra hx
    push Not at hx
    rw [abs_of_pos hx] at h
    linarith
  · intro hx
    rw [abs_of_nonpos hx]
    linarith

private noncomputable def digitInt (k : ℕ) : ℤ :=
  if k.Prime then 5 else 1

private noncomputable def digit (k : ℕ) : ℝ :=
  (digitInt k : ℝ)

private lemma digit_nonneg (k : ℕ) : 0 ≤ digit k := by
  unfold digit digitInt
  split_ifs <;> norm_num

private lemma digit_le_five (k : ℕ) : digit k ≤ 5 := by
  unfold digit digitInt
  split_ifs <;> norm_num

private lemma summable_digit_series : Summable (fun k : ℕ => digit k / (8 : ℝ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => 5 * (1 / 8 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).comp_injective
      Nat.succ_injective).mul_left 5
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (digit_nonneg k) (by positivity))
    (fun k => ?_) hgeom
  calc digit k / (8 : ℝ) ^ (k + 1)
      ≤ 5 / (8 : ℝ) ^ (k + 1) := div_le_div_of_nonneg_right (digit_le_five k) (by positivity)
    _ = 5 * (1 / 8 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow, div_eq_mul_inv]

private lemma sin_shift_digit (n : ℕ) :
    let r : ℝ := ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)
    0 ≤ r ∧ r ≤ 5 / 56 ∧
      Real.sin (2 * Real.pi * (8 : ℝ) ^ n * (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1))) =
        Real.sin (2 * Real.pi * (digit n / 8 + r)) := by
  intro r
  have hgeom : Summable (fun j : ℕ => (5 / 64 : ℝ) * (1 / 8 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left _
  have hr_le_term : ∀ j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2) ≤
      (5 / 64 : ℝ) * (1 / 8 : ℝ) ^ j := fun j => by
    calc digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)
        ≤ 5 / (8 : ℝ) ^ (j + 2) := div_le_div_of_nonneg_right (digit_le_five _) (by positivity)
      _ = (5 / 64 : ℝ) * (1 / 8 : ℝ) ^ j := by
          rw [pow_add, one_div, inv_pow]; ring
  have hr_sum : Summable (fun j : ℕ => digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)) :=
    Summable.of_nonneg_of_le (fun j => div_nonneg (digit_nonneg _) (by positivity))
      hr_le_term hgeom
  have hr_nonneg : 0 ≤ r := tsum_nonneg fun j => div_nonneg (digit_nonneg _) (by positivity)
  have hr_le : r ≤ 5 / 56 := by
    have htsum_le : r ≤ ∑' j : ℕ, (5 / 64 : ℝ) * (1 / 8 : ℝ) ^ j :=
      hr_sum.tsum_le_tsum hr_le_term hgeom
    have htsum_val : ∑' j : ℕ, (5 / 64 : ℝ) * (1 / 8 : ℝ) ^ j = 5 / 56 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)]
      norm_num
    linarith
  have hsplit : (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1)) =
      (∑ k ∈ Finset.range n, digit k / (8 : ℝ) ^ (k + 1)) +
        digit n / (8 : ℝ) ^ (n + 1) +
        ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + (n + 1) + 1) := by
    rw [← summable_digit_series.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
  set M : ℤ := ∑ k ∈ Finset.range n, digitInt k * (8 : ℤ) ^ (n - 1 - k)
  have hM : (8 : ℝ) ^ n * (∑ k ∈ Finset.range n, digit k / (8 : ℝ) ^ (k + 1)) = (M : ℝ) := by
    rw [Finset.mul_sum]
    push_cast [M]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hexp : (n - 1 - k) + (k + 1) = n := by omega
    calc (8 : ℝ) ^ n * (digit k / (8 : ℝ) ^ (k + 1))
        = digit k * ((8 : ℝ) ^ (n - 1 - k) * (8 : ℝ) ^ (k + 1)) / (8 : ℝ) ^ (k + 1) := by
          rw [← pow_add, hexp]; ring
      _ = digit k * (8 : ℝ) ^ (n - 1 - k) := by
          rw [← mul_assoc]
          exact mul_div_cancel_right₀ _ (by positivity)
      _ = (digitInt k : ℝ) * (8 : ℝ) ^ (n - 1 - k) := rfl
  have hr_eq : (8 : ℝ) ^ n * (∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + (n + 1) + 1)) = r := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hexp : j + (n + 1) + 1 = n + (j + 2) := by omega
    rw [hexp, pow_add, mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
  have h8n : (8 : ℝ) ^ n * (digit n / (8 : ℝ) ^ (n + 1)) = digit n / 8 := by
    rw [pow_succ]
    field_simp
  have hmul : (8 : ℝ) ^ n * (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1)) =
      (M : ℝ) + (digit n / 8 + r) := by
    calc (8 : ℝ) ^ n * (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1))
        = (8 : ℝ) ^ n * (∑ k ∈ Finset.range n, digit k / (8 : ℝ) ^ (k + 1)) +
            (8 : ℝ) ^ n * (digit n / (8 : ℝ) ^ (n + 1)) +
            (8 : ℝ) ^ n * (∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + (n + 1) + 1)) := by
          rw [hsplit, mul_add, mul_add]
      _ = (M : ℝ) + (digit n / 8 + r) := by rw [hM, h8n, hr_eq]; ring
  refine ⟨hr_nonneg, hr_le, ?_⟩
  rw [mul_assoc, hmul, mul_add]
  rw [show 2 * Real.pi * (M : ℝ) + 2 * Real.pi * (digit n / 8 + r) =
      2 * Real.pi * (digit n / 8 + r) + (M : ℤ) * (2 * Real.pi) by ring]
  exact Real.sin_add_int_mul_two_pi _ M

theorem OMA.solution : type_of% @OMA.S_mo_484780.main := by
  refine ⟨∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1), ?_⟩
  intro z
  have hzero_sum : OMA.S_mo_484780.primeZero (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1)) (z : ℝ) = 0 ↔
      Real.sin (2 * Real.pi * (8 : ℝ) ^ (z : ℝ) *
        (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1))) ≤ 0 ∧ -(z : ℝ) ≤ 0 := by
    unfold OMA.S_mo_484780.primeZero
    have h1 := positivePart_nonneg
      (Real.sin (2 * Real.pi * (8 : ℝ) ^ (z : ℝ) * (∑' k : ℕ, digit k / (8 : ℝ) ^ (k + 1))))
    have h2 := positivePart_nonneg (-(z : ℝ))
    rw [add_eq_zero_iff_of_nonneg h1 h2, positivePart_eq_zero_iff, positivePart_eq_zero_iff]
  rw [hzero_sum]
  constructor
  · rintro ⟨hsin, hz_neg⟩
    have hz_nonneg : 0 ≤ z := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (z : ℝ))
    refine ⟨hz_nonneg, ?_⟩
    set n : ℕ := z.toNat
    have hzn : (z : ℝ) = (n : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm
    rw [hzn, Real.rpow_natCast] at hsin
    obtain ⟨hr_nonneg, hr_le, hsin_eq⟩ := sin_shift_digit n
    rw [hsin_eq] at hsin
    by_contra hnot_prime
    have hdn : digit n = 1 := by simp [digit, digitInt, hnot_prime]
    rw [hdn] at hsin
    have hpos_arg : 0 < 2 * Real.pi * (1 / 8 +
        ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)) := by
      have := Real.pi_pos
      nlinarith
    have hlt_pi : 2 * Real.pi * (1 / 8 +
        ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)) < Real.pi := by
      have := Real.pi_pos
      nlinarith
    have hpos_sin := Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi
    linarith
  · rintro ⟨hz_nonneg, hprime⟩
    refine ⟨?_, neg_nonpos.mpr (by exact_mod_cast hz_nonneg : (0 : ℝ) ≤ (z : ℝ))⟩
    set n : ℕ := z.toNat
    have hzn : (z : ℝ) = (n : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm
    rw [hzn, Real.rpow_natCast]
    obtain ⟨hr_nonneg, hr_le, hsin_eq⟩ := sin_shift_digit n
    rw [hsin_eq]
    have hdn : digit n = 5 := by simp [digit, digitInt, hprime]
    rw [hdn]
    have hgt_pi : Real.pi < 2 * Real.pi * (5 / 8 +
        ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)) := by
      have := Real.pi_pos
      nlinarith
    have hlt_2pi : 2 * Real.pi * (5 / 8 +
        ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2)) < 2 * Real.pi := by
      have := Real.pi_pos
      nlinarith
    have hpos_sub : 0 < Real.sin (2 * Real.pi - 2 * Real.pi * (5 / 8 +
        ∑' j : ℕ, digit (j + (n + 1)) / (8 : ℝ) ^ (j + 2))) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at hpos_sub
    linarith
