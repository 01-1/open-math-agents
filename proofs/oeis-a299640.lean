import OMAStatements.S_oeis_a299640

open OMA.S_oeis_a299640

private noncomputable def dReal (x : ℝ) : ℝ :=
  (Real.cos (x + 1) + Real.sin (x + 1)) - (Real.cos x + Real.sin x)

private lemma dReal_nat (n : ℕ) : dReal (n : ℝ) = d n := rfl

private lemma dReal_periodic (x : ℝ) (k : ℤ) :
    dReal (x + (k : ℝ) * (2 * Real.pi)) = dReal x := by
  simp only [dReal]
  have h1 : x + (k : ℝ) * (2 * Real.pi) + 1 = (x + 1) + (k : ℝ) * (2 * Real.pi) := by ring
  rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma dReal_formula (x : ℝ) :
    dReal x = 2 * Real.sqrt (1 - Real.cos 1) * Real.cos (x + 1 / 2 + Real.pi / 4) := by
  have hsin_pos : 0 < Real.sin (1 / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    linarith [Real.pi_gt_three]
  have h1cos : 1 - Real.cos 1 = 2 * (Real.sin (1 / 2)) ^ 2 := by
    have hcos := Real.cos_two_mul (1 / 2)
    have hsq := Real.sin_sq_add_cos_sq (1 / 2)
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h1] at hcos
    linarith
  have hsqrt : Real.sqrt (1 - Real.cos 1) = Real.sqrt 2 * Real.sin (1 / 2) := by
    rw [h1cos, Real.sqrt_mul (by norm_num), Real.sqrt_sq hsin_pos.le]
  have hcos_sub : Real.cos (x + 1) - Real.cos x = -2 * Real.sin (x + 1 / 2) * Real.sin (1 / 2) := by
    have hA := Real.cos_add (x + 1 / 2) (1 / 2)
    have hB := Real.cos_sub (x + 1 / 2) (1 / 2)
    have hx1 : x + 1 / 2 + 1 / 2 = x + 1 := by ring
    have hx0 : x + 1 / 2 - 1 / 2 = x := by ring
    rw [hx1] at hA
    rw [hx0] at hB
    linarith
  have hsin_sub : Real.sin (x + 1) - Real.sin x = 2 * Real.cos (x + 1 / 2) * Real.sin (1 / 2) := by
    have hA := Real.sin_add (x + 1 / 2) (1 / 2)
    have hB := Real.sin_sub (x + 1 / 2) (1 / 2)
    have hx1 : x + 1 / 2 + 1 / 2 = x + 1 := by ring
    have hx0 : x + 1 / 2 - 1 / 2 = x := by ring
    rw [hx1] at hA
    rw [hx0] at hB
    linarith
  have htrig : Real.cos (x + 1 / 2 + Real.pi / 4) =
      (Real.cos (x + 1 / 2) - Real.sin (x + 1 / 2)) / Real.sqrt 2 := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hsq2]
  rw [hsqrt, htrig]
  have hd : dReal x = (Real.cos (x + 1) - Real.cos x) + (Real.sin (x + 1) - Real.sin x) := by
    dsimp [dReal]
    ring
  rw [hd, hcos_sub, hsin_sub]
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsq2]
  ring

private lemma amp_pos : 0 < 2 * Real.sqrt (1 - Real.cos 1) := by
  have hlt : Real.cos 1 < 1 := by
    have hsin : Real.sin (1 / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
    have h1cos : 1 - Real.cos 1 = 2 * (Real.sin (1 / 2)) ^ 2 := by
      have hcos := Real.cos_two_mul (1 / 2)
      have hsq := Real.sin_sq_add_cos_sq (1 / 2)
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1] at hcos
      linarith
    have hsq : 0 < (Real.sin (1 / 2)) ^ 2 := sq_pos_of_ne_zero hsin
    linarith
  have hpos : 0 < 1 - Real.cos 1 := sub_pos.mpr hlt
  positivity

private lemma d_ge_limit (n : ℕ) : -2 * Real.sqrt (1 - Real.cos 1) ≤ d n := by
  rw [← dReal_nat, dReal_formula]
  have hamp : 0 ≤ 2 * Real.sqrt (1 - Real.cos 1) := amp_pos.le
  have hcos : -1 ≤ Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) := Real.neg_one_le_cos _
  nlinarith

private lemma d_gt_limit (n : ℕ) : -2 * Real.sqrt (1 - Real.cos 1) < d n := by
  refine lt_of_le_of_ne (d_ge_limit n) ?_
  intro heq
  rw [← dReal_nat, dReal_formula] at heq
  have hamp : 2 * Real.sqrt (1 - Real.cos 1) ≠ 0 := amp_pos.ne'
  have hcos : Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) = -1 := by
    have hmul : 2 * Real.sqrt (1 - Real.cos 1) * Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) =
        2 * Real.sqrt (1 - Real.cos 1) * (-1) := by linarith
    exact mul_left_cancel₀ hamp hmul
  have hsin : Real.sin ((n : ℝ) + 1 / 2 + Real.pi / 4) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) + 1 / 2 + Real.pi / 4)
    rw [hcos] at hsq
    have hsq0 : Real.sin ((n : ℝ) + 1 / 2 + Real.pi / 4) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : ((4 * k - 1 : ℤ) : ℝ) * Real.pi = ((4 * (n : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hkne : ((4 * k - 1 : ℤ) : ℝ) ≠ 0 := by
    have hne : 4 * k - 1 ≠ 0 := by omega
    exact_mod_cast hne
  have hrat : Real.pi = (((4 * (n : ℤ) + 2 : ℤ) / (4 * k - 1 : ℤ) : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hkne]
    linarith [hpi]
  exact irrational_pi.ne_rat _ hrat

private lemma exists_nat_close_to_theta (N : ℕ) (θ η : ℝ) (hη : 0 < η) :
    ∃ (m : ℕ) (k : ℤ), N < m ∧ |(m : ℝ) + (k : ℝ) * (2 * Real.pi) - θ| < η := by
  have hirr : Irrational (1 / (2 * Real.pi)) := by
    have h2pi : Irrational (2 * Real.pi) := irrational_pi.natCast_mul (by norm_num)
    simpa [one_div] using h2pi.inv
  have hdense : Dense (AddSubgroup.closure ({(1 : ℝ), 2 * Real.pi} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr
  have hclosure : ∀ z ∈ AddSubgroup.closure ({(1 : ℝ), 2 * Real.pi} : Set ℝ),
      ∃ m k : ℤ, z = (m : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m1, k1, rfl⟩ := hx
      obtain ⟨m2, k2, rfl⟩ := hy
      exact ⟨m1 + m2, k1 + k2, by push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨m1, k1, rfl⟩ := hx
      exact ⟨-m1, -k1, by push_cast; ring⟩
  obtain ⟨z0, hz0_dist, hz0_mem⟩ :=
    Metric.dense_iff.mp hdense θ (η / 2) (half_pos hη)
  rw [Metric.mem_ball, Real.dist_eq] at hz0_dist
  obtain ⟨m0, k0, rfl⟩ := hclosure z0 hz0_mem
  let T : ℕ := N + 1 + m0.natAbs
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  let r : ℝ := min (2 * Real.pi) (η / (2 * (T : ℝ)))
  have hr_pos : 0 < r := lt_min (by positivity [Real.pi_pos]) (by positivity)
  obtain ⟨z1, hz1_dist, hz1_mem⟩ :=
    Metric.dense_iff.mp hdense (r / 2) (r / 2) (half_pos hr_pos)
  rw [Metric.mem_ball, Real.dist_eq] at hz1_dist
  have hz1_pos : 0 < z1 := by
    rw [abs_sub_lt_iff] at hz1_dist
    linarith
  have hz1_lt : z1 < r := by
    rw [abs_sub_lt_iff] at hz1_dist
    linarith
  obtain ⟨m1, k1, hz1_eq⟩ := hclosure z1 hz1_mem
  have hm1_ne : m1 ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, zero_add] at hz1_eq
    have hk_pos : 0 < (k1 : ℝ) * (2 * Real.pi) := hz1_eq ▸ hz1_pos
    have hk1 : (0 : ℝ) < (k1 : ℝ) := by
      nlinarith [Real.pi_pos]
    have hk_int : (1 : ℤ) ≤ k1 := by
      have : (0 : ℤ) < k1 := by exact_mod_cast hk1
      omega
    have hk_ge : 2 * Real.pi ≤ (k1 : ℝ) * (2 * Real.pi) := by
      have : (1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hk_int
      nlinarith [Real.pi_pos]
    have hlt_2pi : (k1 : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
      calc (k1 : ℝ) * (2 * Real.pi) = z1 := hz1_eq.symm
        _ < r := hz1_lt
        _ ≤ 2 * Real.pi := min_le_left _ _
    linarith
  obtain ⟨m', k', hm'_pos, hz'_bound⟩ :
      ∃ m' k' : ℤ, 1 ≤ m' ∧ |(m' : ℝ) + (k' : ℝ) * (2 * Real.pi)| < η / (2 * (T : ℝ)) := by
    have hlt_eta : |z1| < η / (2 * (T : ℝ)) := by
      rw [abs_of_pos hz1_pos]
      exact lt_of_lt_of_le hz1_lt (min_le_right _ _)
    rcases Int.lt_or_gt_of_ne hm1_ne with hm1_neg | hm1_pos
    · refine ⟨-m1, -k1, by omega, ?_⟩
      have heq : ((-m1 : ℤ) : ℝ) + ((-k1 : ℤ) : ℝ) * (2 * Real.pi) = -z1 := by
        rw [hz1_eq]
        push_cast
        ring
      rw [heq, abs_neg]
      exact hlt_eta
    · refine ⟨m1, k1, by omega, ?_⟩
      rw [← hz1_eq]
      exact hlt_eta
  have hm_int_gt : (N : ℤ) < (T : ℤ) * m' + m0 := by
    have h1 : (T : ℤ) ≤ (T : ℤ) * m' := by nlinarith
    have h2 : (m0.natAbs : ℤ) + m0 ≥ 0 := by omega
    dsimp [T] at h1 ⊢
    omega
  let m : ℕ := ((T : ℤ) * m' + m0).toNat
  have hm_cast : (m : ℤ) = (T : ℤ) * m' + m0 := Int.toNat_of_nonneg (by omega)
  have hm_gt : N < m := by omega
  refine ⟨m, (T : ℤ) * k' + k0, hm_gt, ?_⟩
  have hm_real : (m : ℝ) = (T : ℝ) * (m' : ℝ) + (m0 : ℝ) := by exact_mod_cast hm_cast
  have htri : |(m : ℝ) + (((T : ℤ) * k' + k0 : ℤ) : ℝ) * (2 * Real.pi) - θ| ≤
      |(m0 : ℝ) + (k0 : ℝ) * (2 * Real.pi) - θ| +
      (T : ℝ) * |(m' : ℝ) + (k' : ℝ) * (2 * Real.pi)| := by
    have heq : (m : ℝ) + (((T : ℤ) * k' + k0 : ℤ) : ℝ) * (2 * Real.pi) - θ =
        ((m0 : ℝ) + (k0 : ℝ) * (2 * Real.pi) - θ) +
        (T : ℝ) * ((m' : ℝ) + (k' : ℝ) * (2 * Real.pi)) := by
      rw [hm_real]
      push_cast
      ring
    rw [heq]
    calc |((m0 : ℝ) + (k0 : ℝ) * (2 * Real.pi) - θ) +
            (T : ℝ) * ((m' : ℝ) + (k' : ℝ) * (2 * Real.pi))|
        ≤ |(m0 : ℝ) + (k0 : ℝ) * (2 * Real.pi) - θ| +
          |(T : ℝ) * ((m' : ℝ) + (k' : ℝ) * (2 * Real.pi))| := abs_add_le _ _
      _ = |(m0 : ℝ) + (k0 : ℝ) * (2 * Real.pi) - θ| +
          (T : ℝ) * |(m' : ℝ) + (k' : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos hT_pos]
  have hprod_lt : (T : ℝ) * |(m' : ℝ) + (k' : ℝ) * (2 * Real.pi)| < η / 2 := by
    calc (T : ℝ) * |(m' : ℝ) + (k' : ℝ) * (2 * Real.pi)|
        < (T : ℝ) * (η / (2 * (T : ℝ))) := mul_lt_mul_of_pos_left hz'_bound hT_pos
      _ = η / 2 := by field_simp [hT_pos.ne']
  linarith

private lemma exists_d_lt (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, N < m ∧ d m < -2 * Real.sqrt (1 - Real.cos 1) + ε := by
  let θ : ℝ := Real.pi - 1 / 2 - Real.pi / 4
  have hθ_val : dReal θ = -2 * Real.sqrt (1 - Real.cos 1) := by
    rw [dReal_formula]
    have harg : θ + 1 / 2 + Real.pi / 4 = Real.pi := by dsimp [θ]; ring
    rw [harg, Real.cos_pi]
    ring
  have hcont : Continuous dReal := by
    unfold dReal
    fun_prop
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  obtain ⟨m, k, hmN, hdist⟩ := exists_nat_close_to_theta N θ η hη
  refine ⟨m, hmN, ?_⟩
  have hdk : dReal ((m : ℝ) + (k : ℝ) * (2 * Real.pi)) = d m := by
    rw [dReal_periodic, dReal_nat]
  have hlt := hball (by simpa [Real.dist_eq] using hdist)
  rw [Real.dist_eq, hdk, hθ_val] at hlt
  linarith [(abs_lt.mp hlt).2]

private lemma a_step (n : ℕ) : a n < a (n + 1) ∧ d (a (n + 1)) < d (a n) := by
  have hgt : 0 < d (a n) - (-2 * Real.sqrt (1 - Real.cos 1)) := sub_pos.mpr (d_gt_limit (a n))
  obtain ⟨m, hm1, hm2⟩ := exists_d_lt (a n) _ hgt
  have hne : {m : ℕ | a n < m ∧ d m < d (a n)}.Nonempty := ⟨m, hm1, by linarith⟩
  exact Nat.sInf_mem hne

private lemma a_strictMono : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (a_step n).1

private lemma d_a_strictAnti : StrictMono (fun n => -d (a n)) :=
  strictMono_nat_of_lt_succ fun n => neg_lt_neg (a_step n).2

theorem OMA.solution : type_of% @OMA.S_oeis_a299640.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm0, hdm⟩ := exists_d_lt (a 0) ε hε
  have hreach : ∃ N : ℕ, d (a N) < -2 * Real.sqrt (1 - Real.cos 1) + ε := by
    by_contra hnone
    push Not at hnone
    have hgt : ∀ n : ℕ, d m < d (a n) := fun n => lt_of_lt_of_le hdm (hnone n)
    have hlt_m : ∀ n : ℕ, a n < m := by
      intro n
      induction n with
      | zero => exact hm0
      | succ n ih =>
        have hmem : m ∈ {k : ℕ | a n < k ∧ d k < d (a n)} := ⟨ih, hgt n⟩
        have hle : a (n + 1) ≤ m := Nat.sInf_le hmem
        have hne : a (n + 1) ≠ m := fun heq => (hgt (n + 1)).ne' (heq ▸ rfl)
        exact lt_of_le_of_ne hle hne
    have hge_n : ∀ n : ℕ, n ≤ a n := fun n => a_strictMono.id_le n
    exact absurd (lt_of_le_of_lt (hge_n m) (hlt_m m)) (lt_irrefl m)
  obtain ⟨N, hN⟩ := hreach
  refine ⟨N, fun n hn => ?_⟩
  have hle : d (a n) ≤ d (a N) := by
    have := d_a_strictAnti.monotone hn
    linarith
  have hge : -2 * Real.sqrt (1 - Real.cos 1) ≤ d (a n) := d_ge_limit (a n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
