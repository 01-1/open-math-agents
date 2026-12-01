import OMAStatements.S_mo_401148

namespace OMA.X_mo_401148

open Real

theorem glue (F G F' G' : ℝ → ℝ) (c : ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hG : ∀ x, HasDerivAt G (G' x) x) (h0 : F c = G c) (h1 : F' c = G' c) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ c then F y else G y) (if x ≤ c then F' x else G' x) x := by
  rcases lt_trichotomy x c with h | h | h
  · rw [if_pos h.le]
    apply (hF x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    show (if y ≤ c then F y else G y) = F y
    rw [if_pos (Set.mem_Iio.1 hy).le]
  · subst h
    rw [if_pos le_rfl]
    have h2 : HasDerivWithinAt (fun y => if y ≤ x then F y else G y) (F' x) (Set.Iic x) x :=
      (hF x).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have h3 : HasDerivWithinAt (fun y => if y ≤ x then F y else G y) (F' x) (Set.Ici x) x := by
      rw [h1]
      refine (hG x).hasDerivWithinAt.congr (fun y hy => ?_) (by simp [h0])
      show (if y ≤ x then F y else G y) = G y
      split_ifs with hh
      · have : y = x := le_antisymm hh hy
        subst this; exact h0
      · rfl
    have := h2.union h3
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  · rw [if_neg (not_le.2 h)]
    apply (hG x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    show (if y ≤ c then F y else G y) = G y
    rw [if_neg (not_le.2 (Set.mem_Ioi.1 hy))]

theorem sinsq (k a b : ℝ) (hk : k ≠ 0) (s : ℝ) :
    (∫ x in a..b, sin (k * (x - s)) ^ 2) =
      (b / 2 - sin (2 * k * (b - s)) / (4 * k)) - (a / 2 - sin (2 * k * (a - s)) / (4 * k)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have := ((((hasDerivAt_id x).sub_const s).const_mul (2 * k)).sin.div_const (4 * k))
    have h2 := (hasDerivAt_id x).div_const 2
    refine (h2.sub this).congr_deriv ?_
    simp only [id]
    have : cos (2 * k * (x - s)) = 1 - 2 * sin (k * (x - s)) ^ 2 := by
      rw [show 2 * k * (x - s) = 2 * (k * (x - s)) by ring, cos_two_mul, cos_sq']; ring
    rw [this]
    field_simp
    ring
  · exact (by fun_prop : Continuous fun x => sin (k * (x - s)) ^ 2).intervalIntegrable _ _

theorem xsin (k a b : ℝ) (hk : k ≠ 0) (s : ℝ) :
    (∫ x in a..b, x * sin (k * (x - s))) =
      (-b * cos (k * (b - s)) / k + sin (k * (b - s)) / k ^ 2) -
        (-a * cos (k * (a - s)) / k + sin (k * (a - s)) / k ^ 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hc := (((hasDerivAt_id x).sub_const s).const_mul k).cos
    have hs := (((hasDerivAt_id x).sub_const s).const_mul k).sin
    have := (((hasDerivAt_id x).neg.mul hc).div_const k).add (hs.div_const (k ^ 2))
    refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    field_simp
    ring
  · exact (by fun_prop : Continuous fun x => x * sin (k * (x - s))).intervalIntegrable _ _

end OMA.X_mo_401148

open OMA.X_mo_401148 Real in
theorem OMA.solution : type_of% @OMA.S_mo_401148.main := by
  rintro ⟨C, hC⟩
  set j : ℕ := ⌈|C|⌉₊ + 1 with hj
  have hj1 : (1 : ℝ) ≤ j := by
    have : 1 ≤ j := by omega
    exact_mod_cast this
  have hjC : |C| ≤ (j : ℝ) := by
    have := Nat.le_ceil |C|
    have : ((⌈|C|⌉₊ : ℕ) : ℝ) ≤ j := by exact_mod_cast (show ⌈|C|⌉₊ ≤ j by omega)
    linarith
  have hpi := pi_pos
  set ω : ℝ := (4 * j + 1) * π with hω
  have hωpos : 0 < ω := by positivity
  have hω2 : 2 * π ≤ ω := by rw [hω]; nlinarith
  set lam : ℝ := 2 / (4 * π ^ 2 + ω ^ 2) with hlam
  have hlampos : 0 < lam := by positivity
  set A : ℝ := sqrt (1 + ω ^ 2 / (4 * π ^ 2)) with hA
  have hA2 : A ^ 2 = 1 + ω ^ 2 / (4 * π ^ 2) := by
    rw [hA, sq_sqrt (by positivity)]
  have hApos : 0 < A := by positivity
  set B : ℝ := -(2 * π * A / ω) with hB
  have hBω : B * ω = -(2 * π * A) := by rw [hB]; field_simp
  -- trig values
  have sω2 : sin (ω * (1 - 1 / 2)) = 1 := by
    rw [show ω * (1 - 1 / 2) = π / 2 + (j : ℕ) * (2 * π) by rw [hω]; ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two]
  have cω2 : cos (ω * (1 - 1 / 2)) = 0 := by
    rw [show ω * (1 - 1 / 2) = π / 2 + (j : ℕ) * (2 * π) by rw [hω]; ring,
      cos_add_nat_mul_two_pi, cos_pi_div_two]
  have sω : sin (2 * ω * (1 - 1 / 2)) = 0 := by
    rw [show 2 * ω * (1 - 1 / 2) = π + ((2 * j : ℕ) : ℝ) * (2 * π) by push_cast; rw [hω]; ring,
      sin_add_nat_mul_two_pi, sin_pi]
  -- the functions
  let F1 : ℝ → ℝ := fun x => A * sin (2 * π * (x - 0))
  let F2 : ℝ → ℝ := fun x => B * sin (ω * (x - 1 / 2))
  let F1' : ℝ → ℝ := fun x => 2 * π * A * cos (2 * π * (x - 0))
  let F2' : ℝ → ℝ := fun x => B * ω * cos (ω * (x - 1 / 2))
  let F1'' : ℝ → ℝ := fun x => -(4 * π ^ 2 * A * sin (2 * π * (x - 0)))
  let F2'' : ℝ → ℝ := fun x => -(B * ω ^ 2 * sin (ω * (x - 1 / 2)))
  let f : ℝ → ℝ := fun y => if y ≤ 1 / 2 then F1 y else F2 y
  let f' : ℝ → ℝ := fun y => if y ≤ 1 / 2 then F1' y else F2' y
  let f'' : ℝ → ℝ := fun y => if y ≤ 1 / 2 then F1'' y else F2'' y
  let q : ℝ → ℝ := fun y => if y ≤ 1 / 2 then 4 * π ^ 2 * lam else ω ^ 2 * lam
  have dF1 : ∀ x, HasDerivAt F1 (F1' x) x := by
    intro x
    refine ((((hasDerivAt_id x).sub_const 0).const_mul (2 * π)).sin.const_mul A).congr_deriv ?_
    simp [F1']; ring
  have dF2 : ∀ x, HasDerivAt F2 (F2' x) x := by
    intro x
    refine ((((hasDerivAt_id x).sub_const (1 / 2)).const_mul ω).sin.const_mul B).congr_deriv ?_
    simp [F2']; ring
  have dF1' : ∀ x, HasDerivAt F1' (F1'' x) x := by
    intro x
    refine ((((hasDerivAt_id x).sub_const 0).const_mul (2 * π)).cos.const_mul (2 * π * A)).congr_deriv ?_
    simp [F1'']; ring
  have dF2' : ∀ x, HasDerivAt F2' (F2'' x) x := by
    intro x
    refine ((((hasDerivAt_id x).sub_const (1 / 2)).const_mul ω).cos.const_mul (B * ω)).congr_deriv ?_
    simp [F2'']; ring
  have s1 : sin (2 * π * (1 / 2 - 0)) = 0 := by
    rw [show 2 * π * (1 / 2 - 0) = π by ring, sin_pi]
  have c1 : cos (2 * π * (1 / 2 - 0)) = -1 := by
    rw [show 2 * π * (1 / 2 - 0) = π by ring, cos_pi]
  have e0 : F1 (1 / 2) = F2 (1 / 2) := by
    simp only [F1, F2]; rw [s1]; simp
  have e1 : F1' (1 / 2) = F2' (1 / 2) := by
    simp only [F1', F2']; rw [c1]; simp; linarith [hBω]
  have e2 : F1'' (1 / 2) = F2'' (1 / 2) := by
    simp only [F1'', F2'']; rw [s1]; simp
  have df : ∀ x, HasDerivAt f (f' x) x := fun x =>
    glue F1 F2 F1' F2' (1 / 2) dF1 dF2 e0 e1 x
  have df' : ∀ x, HasDerivAt f' (f'' x) x := fun x =>
    glue F1' F2' F1'' F2'' (1 / 2) dF1' dF2' e1 e2 x
  have ode : ∀ x, lam * f'' x + q x * f x = 0 := by
    intro x
    simp only [f'', q, f, F1'', F2'', F1, F2]
    split_ifs <;> ring
  have fcont : Continuous f := continuous_iff_continuousAt.2 fun x => (df x).continuousAt
  have f''cont : Continuous f'' := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro x hx; rw [show x = 1 / 2 from hx]; exact e2
  have qmono : Monotone q := by
    intro x y hxy
    simp only [q]
    have : 4 * π ^ 2 * lam ≤ ω ^ 2 * lam := by
      apply mul_le_mul_of_nonneg_right _ hlampos.le; nlinarith
    split_ifs <;> first | exact le_rfl | exact this | linarith
  have hsplit : ∀ g : ℝ → ℝ, Continuous g ∨ Monotone g →
      (∫ x in (0:ℝ)..1, g x) = (∫ x in (0:ℝ)..1 / 2, g x) + ∫ x in (1 / 2 : ℝ)..1, g x := by
    intro g hg
    have hi : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := by
      intro a b
      rcases hg with hg | hg
      · exact hg.intervalIntegrable a b
      · exact hg.intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2)) (hi (1/2) 1)).symm
  have piece : ∀ (g h : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ x, a < x → x ≤ b → g x = h x) →
      (∫ x in a..b, g x) = ∫ x in a..b, h x := by
    intro g h a b hab hgh
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le hab] at hx
    exact hgh x hx.1 hx.2
  have I0 : ∀ x, x * f x * q x = -lam * (x * f'' x) := by
    intro x; have := ode x; linear_combination x * this
  have Isq : ∀ x, f x ^ 2 * q x = -lam * (f x * f'' x) := by
    intro x; have := ode x; linear_combination (f x) * this
  have key := hC q f f' f'' lam
    (by intro x _; simp only [q]; split_ifs <;> positivity)
    (qmono.intervalIntegrable)
    (by
      rw [hsplit q (Or.inr qmono),
        piece q (fun _ => 4 * π ^ 2 * lam) 0 (1/2) (by norm_num) (fun x _ hx => by simp only [q, if_pos hx]),
        piece q (fun _ => ω ^ 2 * lam) (1/2) 1 (by norm_num)
          (fun x hx _ => by simp only [q, if_neg (not_le.2 hx)])]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      rw [hlam]; field_simp; ring)
    hlampos
    (fun x _ => (df x).hasDerivWithinAt)
    (fun x _ => (df' x).hasDerivWithinAt)
    (fun x _ => ode x)
    (by simp [f, F1])
    (by
      simp_rw [I0]
      rw [intervalIntegral.integral_const_mul,
        hsplit (fun x => x * f'' x) (Or.inl (continuous_id.mul f''cont)),
        piece _ (fun x => -(4 * π ^ 2 * A) * (x * sin (2 * π * (x - 0)))) 0 (1/2) (by norm_num)
          (fun x _ hx => by simp only [f'', F1'', if_pos hx]; ring),
        piece _ (fun x => -(B * ω ^ 2) * (x * sin (ω * (x - 1 / 2)))) (1/2) 1 (by norm_num)
          (fun x hx _ => by simp only [f'', F2'', if_neg (not_le.2 hx)]; ring),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        xsin _ _ _ (by positivity) _, xsin _ _ _ hωpos.ne' _, sω2, cω2, s1, c1]
      simp only [f, F2, show ¬ (1:ℝ) ≤ 1 / 2 by norm_num, if_false, sω2]
      simp
      rw [hB]
      field_simp
      ring)
    (by
      simp_rw [Isq]
      rw [intervalIntegral.integral_const_mul,
        hsplit (fun x => f x * f'' x) (Or.inl (fcont.mul f''cont)),
        piece _ (fun x => -(4 * π ^ 2 * A ^ 2) * (sin (2 * π * (x - 0)) ^ 2)) 0 (1/2) (by norm_num)
          (fun x _ hx => by simp only [f, f'', F1, F1'', if_pos hx]; ring),
        piece _ (fun x => -(B ^ 2 * ω ^ 2) * (sin (ω * (x - 1 / 2)) ^ 2)) (1/2) 1 (by norm_num)
          (fun x hx _ => by simp only [f, f'', F2, F2'', if_neg (not_le.2 hx)]; ring),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        sinsq _ _ _ (by positivity) _, sinsq _ _ _ hωpos.ne' _, sω]
      have s4 : sin (2 * (2 * π) * (1 / 2 - 0)) = 0 := by
        rw [show 2 * (2 * π) * (1 / 2 - 0) = ((1 : ℕ) : ℝ) * (2 * π) by push_cast; ring]
        rw [show ((1 : ℕ) : ℝ) * (2 * π) = 0 + ((1 : ℕ) : ℝ) * (2 * π) by ring,
          sin_add_nat_mul_two_pi, sin_zero]
      have hB2 : B ^ 2 * ω ^ 2 = 4 * π ^ 2 * A ^ 2 := by
        rw [← mul_pow, hBω]; ring
      rw [s4, hB2]
      simp
      rw [hA2, hlam]
      field_simp
      ring)
  have h14 := key (1 / 4) ⟨by norm_num, by norm_num⟩
  have : f (1 / 4) = A := by
    simp only [f, F1, show (1:ℝ) / 4 ≤ 1 / 2 by norm_num, if_true]
    rw [show 2 * π * (1 / 4 - 0) = π / 2 by ring, sin_pi_div_two, mul_one]
  rw [this, abs_of_pos hApos] at h14
  have hAj : (j : ℝ) < A := by
    rw [← abs_of_pos hApos, ← sqrt_sq_eq_abs, hA2]
    apply lt_sqrt_of_sq_lt
    rw [hω, mul_pow, mul_div_mul_right _ _ (by positivity : π ^ 2 ≠ 0)]
    nlinarith
  linarith [le_abs_self C]
