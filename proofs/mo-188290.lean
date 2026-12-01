import OMAStatements.S_mo_188290
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_188290

/-- Complex conjugation preserves the third input polynomial. With the first choice of
the third root, the sum of the two span generators is 2. With its conjugate, their
difference is twice the positive square root of 2. The first span contains no
irrational real number, since a real combination must use equal coefficients. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188290.main) := by
  rintro ⟨solve, _, correct⟩
  let a : ℂ := (Real.sqrt 2 : ℝ)
  let b : ℂ := 1 + a + Complex.I
  let c : ℂ := 1 - a - Complex.I
  let c' : ℂ := 1 - a + Complex.I
  have a_sq : a ^ 2 = 2 := by
    dsimp [a]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have int_one : IsIntegral ℚ (1 : ℂ) := isIntegral_one
  have int_two : IsIntegral ℚ (2 : ℂ) := by
    simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 2))
  have int_neg_one : IsIntegral ℚ (-1 : ℂ) := int_one.neg
  have int_a : IsIntegral ℚ a :=
    IsIntegral.of_pow (n := 2) (by decide) (a_sq ▸ int_two)
  have int_i : IsIntegral ℚ Complex.I :=
    IsIntegral.of_pow (n := 2) (by decide) (Complex.I_sq ▸ int_neg_one)
  have int_b : IsIntegral ℚ b := (int_one.add int_a).add int_i
  have int_c : IsIntegral ℚ c := (int_one.sub int_a).sub int_i
  have int_c' : IsIntegral ℚ c' := (int_one.sub int_a).add int_i
  have same_poly : minpoly ℚ c' = minpoly ℚ c := by
    have conj_c : (Complex.conjAe.restrictScalars ℚ) c = c' := by
      change starRingEnd ℂ c = c'
      simp [c, c', a, sub_eq_add_neg]
    rw [← conj_c, minpoly.algEquiv_eq]
  let m := (minpoly ℚ a).natDegree + (minpoly ℚ b).natDegree + (minpoly ℚ c).natDegree + 1
  have deg_a : (minpoly ℚ a).natDegree < m := by dsimp [m]; omega
  have deg_b : (minpoly ℚ b).natDegree < m := by dsimp [m]; omega
  have deg_c : (minpoly ℚ c).natDegree < m := by dsimp [m]; omega
  have deg_c' : (minpoly ℚ c').natDegree < m := by rwa [same_poly]
  have ha : HasDegreeBound m a := ⟨int_a, deg_a⟩
  have hb : HasDegreeBound m b := ⟨int_b, deg_b⟩
  have hc : HasDegreeBound m c := ⟨int_c, deg_c⟩
  have hc' : HasDegreeBound m c' := ⟨int_c', deg_c'⟩
  have same_input : inputOf m ha hb hc' = inputOf m ha hb hc := by
    apply Subtype.ext
    change (m, minpoly ℚ a, minpoly ℚ b, minpoly ℚ c') =
      (m, minpoly ℚ a, minpoly ℚ b, minpoly ℚ c)
    rw [same_poly]
  have hit := (correct m a b c' ha hb hc' 1).mpr
    ⟨by decide, 1 / 2, -(1 / 2), by
      simp only [b, c', pow_one]
      push_cast
      ring⟩
  rw [same_input] at hit
  obtain ⟨_, r, s, rel⟩ := (correct m a b c ha hb hc 1).mp hit
  have im_eq := congrArg Complex.im rel
  simp [a, b, c, Complex.add_im, Complex.sub_im, Complex.mul_im] at im_eq
  have coeff_eq : (r : ℝ) = s := by linarith
  have re_eq := congrArg Complex.re rel
  simp [a, b, c, Complex.add_re, Complex.sub_re, Complex.mul_re] at re_eq
  rw [← coeff_eq] at re_eq
  apply irrational_sqrt_two
  refine ⟨2 * r, ?_⟩
  push_cast
  linarith
