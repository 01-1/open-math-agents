import OMAStatements.S_mo_315834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  have hs : ∀ x : ℝ, 0 < Real.sqrt (1 + x ^ 2) := fun x => Real.sqrt_pos.mpr (by positivity)
  have hs1 : ∀ x : ℝ, 1 ≤ Real.sqrt (1 + x ^ 2) := fun x => by
    by_contra hlt
    simp only [not_le] at hlt
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1 + x ^ 2 by positivity), Real.sqrt_nonneg (1 + x ^ 2), sq_nonneg x]
  have hsq : ∀ x : ℝ, Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := fun x =>
    Real.sq_sqrt (by positivity)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
    intro x
    have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1)
    have := h.sqrt (by have := hs x; positivity)
    convert this using 1
    field_simp
  have hf : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - Real.cos x + (1/4) * (Real.sqrt (1 + x ^ 2) - 1))
      (Real.sin x + (1/4) * (x / Real.sqrt (1 + x ^ 2))) x := by
    intro x
    have h1 := ((Real.hasDerivAt_cos x).const_sub 1)
    have h2 := (((hd1 x).sub_const 1).const_mul (1/4))
    exact (h1.add h2).congr_deriv (by ring)
  have hdf : deriv (fun x : ℝ => 1 - Real.cos x + (1/4) * (Real.sqrt (1 + x ^ 2) - 1)) =
      fun x => Real.sin x + (1/4) * (x / Real.sqrt (1 + x ^ 2)) := by
    funext x; exact (hf x).deriv
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.sin x + (1/4) * (x / Real.sqrt (1 + x ^ 2)))
      (Real.cos x + (1/4) * (1 / Real.sqrt (1 + x ^ 2) ^ 3)) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 := ((hasDerivAt_id x).div (hd1 x) (hs x).ne').const_mul (1/4)
    have := hs x
    have h3 := hsq x
    refine (h1.add h2).congr_deriv ?_
    simp only [id]
    field_simp
    nlinarith [h3]
  have hdd : deriv (fun x : ℝ => Real.sin x + (1/4) * (x / Real.sqrt (1 + x ^ 2))) =
      fun x => Real.cos x + (1/4) * (1 / Real.sqrt (1 + x ^ 2) ^ 3) := by
    funext x; exact (hg x).deriv
  set f : ℝ → ℝ := fun x : ℝ => 1 - Real.cos x + (1/4) * (Real.sqrt (1 + x ^ 2) - 1) with hfdef
  have hfpos : ∀ x : ℝ, 0 ≤ f x := fun x => by
    have := Real.cos_le_one x; have := hs1 x; simp only [hfdef]; linarith
  have hcont : Continuous f := by simp only [hfdef]; fun_prop
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  -- local minima near m
  have key : ∀ m : ℝ, Real.cos m = 1 → m ^ 2 = 4 * Real.pi ^ 2 →
      ∃ c, |c - m| < Real.pi ∧ IsLocalMin f c := by
    intro m hcm hm2
    obtain ⟨c, hc, hmin⟩ := (isCompact_Icc (a := m - Real.pi) (b := m + Real.pi)).exists_isMinOn
      ⟨m, by constructor <;> linarith⟩ hcont.continuousOn
    have hfm : f m < 2 := by
      simp only [hfdef]
      rw [hcm, hm2]
      have : Real.sqrt (1 + 4 * Real.pi ^ 2) < 9 := by
        rw [show (9:ℝ) = Real.sqrt 81 by
          rw [show (81:ℝ) = 9 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
        apply Real.sqrt_lt_sqrt (by positivity)
        nlinarith
      linarith
    have hl : 2 ≤ f (m - Real.pi) := by
      simp only [hfdef]
      rw [Real.cos_sub_pi, hcm]; have := hs1 (m - Real.pi); linarith
    have hr : 2 ≤ f (m + Real.pi) := by
      simp only [hfdef]
      rw [Real.cos_add_pi, hcm]; have := hs1 (m + Real.pi); linarith
    have hcm' : f c ≤ f m := hmin (show m ∈ Set.Icc (m - Real.pi) (m + Real.pi) from
      ⟨by linarith, by linarith⟩)
    have hc1 : m - Real.pi < c := by
      rcases hc.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hcm'; linarith
    have hc2 : c < m + Real.pi := by
      rcases hc.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hcm'; linarith
    refine ⟨c, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
    exact hmin.isLocalMin (Icc_mem_nhds hc1 hc2)
  obtain ⟨c1, hc1, hl1⟩ := key (2 * Real.pi) (by simp) (by ring)
  obtain ⟨c2, hc2, hl2⟩ := key (-(2 * Real.pi)) (by simp) (by ring)
  have hc1' := abs_lt.mp hc1
  have hc2' := abs_lt.mp hc2
  refine ⟨f, fun x => (hf x).differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdf]; exact fun x => (hg x).differentiableAt
  · intro hconv
    have h := hconv.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2 * Real.pi))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have e1 : f 0 = 0 := by simp [hfdef]
    have e2 : f (2 * Real.pi) < 2 := by
      simp only [hfdef]
      rw [Real.cos_two_pi]
      have : Real.sqrt (1 + (2 * Real.pi) ^ 2) < 9 := by
        rw [show (9:ℝ) = Real.sqrt 81 by
          rw [show (81:ℝ) = 9 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
        apply Real.sqrt_lt_sqrt (by positivity)
        nlinarith
      linarith
    have e3 : f Real.pi ≥ 2 := by
      simp only [hfdef]
      rw [Real.cos_pi]; have := hs1 Real.pi; linarith
    simp only [smul_eq_mul] at h
    have : (1/2 : ℝ) * 0 + 1/2 * (2 * Real.pi) = Real.pi := by ring
    rw [this] at h
    linarith
  · intro x hx
    have e1 : f 0 = 0 := by simp [hfdef]
    have : 0 < f x := by
      simp only [hfdef]
      have h1 := Real.cos_le_one x
      have h2 : 1 < Real.sqrt (1 + x ^ 2) := by
        by_contra hlt
        simp only [not_lt] at hlt
        nlinarith [hsq x, hs x, sq_pos_of_ne_zero hx]
      linarith
    linarith
  · refine ⟨c1, c2, ?_, ?_, ?_, hl1, hl2⟩
    · intro h; subst h; linarith [Real.pi_pos]
    · intro h; subst h; linarith [Real.pi_pos]
    · intro h; subst h; linarith [Real.pi_pos]
  · refine ⟨2, fun x => ?_⟩
    rw [hdf]
    have h1 := Real.abs_sin_le_one x
    have h2 : |x / Real.sqrt (1 + x ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (hs x), div_le_one (hs x)]
      calc |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    rw [Real.norm_eq_abs]
    calc _ ≤ |Real.sin x| + |(1/4) * (x / Real.sqrt (1 + x ^ 2))| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_mul]; norm_num; linarith
  · refine ⟨2, ?_⟩
    rw [hdf]
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hg x).differentiableAt)
    intro x
    rw [hdd]
    have h1 := Real.abs_cos_le_one x
    have h3 : 1 / Real.sqrt (1 + x ^ 2) ^ 3 ≤ 1 := by
      rw [div_le_one (by have := hs x; positivity)]
      have := hs1 x
      nlinarith [pow_le_pow_left₀ (by norm_num) this 3]
    have h4 : 0 ≤ 1 / Real.sqrt (1 + x ^ 2) ^ 3 := by have := hs x; positivity
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    push_cast
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
