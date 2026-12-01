import OMAStatements.S_mo_288103
open scoped RealInnerProductSpace
open Real

namespace OMA.X_mo_288103

abbrev E : Type := EuclideanSpace ℝ (Fin (3 + 1))

noncomputable def Rl (a b : ℝ) : E →ₗ[ℝ] E where
  toFun x := WithLp.toLp 2 ![cos a * x 0 - sin a * x 1, sin a * x 0 + cos a * x 1,
    cos b * x 2 - sin b * x 3, sin b * x 2 + cos b * x 3]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

lemma Rl_apply (a b : ℝ) (x : E) : Rl a b x = WithLp.toLp 2 ![cos a * x 0 - sin a * x 1,
    sin a * x 0 + cos a * x 1, cos b * x 2 - sin b * x 3, sin b * x 2 + cos b * x 3] := rfl

lemma Rl_comp (a b c d : ℝ) (x : E) : Rl a b (Rl c d x) = Rl (a + c) (b + d) x := by
  ext i; fin_cases i <;> simp [Rl_apply, cos_add, sin_add] <;> ring

lemma Rl_zero (x : E) : Rl 0 0 x = x := by
  ext i; fin_cases i <;> simp [Rl_apply]

lemma inner_E (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

noncomputable def Rle (a b : ℝ) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinear (Rl a b) (Rl (-a) (-b))
    (by ext1 x; simp [Rl_comp, Rl_zero]) (by ext1 x; simp [Rl_comp, Rl_zero])

noncomputable def Ri (a b : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (Rle a b).isometryOfInner (fun x y => by
    show ⟪Rl a b x, Rl a b y⟫ = ⟪x, y⟫
    rw [inner_E, inner_E]
    simp [Rl_apply]
    linear_combination (x 0 * y 0 + x 1 * y 1) * sin_sq_add_cos_sq a +
      (x 2 * y 2 + x 3 * y 3) * sin_sq_add_cos_sq b)

lemma Ri_apply (a b : ℝ) (x : E) : Ri a b x = Rl a b x := rfl

noncomputable def g (k : ℤ) : E ≃ₗᵢ[ℝ] E := Ri ((k : ℝ) * π / 4) (3 * (k : ℝ) * π / 4)

lemma g_mul (k l : ℤ) : g k * g l = g (k + l) := by
  ext1 x
  show Rl _ _ (Rl _ _ x) = Rl _ _ x
  rw [Rl_comp]
  congr 1 <;> push_cast <;> ring

lemma g_zero : g 0 = 1 := by
  ext1 x
  show Rl _ _ x = x
  simpa using Rl_zero x

lemma g_eight (j : ℤ) : g (8 * j) = 1 := by
  ext1 x
  show Rl _ _ x = x
  have ha : ((8 * j : ℤ) : ℝ) * π / 4 = ((2 * j : ℤ) : ℝ) * π := by push_cast; ring
  have hb : 3 * ((8 * j : ℤ) : ℝ) * π / 4 = ((6 * j : ℤ) : ℝ) * π := by push_cast; ring
  have hca : cos (((8 * j : ℤ) : ℝ) * π / 4) = 1 := by
    rw [show ((8 * j : ℤ) : ℝ) * π / 4 = (j : ℝ) * (2 * π) by push_cast; ring]
    exact cos_int_mul_two_pi j
  have hcb : cos (3 * ((8 * j : ℤ) : ℝ) * π / 4) = 1 := by
    rw [show 3 * ((8 * j : ℤ) : ℝ) * π / 4 = ((3 * j : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    exact cos_int_mul_two_pi _
  have hsa : sin (((8 * j : ℤ) : ℝ) * π / 4) = 0 := by rw [ha]; exact sin_int_mul_pi _
  have hsb : sin (3 * ((8 * j : ℤ) : ℝ) * π / 4) = 0 := by rw [hb]; exact sin_int_mul_pi _
  generalize ((8 * j : ℤ) : ℝ) = t at hca hcb hsa hsb
  ext i; fin_cases i <;> simp [Rl_apply, hca, hcb, hsa, hsb]

lemma g_apply_comp (k : ℤ) (x : E) (i : Fin 4) : (g k x) i =
    (![cos ((k : ℝ) * π / 4) * x 0 - sin ((k : ℝ) * π / 4) * x 1,
      sin ((k : ℝ) * π / 4) * x 0 + cos ((k : ℝ) * π / 4) * x 1,
      cos (3 * (k : ℝ) * π / 4) * x 2 - sin (3 * (k : ℝ) * π / 4) * x 3,
      sin (3 * (k : ℝ) * π / 4) * x 2 + cos (3 * (k : ℝ) * π / 4) * x 3] : Fin 4 → ℝ) i := rfl

def Γ : Subgroup (E ≃ₗᵢ[ℝ] E) where
  carrier := {h | ∃ k : ℤ, h = g k}
  one_mem' := ⟨0, g_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, g_mul k l⟩
  inv_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [g_mul, add_neg_cancel, g_zero]

lemma fixed (k : ℤ) (x : E) (hx : ‖x‖ = 1) (h : g k x = x) : g k = 1 := by
  have e0 := congrArg (fun v : E => v 0) h
  have e1 := congrArg (fun v : E => v 1) h
  have e2 := congrArg (fun v : E => v 2) h
  have e3 := congrArg (fun v : E => v 3) h
  simp only [g_apply_comp] at e0 e1 e2 e3
  simp at e0 e1 e2 e3
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq x
    rw [inner_E, hx] at this
    nlinarith [this]
  set a := (k : ℝ) * π / 4 with ha
  set b := 3 * (k : ℝ) * π / 4 with hb
  have ka : (1 - cos a) * (x 0 ^ 2 + x 1 ^ 2) = 0 := by
    linear_combination (-(x 0)) * e0 + (-(x 1)) * e1
  have kb : (1 - cos b) * (x 2 ^ 2 + x 3 ^ 2) = 0 := by
    linear_combination (-(x 2)) * e2 + (-(x 3)) * e3
  have h8 : (8 : ℤ) ∣ k := by
    by_cases h01 : x 0 ^ 2 + x 1 ^ 2 = 0
    · have h23 : x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by intro h23; linarith
      have : cos b = 1 := by
        have := (mul_eq_zero.mp kb).resolve_right h23; linarith
      obtain ⟨n, hn⟩ := (cos_eq_one_iff b).mp this
      have : (3 * k : ℝ) = 8 * n := by
        have hpi := pi_pos
        rw [hb] at hn
        field_simp at hn
        nlinarith [hn]
      have : 3 * k = 8 * n := by exact_mod_cast this
      omega
    · have : cos a = 1 := by
        have := (mul_eq_zero.mp ka).resolve_right h01; linarith
      obtain ⟨n, hn⟩ := (cos_eq_one_iff a).mp this
      have : (k : ℝ) = 8 * n := by
        have hpi := pi_pos
        rw [ha] at hn
        field_simp at hn
        nlinarith [hn]
      have : k = 8 * n := by exact_mod_cast this
      omega
  obtain ⟨j, rfl⟩ := h8
  exact g_eight j


lemma mem_Γ {h : E ≃ₗᵢ[ℝ] E} (hh : h ∈ Γ) : ∃ k : ℤ, h = g k := hh

lemma g_mem (k : ℤ) : g k ∈ Γ := ⟨k, rfl⟩

lemma cos3 (a : ℝ) : cos a + cos (3 * a) = 2 * cos (2 * a) * cos a := by
  rw [cos_three_mul, cos_two_mul]; ring

lemma key_sign (k : ℤ) (hk : g k ≠ 1) :
    cos ((k : ℝ) * π / 4) + cos (3 * (k : ℝ) * π / 4) ≤ 0 := by
  have e : 3 * (k : ℝ) * π / 4 = 3 * ((k : ℝ) * π / 4) := by ring
  rw [e, cos3]
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases Int.even_or_odd m with ⟨i, hi⟩ | ⟨i, hi⟩
    · rcases Int.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso; apply hk
        have : k = 8 * t := by omega
        rw [this]; exact g_eight t
      · have h1 : cos ((k : ℝ) * π / 4) = -1 := by
          have : (k : ℝ) * π / 4 = π + (t : ℝ) * (2 * π) := by
            have : k = 8 * t + 4 := by omega
            rw [this]; push_cast; ring
          rw [this, cos_add_int_mul_two_pi, cos_pi]
        have h2 : cos (2 * ((k : ℝ) * π / 4)) = 1 := by
          have : 2 * ((k : ℝ) * π / 4) = ((2 * t + 1 : ℤ) : ℝ) * (2 * π) := by
            have : k = 8 * t + 4 := by omega
            rw [this]; push_cast; ring
          rw [this, cos_int_mul_two_pi]
        rw [h1, h2]; norm_num
    · have h0 : cos ((k : ℝ) * π / 4) = 0 := by
        rw [cos_eq_zero_iff]
        refine ⟨i, ?_⟩
        have : k = 4 * i + 2 := by omega
        rw [this]; push_cast; ring
      rw [h0]; simp
  · have h0 : cos (2 * ((k : ℝ) * π / 4)) = 0 := by
      rw [cos_eq_zero_iff]
      refine ⟨m, ?_⟩
      rw [hm]; push_cast; ring
    rw [h0]; simp

noncomputable def p0 : E := WithLp.toLp 2 ![1, 0, 0, 0]
noncomputable def q0 : E := WithLp.toLp 2 ![√2 / 2, 0, √2 / 2, 0]

lemma inner_p0p0 : ⟪p0, p0⟫ = 1 := by
  rw [inner_E]; simp [p0]

lemma norm_p0 : ‖p0‖ = 1 := by
  have h := real_inner_self_eq_norm_sq p0
  rw [inner_p0p0] at h
  nlinarith [norm_nonneg p0]

lemma inner_q0q0 : ⟪q0, q0⟫ = 1 := by
  rw [inner_E]; simp [q0]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [h2]

lemma norm_q0 : ‖q0‖ = 1 := by
  have h := real_inner_self_eq_norm_sq q0
  rw [inner_q0q0] at h
  nlinarith [norm_nonneg q0]

lemma inner_p0 (k : ℤ) : ⟪p0, g k p0⟫ = cos ((k : ℝ) * π / 4) := by
  rw [inner_E]; simp [g_apply_comp, p0]

lemma inner_q0 (k : ℤ) : ⟪q0, g k q0⟫ =
    (cos ((k : ℝ) * π / 4) + cos (3 * (k : ℝ) * π / 4)) / 2 := by
  rw [inner_E]; simp [g_apply_comp, q0]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (cos ((k : ℝ) * π / 4) / 4 + cos (3 * (k : ℝ) * π / 4) / 4) * h2

lemma g_one_ne : g 1 ≠ 1 := by
  intro h
  have := inner_p0 1
  rw [h] at this
  simp only [LinearIsometryEquiv.coe_one, id, Int.cast_one, one_mul, inner_p0p0,
    cos_pi_div_four] at this
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [this]


lemma half_pi_le_arccos {x : ℝ} (hx : x ≤ 0) : π / 2 ≤ arccos x := by
  rw [arccos_eq_pi_div_two_sub_arcsin]
  have := arcsin_nonpos.mpr hx
  linarith

lemma Γ_finite : (Γ : Set (E ≃ₗᵢ[ℝ] E)).Finite := by
  apply (Set.finite_range (fun r : Fin 8 => g (r : ℕ))).subset
  rintro h ⟨k, rfl⟩
  refine ⟨⟨(k % 8).toNat, by omega⟩, ?_⟩
  show g (((k % 8).toNat : ℕ) : ℤ) = g k
  rw [Int.toNat_of_nonneg (by omega)]
  conv_rhs => rw [← Int.emod_add_mul_ediv k 8]
  rw [← g_mul, g_eight, mul_one]

end OMA.X_mo_288103

open Real OMA.X_mo_288103 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288103.main) := by
  intro h
  have hne : Γ ≠ ⊥ := by
    intro hb
    have := g_mem 1
    rw [hb, Subgroup.mem_bot] at this
    exact g_one_ne this
  have hfree : ∀ g' ∈ Γ, ∀ p ∈ Metric.sphere (0 : E) 1, g' p = p → g' = 1 := by
    rintro _ ⟨k, rfl⟩ p hp hfix
    exact fixed k p (mem_sphere_zero_iff_norm.mp hp) hfix
  have key := h 3 (by norm_num) Γ hne Γ_finite hfree p0 (mem_sphere_zero_iff_norm.mpr norm_p0)
    q0 (mem_sphere_zero_iff_norm.mpr norm_q0)
  unfold OMA.S_mo_288103.r at key
  have hp : sInf {d : ℝ | ∃ g' ∈ Γ, g' ≠ 1 ∧ d = arccos ⟪p0, g' p0⟫} ≤ π / 4 := by
    have hb : BddBelow {d : ℝ | ∃ g' ∈ Γ, g' ≠ 1 ∧ d = arccos ⟪p0, g' p0⟫} :=
      ⟨0, by rintro d ⟨_, _, _, rfl⟩; exact arccos_nonneg _⟩
    refine (csInf_le hb ⟨g 1, g_mem 1, g_one_ne, rfl⟩).trans (le_of_eq ?_)
    rw [inner_p0]
    simp only [Int.cast_one, one_mul]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have hq : π / 2 ≤ sInf {d : ℝ | ∃ g' ∈ Γ, g' ≠ 1 ∧ d = arccos ⟪q0, g' q0⟫} := by
    refine le_csInf ⟨_, g 1, g_mem 1, g_one_ne, rfl⟩ ?_
    rintro d ⟨_, ⟨k, rfl⟩, hk, rfl⟩
    rw [inner_q0]
    apply half_pi_le_arccos
    have := key_sign k hk
    linarith
  have := pi_pos
  rw [key] at hp
  linarith
