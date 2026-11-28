import OMAStatements.S_mo_251630

namespace OMA.P251630

open Matrix OMA.S_mo_251630

abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℝ

abbrev V3 : Type := Fin 3 → ℝ

/-- The quadratic form of a matrix. -/
def r (A : M3) (z : V3) : ℝ := z ⬝ᵥ (A *ᵥ z)

/-- The rank one symmetric matrix `v vᵀ` as an element of `Sym3`. -/
def P (v : V3) : Sym3 := ⟨vecMulVec v v, by
  show (vecMulVec v v).IsSymm
  ext i j
  simp [vecMulVec_apply, mul_comm]⟩

lemma P_coe (v : V3) : ((P v : Sym3) : M3) = vecMulVec v v := rfl

lemma herm_of_symm {A : M3} (h : A.IsSymm) : A.IsHermitian := by
  show Aᴴ = A
  rw [conjTranspose_eq_transpose_of_trivial]
  exact h

lemma psd_of (A : Sym3) (h : ∀ z, 0 ≤ r (A : M3) z) : (A : M3).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_symm A.2) (fun z => by
    rw [star_trivial]
    exact h z)

lemma r_nonneg {A : M3} (h : A.PosSemidef) (z : V3) : 0 ≤ r A z := by
  have h1 := h.dotProduct_mulVec_nonneg z
  rw [star_trivial] at h1
  exact h1

lemma r_lin (A : M3) (c : ℝ) (v z : V3) :
    r (vecMulVec v v + c • A) z = (v ⬝ᵥ z) ^ 2 + c * r A z := by
  simp [r, dotProduct, mulVec, vecMulVec_apply, Fin.sum_univ_three]
  ring

lemma r_smul (A : M3) (c : ℝ) (z : V3) : r A (c • z) = c ^ 2 * r A z := by
  simp [r, dotProduct, mulVec, Fin.sum_univ_three]
  ring

lemma r_neg (A : M3) (z : V3) : r (-A) z = - r A z := by
  simp [r, dotProduct, mulVec, Fin.sum_univ_three]
  ring

lemma r_P (v z : V3) : r (vecMulVec v v) z = (v ⬝ᵥ z) ^ 2 := by
  simp [r, dotProduct, mulVec, vecMulVec_apply, Fin.sum_univ_three]
  ring

lemma P_psd (v : V3) : ((P v : Sym3) : M3).PosSemidef := by
  apply psd_of
  intro z
  rw [P_coe, r_P]
  positivity

/-- If `R` has both signs on the orthogonal complement of `v` then `S` fixes `v vᵀ`. -/
lemma fix_of_U (S : Sym3 →ₗ[ℝ] Sym3) (hS : S ∘ₗ S = S)
    (hpos : ∀ A : Sym3, (A : M3).PosSemidef → (S A : M3).PosSemidef)
    (R : Sym3) (hR : ∀ B : Sym3, S B = 0 → ∃ c : ℝ, c • R = B)
    (v x y : V3) (hxp : 0 < r (R : M3) x) (hyn : r (R : M3) y < 0)
    (hx : v ⬝ᵥ x = 0) (hy : v ⬝ᵥ y = 0) : S (P v) = P v := by
  have hSS : S (S (P v)) = S (P v) := by
    have h := congrArg (fun T : Sym3 →ₗ[ℝ] Sym3 => T (P v)) hS
    exact h
  have hk : S (S (P v) - P v) = 0 := by
    rw [map_sub, hSS, sub_self]
  obtain ⟨c, hc⟩ := hR _ hk
  have hSP : (S (P v) : M3) = vecMulVec v v + c • (R : M3) := by
    have h := congrArg (fun B : Sym3 => (B : M3)) hc
    simp only [Submodule.coe_smul, Submodule.coe_sub, P_coe] at h
    rw [h]
    abel
  have hpsd := hpos (P v) (P_psd v)
  have e1 := r_nonneg hpsd x
  have e2 := r_nonneg hpsd y
  rw [hSP, r_lin, hx, zero_pow two_ne_zero, zero_add] at e1
  rw [hSP, r_lin, hy, zero_pow two_ne_zero, zero_add] at e2
  have h1 : 0 ≤ c := by
    by_contra h
    rw [not_le] at h
    have h3 := mul_neg_of_neg_of_pos h hxp
    linarith
  have h2 : c ≤ 0 := by
    by_contra h
    rw [not_le] at h
    have h3 := mul_neg_of_pos_of_neg h hyn
    linarith
  have hc0 : c = 0 := le_antisymm h2 h1
  rw [hc0, zero_smul] at hc
  exact sub_eq_zero.mp hc.symm

/-- The projection (scaled) of `w` to the orthogonal complement of `v0 + δ h`. -/
def W (v0 h w : V3) (δ : ℝ) : V3 :=
  ((v0 + δ • h) ⬝ᵥ (v0 + δ • h)) • w - ((v0 + δ • h) ⬝ᵥ w) • (v0 + δ • h)

lemma W_orth (v0 h w : V3) (δ : ℝ) : (v0 + δ • h) ⬝ᵥ W v0 h w δ = 0 := by
  simp [W, dotProduct, Fin.sum_univ_three]
  ring

lemma W_zero (v0 h w : V3) (hw : v0 ⬝ᵥ w = 0) : W v0 h w 0 = (v0 ⬝ᵥ v0) • w := by
  simp [W, hw]

lemma cont_W (A : M3) (v0 h w : V3) : Continuous (fun δ : ℝ => r A (W v0 h w δ)) := by
  unfold r W
  fun_prop

lemma ev_pos (A : M3) (v0 h w : V3) (hw : v0 ⬝ᵥ w = 0) (hv0 : 0 < v0 ⬝ᵥ v0)
    (hp : 0 < r A w) : ∀ᶠ δ : ℝ in nhds 0, 0 < r A (W v0 h w δ) := by
  have h0 : 0 < r A (W v0 h w 0) := by
    rw [W_zero v0 h w hw, r_smul]
    positivity
  exact ((cont_W A v0 h w).tendsto 0).eventually (lt_mem_nhds h0)

lemma ev_neg (A : M3) (v0 h w : V3) (hw : v0 ⬝ᵥ w = 0) (hv0 : 0 < v0 ⬝ᵥ v0)
    (hp : r A w < 0) : ∀ᶠ δ : ℝ in nhds 0, r A (W v0 h w δ) < 0 := by
  have h0 : r A (W v0 h w 0) < 0 := by
    rw [W_zero v0 h w hw, r_smul]
    have h1 : 0 < (v0 ⬝ᵥ v0) ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg h1 hp
  exact ((cont_W A v0 h w).tendsto 0).eventually (gt_mem_nhds h0)

lemma P_sum (v0 h : V3) (δ : ℝ) :
    P (v0 + δ • h) + P (v0 + δ • (-h)) = (2 : ℝ) • P v0 + (2 * δ ^ 2) • P h := by
  apply Subtype.ext
  ext i j
  simp [P_coe, vecMulVec_apply]
  ring

/-- The cross product of two vectors. -/
def cr (x y : V3) : V3 :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

lemma cr_x (x y : V3) : cr x y ⬝ᵥ x = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

lemma cr_y (x y : V3) : cr x y ⬝ᵥ y = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

lemma sq3_a (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 0) : a = 0 := by
  have h2 : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

lemma sq3_b (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 0) : b = 0 := by
  have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

lemma sq3_c (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 0) : c = 0 := by
  have h2 : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

lemma cr_pos (A : M3) (x y : V3) (hxp : 0 < r A x) (hyn : r A y < 0) :
    0 < cr x y ⬝ᵥ cr x y := by
  by_contra hcon
  rw [not_lt] at hcon
  have hsum : cr x y ⬝ᵥ cr x y = (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 2 * y 0 - x 0 * y 2) ^ 2 +
      (x 0 * y 1 - x 1 * y 0) ^ 2 := by
    simp [cr, dotProduct, Fin.sum_univ_three]
    ring
  rw [hsum] at hcon
  have ha : x 1 * y 2 - x 2 * y 1 = 0 := sq3_a _ _ _ hcon
  have hb : x 2 * y 0 - x 0 * y 2 = 0 := sq3_b _ _ _ hcon
  have hc : x 0 * y 1 - x 1 * y 0 = 0 := sq3_c _ _ _ hcon
  have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hxy : x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hvec : (x ⬝ᵥ x) • y = (x ⬝ᵥ y) • x := by
    rw [hxx, hxy]
    funext i
    fin_cases i
    · show (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * y 0 = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * x 0
      linear_combination (-x 1) * hc + (x 2) * hb
    · show (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * y 1 = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * x 1
      linear_combination (x 0) * hc - (x 2) * ha
    · show (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * y 2 = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * x 2
      linear_combination (-x 0) * hb + (x 1) * ha
  have hE : (x ⬝ᵥ x) ^ 2 * r A y = (x ⬝ᵥ y) ^ 2 * r A x := by
    rw [← r_smul, ← r_smul, hvec]
  have hxx0 : x ⬝ᵥ x ≠ 0 := by
    intro h0
    rw [hxx] at h0
    have h0a : x 0 = 0 := sq3_a _ _ _ h0.le
    have h1a : x 1 = 0 := sq3_b _ _ _ h0.le
    have h2a : x 2 = 0 := sq3_c _ _ _ h0.le
    have hr : r A x = 0 := by
      simp [r, dotProduct, mulVec, Fin.sum_univ_three, h0a, h1a, h2a]
    linarith
  have hp1 : 0 < (x ⬝ᵥ x) ^ 2 := by positivity
  have hl : (x ⬝ᵥ x) ^ 2 * r A y < 0 := mul_neg_of_pos_of_neg hp1 hyn
  have hr : 0 ≤ (x ⬝ᵥ y) ^ 2 * r A x := mul_nonneg (sq_nonneg _) hxp.le
  linarith

/-- Every symmetric matrix is a combination of rank one matrices `v vᵀ`. -/
lemma decomp (A : Sym3) :
    A = ((A : M3) 0 0) • P ![1, 0, 0] + ((A : M3) 1 1) • P ![0, 1, 0] +
      ((A : M3) 2 2) • P ![0, 0, 1] +
      ((A : M3) 0 1) • (P ![1, 1, 0] - P ![1, 0, 0] - P ![0, 1, 0]) +
      ((A : M3) 0 2) • (P ![1, 0, 1] - P ![1, 0, 0] - P ![0, 0, 1]) +
      ((A : M3) 1 2) • (P ![0, 1, 1] - P ![0, 1, 0] - P ![0, 0, 1]) := by
  have hs : (A : M3).IsSymm := A.2
  have h01 : (A : M3) 1 0 = (A : M3) 0 1 := hs.apply 0 1
  have h02 : (A : M3) 2 0 = (A : M3) 0 2 := hs.apply 0 2
  have h12 : (A : M3) 2 1 = (A : M3) 1 2 := hs.apply 1 2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_coe, h01, h02, h12]

lemma caseC (S : Sym3 →ₗ[ℝ] Sym3) (hS : S ∘ₗ S = S)
    (hpos : ∀ A : Sym3, (A : M3).PosSemidef → (S A : M3).PosSemidef)
    (R : Sym3) (hSR : S R = 0) (hR0 : R ≠ 0) (hR : ∀ B : Sym3, S B = 0 → ∃ c : ℝ, c • R = B)
    (x y : V3) (hxp : 0 < r (R : M3) x) (hyn : r (R : M3) y < 0) : False := by
  have hv0 := cr_pos (R : M3) x y hxp hyn
  have f0 : S (P (cr x y)) = P (cr x y) :=
    fix_of_U S hS hpos R hR (cr x y) x y hxp hyn (cr_x x y) (cr_y x y)
  have hfix : ∀ h : V3, S (P h) = P h := by
    intro h
    have e1 := ev_pos (R : M3) (cr x y) h x (cr_x x y) hv0 hxp
    have e2 := ev_neg (R : M3) (cr x y) h y (cr_y x y) hv0 hyn
    have e3 := ev_pos (R : M3) (cr x y) (-h) x (cr_x x y) hv0 hxp
    have e4 := ev_neg (R : M3) (cr x y) (-h) y (cr_y x y) hv0 hyn
    have hall := ((e1.and (e2.and (e3.and e4))).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and eventually_mem_nhdsWithin
    obtain ⟨δ, ⟨d1, d2, d3, d4⟩, hne⟩ := hall.exists
    have hne2 : δ ≠ 0 := hne
    have f1 : S (P (cr x y + δ • h)) = P (cr x y + δ • h) :=
      fix_of_U S hS hpos R hR _ _ _ d1 d2 (W_orth _ _ _ _) (W_orth _ _ _ _)
    have f2 : S (P (cr x y + δ • (-h))) = P (cr x y + δ • (-h)) :=
      fix_of_U S hS hpos R hR _ _ _ d3 d4 (W_orth _ _ _ _) (W_orth _ _ _ _)
    have key := P_sum (cr x y) h δ
    have h3 := congrArg S key
    rw [map_add, map_add, map_smul, map_smul, f1, f2, f0, key] at h3
    have h4 := add_left_cancel h3
    have hd : (2 * δ ^ 2 : ℝ) ≠ 0 := by positivity
    exact (smul_right_injective _ hd h4).symm
  have hRR : S R = R := by
    have hd := decomp R
    conv_lhs => rw [hd]
    simp only [map_add, map_sub, map_smul, hfix]
    exact hd.symm
  exact hR0 (hRR.symm.trans hSR)

end OMA.P251630

open Matrix OMA.S_mo_251630 OMA.P251630 in
theorem OMA.solution : type_of% @OMA.S_mo_251630.main := by
  intro S hS hpos hker
  have hne : LinearMap.ker S ≠ ⊥ := by
    intro h
    have h2 := hker
    rw [h] at h2
    simp at h2
  obtain ⟨R, hRk, hR0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hSR : S R = 0 := LinearMap.mem_ker.mp hRk
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hker hRk hR0
  have hR : ∀ B : Sym3, S B = 0 → ∃ c : ℝ, c • R = B := by
    intro B hB
    have hB2 : B ∈ LinearMap.ker S := LinearMap.mem_ker.mpr hB
    rw [hspan] at hB2
    exact Submodule.mem_span_singleton.mp hB2
  by_cases h1 : ∀ z, 0 ≤ r (R : M3) z
  · exact ⟨R, hR0, hSR, psd_of R h1⟩
  by_cases h2 : ∀ z, r (R : M3) z ≤ 0
  · refine ⟨-R, neg_ne_zero.mpr hR0, by rw [map_neg, hSR, neg_zero], psd_of (-R) ?_⟩
    intro z
    have h3 := h2 z
    have e : r ((-R : Sym3) : M3) z = - r (R : M3) z := by
      rw [Submodule.coe_neg, r_neg]
    rw [e]
    linarith
  rw [not_forall] at h1 h2
  obtain ⟨y, hy⟩ := h1
  obtain ⟨x, hx⟩ := h2
  exact (caseC S hS hpos R hSR hR0 hR x y (not_le.mp hx) (not_le.mp hy)).elim
