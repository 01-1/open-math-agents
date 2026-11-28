import OMAStatements.S_oeis_a115362

-- Problem: A115362: Row sums of ((1,x) + (x,x^2))^(-1)*((1,x)-(x,x^2))^(-1) (using Riordan array notation).
-- Credit: @ceejcake

/-! With P = (x,x^2), the product is ((1-P)(1+P))^(-1) = (1-P^2)^(-1), and P^2 has entry 1 exactly
where n = 4k+3. So the row sums v satisfy v(n) = 1 + v(n/4) if n % 4 = 3 and v(n) = 1 otherwise.
For b(m) = a(m-1) this reads b(m) = 1 + [4 divides m] b(m/4), so the Dirichlet series L of b
satisfies L = zeta(s) + 4^(-s) L; it converges since b(m) is at most a constant times m^d for every
d > 0. -/

namespace A115362Aux

open PowerSeries Matrix

def f (n : ℕ) : ℕ := if h : n % 4 = 3 then f (n / 4) + 1 else 1
decreasing_by omega

theorem f_eq (n : ℕ) : f n = if n % 4 = 3 then f (n / 4) + 1 else 1 := by
  rw [f, dite_eq_ite]

theorem riordan_one (N : ℕ) : OMA.S_oeis_a115362.riordan 1 X N = 1 := by
  ext i j
  simp [OMA.S_oeis_a115362.riordan, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem riordan_P (N : ℕ) (i j : Fin N) :
    OMA.S_oeis_a115362.riordan X (X ^ 2) N i j = if (i : ℕ) = 2 * j + 1 then 1 else 0 := by
  simp only [OMA.S_oeis_a115362.riordan]
  rw [← pow_mul, ← pow_succ', coeff_X_pow]

theorem PP (N : ℕ) (i j : Fin N) :
    (OMA.S_oeis_a115362.riordan X (X ^ 2) N * OMA.S_oeis_a115362.riordan X (X ^ 2) N) i j =
      if (i : ℕ) = 4 * j + 3 then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [riordan_P]
  split_ifs with h
  · have hl : 2 * (j : ℕ) + 1 < N := by have := i.isLt; omega
    rw [Finset.sum_eq_single ⟨2 * j + 1, hl⟩]
    · rw [if_pos (by simp only; omega)]
      simp
    · intro b _ hb
      have hb2 : (b : ℕ) ≠ 2 * j + 1 := fun hb' => hb (Fin.ext hb')
      simp [hb2]
    · simp
  · apply Finset.sum_eq_zero
    intro l _
    split_ifs with h1 h2 <;> first | omega | simp

theorem a_eq (n : ℕ) : OMA.S_oeis_a115362.a n = f n := by
  unfold OMA.S_oeis_a115362.a
  rw [riordan_one, ← Matrix.mul_inv_rev]
  set P := OMA.S_oeis_a115362.riordan X (X ^ 2) (n + 1) with hP
  have hprod : (1 - P) * (1 + P) = 1 - P * P := by noncomm_ring
  rw [hprod]
  have hQe : ∀ i j : Fin (n + 1), (P * P) i j = if (i : ℕ) = 4 * j + 3 then 1 else 0 := PP (n + 1)
  set Q := P * P with hQ
  have hdet : IsUnit (1 - Q).det := by
    rw [Matrix.det_of_isLowerTriangular]
    · rw [Finset.prod_eq_one]
      · exact isUnit_one
      · intro i _
        rw [Matrix.sub_apply, Matrix.one_apply_eq, hQe, if_neg (by omega), sub_zero]
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      rw [Matrix.sub_apply, Matrix.one_apply_ne (by intro h; rw [h] at hij'; omega), hQe,
        if_neg (by omega), sub_zero]
  have hW : (1 - Q) * (1 - Q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  set v : Fin (n + 1) → ℚ := (1 - Q)⁻¹ *ᵥ (fun _ => 1) with hv
  have hmv : (1 - Q) *ᵥ v = fun _ => 1 := by
    rw [hv, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hs : ∀ i : Fin (n + 1), (Q *ᵥ v) i =
      if (i : ℕ) % 4 = 3 then v ⟨i / 4, by have := i.isLt; omega⟩ else 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, hQe]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i / 4, by have := i.isLt; omega⟩]
      · rw [if_pos (by simp only; omega), one_mul]
      · intro b _ hb
        rw [if_neg, zero_mul]
        intro hb'
        apply hb
        ext
        simp only
        omega
      · simp
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega), zero_mul]
  have hrec : ∀ i : Fin (n + 1), v i =
      1 + if (i : ℕ) % 4 = 3 then v ⟨i / 4, by have := i.isLt; omega⟩ else 0 := by
    intro i
    have h1 := congrFun hmv i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hs i] at h1
    linear_combination h1
  have key : ∀ i (hi : i < n + 1), v ⟨i, hi⟩ = f i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rw [hrec ⟨i, hi⟩, f_eq]
      simp only
      split_ifs with h
      · rw [ih (i / 4) (by omega)]
        push_cast
        ring
      · simp
  have hsum : ∑ k, (1 - Q)⁻¹ (Fin.last n) k = v (Fin.last n) := by
    simp [hv, Matrix.mulVec, dotProduct]
  rw [hsum]
  exact key n (by omega)

theorem f_pos_rec (m : ℕ) (hm : m ≠ 0) :
    (f (m - 1) : ℂ) = 1 + if 4 ∣ m then (f (m / 4 - 1) : ℂ) else 0 := by
  rw [f_eq]
  by_cases h : 4 ∣ m
  · rw [if_pos (by omega), if_pos h, show (m - 1) / 4 = m / 4 - 1 by omega]
    push_cast
    ring
  · rw [if_neg (by omega), if_neg h]
    simp

theorem f_bound (δ : ℝ) (hδ : 0 < δ) : ∀ m : ℕ, m ≠ 0 →
    (f (m - 1) : ℝ) ≤ max 1 (1 / ((4 : ℝ) ^ δ - 1)) * (m : ℝ) ^ δ := by
  set C := max 1 (1 / ((4 : ℝ) ^ δ - 1)) with hC
  have h4 : 1 < (4 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : 1 ≤ C * ((4 : ℝ) ^ δ - 1) := by
    have : 1 / ((4 : ℝ) ^ δ - 1) ≤ C := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ δ :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) hδ.le
    by_cases h : 4 ∣ m
    · obtain ⟨k, rfl⟩ := h
      have hk : k ≠ 0 := by omega
      rw [f_eq, if_pos (by omega), show (4 * k - 1) / 4 = k - 1 by omega]
      have ih' := ih k (by omega) hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ δ :=
        Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk) hδ.le
      have hmul : ((4 * k : ℕ) : ℝ) ^ δ = (4 : ℝ) ^ δ * (k : ℝ) ^ δ := by
        push_cast
        exact Real.mul_rpow (by norm_num) (by positivity)
      rw [hmul]
      push_cast
      nlinarith [mul_le_mul hC2 hk1 zero_le_one (by linarith)]
    · rw [f_eq, if_neg (by omega)]
      push_cast
      nlinarith [mul_le_mul hC1 hm1 zero_le_one (by linarith)]

theorem summ (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (fun m => (f (m - 1) : ℂ)) s := by
  have hδ : 0 < (s.re - 1) / 2 := by linarith
  apply LSeriesSummable_of_le_const_mul_rpow (x := 1 + (s.re - 1) / 2) (by linarith)
  refine ⟨max 1 (1 / ((4 : ℝ) ^ ((s.re - 1) / 2) - 1)), fun m hm => ?_⟩
  rw [show 1 + (s.re - 1) / 2 - 1 = (s.re - 1) / 2 by ring, Complex.norm_natCast]
  exact f_bound _ hδ m hm

theorem lser (B : ℕ → ℂ) (s : ℂ) (hs : 1 < s.re) (hB : LSeriesSummable B s)
    (hrec : ∀ m ≠ 0, B m = 1 + if 4 ∣ m then B (m / 4) else 0) :
    LSeries B s = riemannZeta s + ((4 : ℂ) ^ s)⁻¹ * LSeries B s := by
  set h : ℕ → ℂ := fun m => if 4 ∣ m then B (m / 4) else 0 with hh
  have hterm : ∀ m, LSeries.term B s m = LSeries.term 1 s m + LSeries.term h s m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm,
        hrec m hm, add_div]
      rfl
  have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have hhs : Summable (LSeries.term h s) := by
    refine (Summable.sub hB h1).congr (fun m => ?_)
    simp only [hterm m]
    ring
  have hsplit : LSeries B s = LSeries 1 s + LSeries h s := by
    simp only [LSeries]
    rw [← Summable.tsum_add h1 hhs]
    exact tsum_congr hterm
  have hre : LSeries h s = ((4 : ℂ) ^ s)⁻¹ * LSeries B s := by
    simp only [LSeries]
    have hinj : Function.Injective (fun k : ℕ => 4 * k) := fun a b hab => by
      simp only at hab
      omega
    rw [← hinj.tsum_eq]
    · rw [← tsum_mul_left]
      congr 1
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hk]
        simp only [hh, if_pos (dvd_mul_right 4 k), Nat.mul_div_cancel_left k (by norm_num : 0 < 4)]
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_ofNat]
        ring
    · intro m hm
      rw [Function.mem_support] at hm
      by_cases h4 : 4 ∣ m
      · obtain ⟨k, rfl⟩ := h4
        exact ⟨k, rfl⟩
      · exfalso
        apply hm
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · rw [LSeries.term_of_ne_zero hm0]
          simp [hh, h4]
  rw [← hre, ← LSeries_one_eq_riemannZeta hs]
  exact hsplit

end A115362Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a115362.main := by
  intro s hs
  have hcongr : (fun m => (OMA.S_oeis_a115362.a (m - 1) : ℂ)) =
      fun m => (A115362Aux.f (m - 1) : ℂ) := by
    funext m
    rw [A115362Aux.a_eq]
    push_cast
    rfl
  rw [hcongr]
  have hL := A115362Aux.lser (fun m => (A115362Aux.f (m - 1) : ℂ)) s hs (A115362Aux.summ s hs)
    (fun m hm => A115362Aux.f_pos_rec m hm)
  have h2 : (2 : ℂ) ^ (-2 * s) = ((4 : ℂ) ^ s)⁻¹ := by
    rw [neg_mul, Complex.cpow_neg, Complex.cpow_ofNat_mul,
      show (4 : ℂ) = ((2 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) by norm_num, Complex.natCast_mul_natCast_cpow]
    push_cast
    ring
  have h4 : (4 : ℂ) ^ s ≠ 1 := by
    intro h
    have h' := congrArg norm h
    rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.norm_natCast_cpow_of_pos (by norm_num)] at h'
    have : (1 : ℝ) < (4 : ℝ) ^ s.re := Real.one_lt_rpow (by norm_num) (by linarith)
    push_cast at h'
    simp at h'
    linarith
  have hne : (1 : ℂ) - ((4 : ℂ) ^ s)⁻¹ ≠ 0 := by
    intro h
    apply h4
    have : ((4 : ℂ) ^ s)⁻¹ = 1 := by linear_combination -h
    exact inv_eq_one.mp this
  rw [h2, eq_div_iff hne]
  linear_combination hL
