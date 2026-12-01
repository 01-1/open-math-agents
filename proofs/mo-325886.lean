import OMAStatements.S_mo_325886

/-!
The Gram determinant is expressed in terms of normalized alternating series.
Their stable coefficient norms are computed by the adjoint power-sum operators.
-/

open scoped BigOperators
open Finset Matrix
open Function (Injective)
open Filter Topology

namespace OMA.Mo325886
noncomputable section

/-! ## The binomial series and the Cauchy entries -/

private def bin (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℝ a)

private lemma coeff_bin (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (bin a) = (-1 : ℝ)^n * Ring.choose a n := by
  simp [bin, PowerSeries.coeff_rescale]

private lemma bin_add (a b : ℝ) : bin (a + b) = bin a * bin b := by
  simp [bin, PowerSeries.binomialSeries_add]

private lemma bin_zero : bin 0 = 1 := by simp [bin]

private lemma bin_one : bin 1 = 1 - PowerSeries.X := by
  have h := PowerSeries.binomialSeries_nat (R := ℝ) (A := ℝ) 1
  norm_num at h
  simp [bin, h, sub_eq_add_neg]

private def a (n : ℕ) : ℝ := PowerSeries.coeff n (bin (-1/2))
private def b (n : ℕ) : ℝ := PowerSeries.coeff n (bin (1/2))

private lemma a_zero : a 0 = 1 := by simp [a, coeff_bin]
private lemma b_zero : b 0 = 1 := by simp [b, coeff_bin]

private lemma a_succ (n : ℕ) : a (n+1) = ((n : ℝ) + 1/2) / (n+1) * a n := by
  simp only [a, coeff_bin, pow_succ]
  have h := Ring.choose_smul_choose (-1/2 : ℝ) (Nat.le_succ n)
  simp [Nat.choose_succ_self_right, nsmul_eq_mul] at h
  have hn : (↑n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  linear_combination (-(-1 : ℝ)^n) * h

private lemma b_eq (n : ℕ) : b (n+1) = -a n / (2 * (n+1)) := by
  have h := bin_add (-1/2) (1 : ℝ)
  rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num, bin_one, mul_sub, mul_one] at h
  rw [b, h, map_sub, show PowerSeries.X = (PowerSeries.X : PowerSeries ℝ)^1 by simp,
    PowerSeries.coeff_mul_X_pow]
  change a (n+1) - a n = _
  rw [a_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma gamma_a (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1/2) = Real.sqrt Real.pi * (n.factorial : ℝ) * a n := by
  induction n with
  | zero =>
    rw [a_zero, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    norm_num
  | succ n ih =>
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 1/2 = ((n : ℝ) + 1/2) + 1 by ring,
      Real.Gamma_add_one (by positivity), ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, a_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private lemma half_diff_ne (i j : ℕ) : (i : ℝ) - j - 1/2 ≠ 0 := by
  by_cases h : i ≤ j
  · have hh : (i : ℝ) ≤ j := by exact_mod_cast h
    linarith
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith

private lemma sum_a_b (i j : ℕ) :
    ∑ k ∈ range (j+1), b k * a (i+j+1-k) =
      a i * a j * (((i : ℝ) + 1/2) / (i+j+1)) := by
  induction j generalizing i with
  | zero => simp [b_zero, a_zero, a_succ, mul_comm]
  | succ j ih =>
    rw [sum_range_succ]
    have hsum : (∑ k ∈ range (j+1), b k * a (i+(j+1)+1-k)) =
        ∑ k ∈ range (j+1), b k * a ((i+1)+j+1-k) := by
      congr 1
      ext k
      congr 2
      omega
    rw [hsum, ih, show i+(j+1)+1-(j+1) = i+1 by omega, b_eq]
    push_cast
    rw [a_succ i, a_succ j]
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (i : ℝ) + j + 2 ≠ 0 := by positivity
    have h₃ : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private def corr (i j : ℕ) : ℝ :=
  ∑ r ∈ range (j+1), if r < i then b (j-r) * a (i-1-r) else 0

private lemma corr_succ (i j : ℕ) : corr (i+1) (j+1) = b (j+1) * a i + corr i j := by
  rw [corr, corr, sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.zero_lt_succ, if_true]
  rw [add_comm (b (j+1) * a i)]
  congr 1
  apply sum_congr rfl
  intro r hr
  have h₀ : r + 1 < i + 1 ↔ r < i := by omega
  have h₁ : i - (r + 1) = i - 1 - r := by omega
  simp [h₀, h₁]

private lemma corr_eq (i j : ℕ) :
    corr i j = a i * a j * ((i : ℝ) / ((i : ℝ) - j - 1/2)) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [corr]
    | succ i =>
      have h : corr (i+1) 0 = a i := by simp [corr, b_zero]
      rw [h, a_zero, mul_one, a_succ i, Nat.cast_zero, sub_zero, Nat.cast_succ,
        show (i : ℝ) + 1 - 1/2 = (i : ℝ) + 1/2 by ring]
      have h₁ : (i : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (i : ℝ) + 1/2 ≠ 0 := by positivity
      field_simp [h₁, h₂]
  | succ j ih =>
    cases i with
    | zero => simp [corr]
    | succ i =>
      rw [corr_succ, ih, b_eq, a_succ i, a_succ j]
      push_cast
      have h₁ : (i : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (j : ℝ) + 1 ≠ 0 := by positivity
      have h₃ := half_diff_ne i j
      rw [show (i : ℝ) + 1 - ((j : ℝ) + 1) - 1/2 = (i : ℝ) - j - 1/2 by ring]
      have h₄ : 2 * ((i : ℝ)-j) - 1 ≠ 0 := by
        intro h
        apply h₃
        linarith
      field_simp [h₁, h₂, h₃, h₄]
      ring

private def cross (i j : ℕ) : ℝ :=
  a i * a j * (((i : ℝ) + 1/2) / (i+j+1) - (i : ℝ) / ((i : ℝ)-j-1/2))

private lemma cross_X {M : ℕ} (q : ℝ) (i j : Fin M) :
    OMA.S_mo_325886.X M q i j = -cross i j * q^((i : ℕ)+(j : ℕ)+1) := by
  have h₀ : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hi : ((i : ℕ) : ℝ) + 1 - 1/2 = ((i : ℕ) : ℝ) + 1/2 := by ring
  have hj : ((j : ℕ) : ℝ) + 1 + 1/2 = (((j : ℕ) : ℝ) + 1/2) + 1 := by ring
  unfold OMA.S_mo_325886.X cross
  dsimp only
  rw [hi, hj, Real.Gamma_add_one (by positivity), gamma_a, gamma_a,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hf (x : ℕ) : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero x
  have h₁ := half_diff_ne (i : ℕ) (j : ℕ)
  have h₂ : (((i : ℕ) : ℝ) + (j : ℕ) + 1) ≠ 0 := by positivity
  have h₃ : (((i : ℕ) : ℝ)+1-3/4)^2 - (((j : ℕ) : ℝ)+1-1/4)^2 =
      (((i : ℕ) : ℝ)-(j : ℕ)-1/2) * (((i : ℕ) : ℝ)+(j : ℕ)+1) := by ring
  rw [h₃]
  have hcancel :
      2 / Real.pi *
        ((((j : ℕ) : ℝ) + 1/2) * (Real.sqrt Real.pi * ((j : ℕ).factorial : ℝ) * a j) *
          (Real.sqrt Real.pi * ((i : ℕ).factorial : ℝ) * a i) /
          (((i : ℕ).factorial : ℝ) * ((j : ℕ).factorial : ℝ))) =
      2 * (((j : ℕ) : ℝ) + 1/2) * a j * a i := by
    have h :
        (((j : ℕ) : ℝ) + 1/2) * (Real.sqrt Real.pi * ((j : ℕ).factorial : ℝ) * a j) *
          (Real.sqrt Real.pi * ((i : ℕ).factorial : ℝ) * a i) =
        (((j : ℕ) : ℝ) + 1/2) * a j * a i * Real.pi *
          (((i : ℕ).factorial : ℝ) * ((j : ℕ).factorial : ℝ)) := by
      linear_combination
        ((((j : ℕ) : ℝ) + 1/2) * ((i : ℕ).factorial : ℝ) *
          ((j : ℕ).factorial : ℝ) * a j * a i) * h₀
    rw [h, mul_div_cancel_right₀ _ (mul_ne_zero (hf _) (hf _))]
    field_simp [Real.pi_ne_zero]
  rw [mul_comm (Real.sqrt Real.pi * ((i : ℕ).factorial : ℝ) * a i), hcancel]
  have h₄ : 2 * ((((i : ℕ) : ℝ)) - (j : ℕ)) - 1 ≠ 0 := by
    intro h
    apply h₁
    linarith
  field_simp [h₁, h₂, h₄]
  ring


/-! ## Normalizing the columns -/

private def evenSeries (f : PowerSeries ℝ) : PowerSeries ℝ :=
  f.subst ((PowerSeries.X : PowerSeries ℝ)^2)

private lemma coeff_evenSeries (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (evenSeries f) =
      if 2 ∣ n then PowerSeries.coeff (n/2) f else 0 := by
  simp [evenSeries]

private def A := evenSeries (bin (-1/2))
private def B := evenSeries (bin (1/2))

private lemma A_B : A * B = 1 := by
  rw [A, B, evenSeries, evenSeries, ← PowerSeries.subst_mul (.X_pow (by decide)), ← bin_add]
  norm_num [bin_zero, ← PowerSeries.coe_substAlgHom (.X_pow (by decide : (2 : ℕ) ≠ 0))]

private lemma coeff_A (n : ℕ) : PowerSeries.coeff n A =
    if 2 ∣ n then a (n/2) else 0 := coeff_evenSeries _ _

private lemma coeff_B (n : ℕ) : PowerSeries.coeff n B =
    if 2 ∣ n then b (n/2) else 0 := coeff_evenSeries _ _

private def rawCol (N j : ℕ) : PowerSeries ℝ :=
  A * (PowerSeries.X^(N-1-j) - PowerSeries.X^(N+1+j))

private def col (N j : ℕ) : PowerSeries ℝ :=
  ∑ r ∈ range (j+1), PowerSeries.C (PowerSeries.coeff r B) * rawCol N (j-r)

private lemma coeff_col (N j d : ℕ) (hj : j < N) :
    PowerSeries.coeff d (col N j) =
      ∑ r ∈ range (j+1), PowerSeries.coeff r B *
        ((if N-1-j+r ≤ d then PowerSeries.coeff (d-(N-1-j+r)) A else 0) -
         (if N+1+j-r ≤ d then PowerSeries.coeff (d-(N+1+j-r)) A else 0)) := by
  simp only [col, rawCol, mul_sub, map_sum, PowerSeries.coeff_C_mul, map_sub,
    PowerSeries.coeff_mul_X_pow']
  refine sum_congr rfl fun r hr => ?_
  have h₁ : N - 1 - (j - r) = N - 1 - j + r := by have := mem_range.mp hr; omega
  have h₂ : N + 1 + (j - r) = N + 1 + j - r := by have := mem_range.mp hr; omega
  rw [h₁, h₂]

private lemma coeff_col_low (N j d : ℕ) (hj : j < N) (hd : d < N) :
    PowerSeries.coeff d (col N j) = if d = N-1-j then 1 else 0 := by
  rw [coeff_col _ _ _ hj]
  have hsecond : ∀ r ∈ range (j+1), ¬ N+1+j-r ≤ d :=
    fun r hr h => by have := mem_range.mp hr; omega
  have hz : (∑ r ∈ range (j+1), PowerSeries.coeff r B *
        ((if N-1-j+r ≤ d then PowerSeries.coeff (d-(N-1-j+r)) A else 0) -
         (if N+1+j-r ≤ d then PowerSeries.coeff (d-(N+1+j-r)) A else 0))) =
      ∑ r ∈ range (j + 1), (PowerSeries.coeff r) B *
        (if N - 1 - j + r ≤ d then (PowerSeries.coeff (d - (N - 1 - j + r))) A else 0) := by
    refine sum_congr rfl fun r hr => ?_
    rw [if_neg (hsecond r hr), sub_zero]
  rw [hz]
  by_cases h : N - 1 - j ≤ d
  · let t := d-(N-1-j)
    have ht : t ≤ j := by dsimp [t]; omega
    have hsum : (∑ r ∈ range (j + 1), (PowerSeries.coeff r) B *
        (if N - 1 - j + r ≤ d then (PowerSeries.coeff (d - (N - 1 - j + r))) A else 0)) =
        ∑ r ∈ range (t + 1), (PowerSeries.coeff r) B * (PowerSeries.coeff (t-r)) A := by
      rw [← sum_subset (range_mono (show t+1 ≤ j+1 by omega))]
      · refine sum_congr rfl fun r hr => ?_
        have hle : N-1-j+r ≤ d := by have := mem_range.mp hr; dsimp [t] at *; omega
        have hsub : d - (N-1-j+r) = t-r := by dsimp [t]; omega
        rw [if_pos hle, hsub]
      · intro r hr hr'
        rw [if_neg, mul_zero]
        have := mem_range.mp hr
        simp only [mem_range] at hr'
        dsimp [t] at hr'
        omega
    rw [hsum, ← Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => PowerSeries.coeff r B * PowerSeries.coeff s A),
      ← PowerSeries.coeff_mul, mul_comm B A,
      A_B, PowerSeries.coeff_one]
    by_cases h₀ : t = 0
    · have h₁ : d = N-1-j := by dsimp [t] at h₀; omega
      simp [h₀, h₁]
    · have h₁ : d ≠ N-1-j := by dsimp [t] at h₀; omega
      simp [h₀, h₁]
  · rw [if_neg (by omega)]
    apply sum_eq_zero
    intro r hr
    rw [if_neg (by omega), mul_zero]

private lemma sum_even {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ k ∈ range (n+1), if 2 ∣ k then f k else 0) =
      ∑ k ∈ range (n/2+1), f (2*k) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => 2*k) ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
  · intro k _ l _ hkl
    omega
  · intro k hk
    obtain ⟨hkn, r, rfl⟩ := mem_filter.mp hk
    refine ⟨r, mem_range.mpr ?_, rfl⟩
    have := mem_range.mp hkn
    omega
  · intros
    rfl

private def parity (f : ℕ → ℝ) (n : ℕ) : ℝ := if 2 ∣ n then f (n/2) else 0

private lemma parity_double (f : ℕ → ℝ) (n : ℕ) : parity f (2*n) = f n := by
  simp [parity]
private lemma parity_odd (f : ℕ → ℝ) (n : ℕ) : parity f (2*n+1) = 0 := by
  simp [parity, show ¬ 2 ∣ 2*n+1 by omega]

private lemma coeff_col_high_aux (N j m : ℕ) (hj : j < N) :
    PowerSeries.coeff (N+m) (col N j) =
      ∑ r ∈ range (j/2+1), b r *
        (parity a (m+j+1-2*r) -
         (if j+1 ≤ m+2*r then parity a (m+2*r-(j+1)) else 0)) := by
  rw [coeff_col _ _ _ hj]
  trans (∑ r ∈ range (j+1), if 2 ∣ r then b (r/2) *
      (parity a (m+j+1-r) -
        (if j+1 ≤ m+r then parity a (m+r-(j+1)) else 0)) else 0)
  · refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    rw [if_pos (by omega), coeff_B]
    have h₁ : N + m - (N - 1 - j + r) = m+j+1-r := by omega
    have h₂ : N + 1 + j - r ≤ N + m ↔ j+1 ≤ m+r := by omega
    have h₃ : N + m - (N+1+j-r) = m+r-(j+1) := by omega
    simp only [h₁, h₂, h₃, coeff_A, parity]
    split_ifs <;> simp
  · rw [sum_even]
    simp

private def G (m n : ℕ) : ℝ :=
  if 2 ∣ m then
    if 2 ∣ n then 0 else cross (m/2) (n/2)
  else
    if 2 ∣ n then -cross (n/2) (m/2) else 0

private lemma G_even_even (i j : ℕ) : G (2*i) (2*j) = 0 := by simp [G]
private lemma G_odd_odd (i j : ℕ) : G (2*i+1) (2*j+1) = 0 := by
  simp [G, show ¬ 2 ∣ 2*i+1 by omega, show ¬ 2 ∣ 2*j+1 by omega]
private lemma G_even_odd (i j : ℕ) : G (2*i) (2*j+1) = cross i j := by
  simp [G, show ¬ 2 ∣ 2*j+1 by omega, show (2*j+1)/2 = j by omega]
private lemma G_odd_even (i j : ℕ) : G (2*i+1) (2*j) = -cross j i := by
  simp [G, show ¬ 2 ∣ 2*i+1 by omega, show (2*i+1)/2 = i by omega]

private lemma sum_corr (i j : ℕ) :
    (∑ r ∈ range (j+1), if j+1 ≤ i+r then b r * a (i+r-(j+1)) else 0) = corr i j := by
  rw [corr, ← sum_range_reflect _ (j+1)]
  refine sum_congr rfl fun r hr => ?_
  have h := mem_range.mp hr
  have h₂ : j+1 ≤ i+(j-r) ↔ r < i := by omega
  have h₃ : i+(j-r)-(j+1) = i-1-r := by omega
  simp [h₂, h₃]

private lemma coeff_col_high (N j m : ℕ) (hj : j < N) :
    PowerSeries.coeff (N+m) (col N j) = G m j := by
  rw [coeff_col_high_aux _ _ _ hj]
  obtain ⟨u, rfl | rfl⟩ : ∃ u, m = 2*u ∨ m=2*u+1 := ⟨m/2, by omega⟩
  all_goals obtain ⟨v, rfl | rfl⟩ : ∃ v, j = 2*v ∨ j=2*v+1 := ⟨j/2, by omega⟩
  · rw [G_even_even]
    apply sum_eq_zero
    intro r hr
    have hr' : r ≤ v := by rw [Nat.mul_div_cancel_left _ (by decide)] at hr; exact Nat.le_of_lt_succ (mem_range.mp hr)
    rw [show 2*u+2*v+1-2*r = 2*(u+v-r)+1 by omega, parity_odd, zero_sub]
    by_cases h : 2*v+1 ≤ 2*u+2*r
    · rw [if_pos h, show 2*u+2*r-(2*v+1) = 2*(u+r-v-1)+1 by omega, parity_odd, neg_zero, mul_zero]
    · rw [if_neg h, neg_zero, mul_zero]
  · rw [G_even_odd, show (2*v+1)/2 = v by omega]
    simp only [mul_sub, sum_sub_distrib]
    have h₁ : (∑ r ∈ range (v+1), b r * parity a (2*u+(2*v+1)+1-2*r)) =
        ∑ r ∈ range (v+1), b r * a (u+v+1-r) := by
      refine sum_congr rfl fun r hr => ?_
      have := mem_range.mp hr
      rw [show 2*u+(2*v+1)+1-2*r = 2*(u+v+1-r) by omega, parity_double]
    have h₂ : (∑ r ∈ range (v+1), b r *
        (if 2*v+1+1 ≤ 2*u+2*r then parity a (2*u+2*r-(2*v+1+1)) else 0)) =
        corr u v := by
      rw [← sum_corr]
      refine sum_congr rfl fun r hr => ?_
      have h : 2*v+1+1 ≤ 2*u+2*r ↔ v+1 ≤ u+r := by omega
      simp only [h, show 2*u+2*r-(2*v+1+1) = 2*(u+r-(v+1)) by omega, parity_double]
      split_ifs <;> simp
    rw [h₁, h₂, sum_a_b, corr_eq, cross, mul_sub]
  · rw [G_odd_even, show (2*v)/2 = v by omega]
    simp only [mul_sub, sum_sub_distrib]
    have h₁ : (∑ r ∈ range (v+1), b r * parity a (2*u+1+2*v+1-2*r)) =
        ∑ r ∈ range (v+1), b r * a (u+v+1-r) := by
      refine sum_congr rfl fun r hr => ?_
      have := mem_range.mp hr
      rw [show 2*u+1+2*v+1-2*r = 2*(u+v+1-r) by omega, parity_double]
    have h₂ : (∑ r ∈ range (v+1), b r *
        (if 2*v+1 ≤ 2*u+1+2*r then parity a (2*u+1+2*r-(2*v+1)) else 0)) =
        corr (u+1) v := by
      rw [← sum_corr]
      refine sum_congr rfl fun r hr => ?_
      have h : 2*v+1 ≤ 2*u+1+2*r ↔ v+1 ≤ u+1+r := by omega
      simp only [h, show 2*u+1+2*r-(2*v+1) = 2*(u+1+r-(v+1)) by omega, parity_double]
      split_ifs <;> simp
    rw [h₁, h₂, sum_a_b, corr_eq, cross, a_succ u, Nat.cast_succ]
    have ha : (u : ℝ) + v + 1 ≠ 0 := by positivity
    have hb : (v : ℝ) + u + 1 ≠ 0 := by positivity
    have hc : (u : ℝ) + 1 ≠ 0 := by positivity
    have hd := half_diff_ne v u
    have he : 2 * ((v : ℝ) - u) - 1 ≠ 0 := by intro hl; apply hd; linarith
    have hf : 2 * ((u : ℝ)+1-v)-1 ≠ 0 := by intro hl; apply hd; linarith
    field_simp [ha, hb, hc, he, hf]
    ring
  · rw [G_odd_odd, show (2*v+1)/2 = v by omega]
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    rw [show 2*u+1+(2*v+1)+1-2*r = 2*(u+v+1-r)+1 by omega, parity_odd, zero_sub]
    by_cases h : 2*v+1+1 ≤ 2*u+1+2*r
    · rw [if_pos h, show 2*u+1+2*r-(2*v+1+1) = 2*(u+r-v-1)+1 by omega,
        parity_odd, neg_zero, mul_zero]
    · rw [if_neg h, neg_zero, mul_zero]
/-! ## Alternating polynomials and the coefficient pairing -/

private abbrev Poly (N : ℕ) := MvPolynomial (Fin N) ℝ
private abbrev Exponents (N : ℕ) := Fin N →₀ ℕ
private def ground (N : ℕ) : ℕ := ∑ i : Fin N, i.val

private lemma weight_one_degree {N : ℕ} (d : Exponents N) :
    Finsupp.weight (1 : Fin N → ℕ) d = d.degree := by
  simp [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]

private lemma strictMono_nat_ge {N : ℕ} {u : Fin N → ℕ} (h : StrictMono u) (i : Fin N) :
    i.val ≤ u i := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := h i.castSucc_lt_succ
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega

private lemma sorted_exponents {N : ℕ} {d : Fin N → ℕ} (hd : Injective d) :
    ∃ e : Fin N → ℕ, StrictMono e ∧ Set.range e = Set.range d ∧
      (∑ i, e i) = ∑ i, d i := by
  classical
  let s := univ.image d
  have hs : s.card = N := by simp [s, card_image_of_injective _ hd]
  refine ⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono, ?_, ?_⟩
  · rw [range_orderEmbOfFin]
    simp [s]
  · calc
      (∑ i, s.orderEmbOfFin hs i) = ∑ n ∈ s, n := by
        conv_rhs => rw [← map_orderEmbOfFin_univ s hs, sum_map]
        rfl
      _ = ∑ i, d i := by
        dsimp [s]
        rw [sum_image]
        exact fun _ _ _ _ h => hd h

private lemma injective_sum_ge {N : ℕ} {d : Fin N → ℕ} (hd : Injective d) :
    ground N ≤ ∑ i, d i := by
  obtain ⟨e, he, _, hsum⟩ := sorted_exponents hd
  rw [← hsum]
  exact sum_le_sum fun i _ => strictMono_nat_ge he i

private lemma low_in_range {N e : ℕ} {d : Fin N → ℕ} (hd : Injective d)
    (hs : (∑ i, d i) ≤ ground N + e) {r : ℕ} (hr : r + e < N) : r ∈ Set.range d := by
  classical
  by_contra hm
  obtain ⟨u, hu, hset, hsum⟩ := sorted_exponents hd
  have hne (i : Fin N) : u i ≠ r := fun h => hm (hset ▸ ⟨i, h⟩)
  let v (i : Fin N) := if r ≤ u i then u i - 1 else u i
  have hv : StrictMono v := by
    intro i j hij
    have := hu hij
    have := hne j
    have := hne i
    simp only [v]
    split_ifs <;> omega
  have hcomp (i : Fin N) : i.val + (if r ≤ i.val then 1 else 0) ≤ u i := by
    have hi := strictMono_nat_ge hv i
    have hi' := strictMono_nat_ge hu i
    unfold v at hi
    by_cases h : r ≤ i.val
    · have hru : r ≤ u i := h.trans hi'
      simp only [if_pos h, if_pos hru] at *
      have := hne i
      omega
    · simpa [h] using hi'
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin N))) => hcomp i)
  rw [sum_add_distrib, hsum] at h
  have hcount : (∑ i : Fin N, (if r ≤ i.val then 1 else 0 : ℕ)) = N-r := by
    rw [← sum_filter]
    have hset : univ.filter (fun i : Fin N => r ≤ i.val) = Ici (⟨r, by omega⟩ : Fin N) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ici]
      rfl
    rw [hset, sum_const, smul_eq_mul, mul_one, Fin.card_Ici]
  rw [hcount] at h
  change ground N + (N-r) ≤ ∑ i, d i at h
  omega

private lemma exponent_upper {N e : ℕ} {d : Fin N → ℕ} (hd : Injective d)
    (hs : (∑ i, d i) ≤ ground N + e) (j : Fin N) : d j ≤ N - 1 + e := by
  obtain ⟨u, hu, hset, hsum⟩ := sorted_exponents hd
  obtain ⟨i, hi⟩ : d j ∈ Set.range u := hset.symm ▸ ⟨j,rfl⟩
  cases N with
  | zero => exact Fin.elim0 j
  | succ N =>
    have hmax : u i ≤ u (Fin.last N) := hu.monotone (Fin.le_last i)
    rw [← hsum, Fin.sum_univ_castSucc, ground, Fin.sum_univ_castSucc] at hs
    have hsum' : (∑ k : Fin N, (k.castSucc : Fin (N+1)).val) ≤
        ∑ k : Fin N, u k.castSucc :=
      sum_le_sum fun k _ => strictMono_nat_ge hu _
    simp only [Fin.val_last] at hs
    omega

private def alt {N : ℕ} (p : Poly N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)), MvPolynomial.rename σ p = (σ.sign : ℝ) • p

private lemma alt_coeff {N : ℕ} {p : Poly N} (hp : alt p) (σ : Equiv.Perm (Fin N))
    (d : Exponents N) : p.coeff (d.mapDomain σ) = (σ.sign : ℝ) * p.coeff d := by
  have h := congrArg (MvPolynomial.coeff (d.mapDomain σ)) (hp σ)
  rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at h
  have hsg : σ.sign * σ.sign = 1 := by
    conv_lhs => rhs; rw [← Equiv.Perm.sign_inv σ]
    rw [← Equiv.Perm.sign_mul]
    simp
  have hs : (σ.sign : ℝ) * (σ.sign : ℝ) = 1 := by
    have h := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hsg
    simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using h
  rw [h, ← mul_assoc, hs, one_mul]

private lemma alt_coeff_zero {N : ℕ} {p : Poly N} (hp : alt p) {d : Exponents N}
    (hd : ¬ Injective d) : p.coeff d = 0 := by
  obtain ⟨i,j,heq,hij⟩ := Function.not_injective_iff.mp hd
  have hmap : d.mapDomain (Equiv.swap i j) = d := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
    by_cases hi : k = i
    · subst k
      simpa using heq.symm
    by_cases hj : k = j
    · subst k
      simpa using heq
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := alt_coeff hp (Equiv.swap i j) d
  rw [hmap, Equiv.Perm.sign_swap hij] at h
  norm_num at h
  linarith

private def pSum (N k : ℕ) : Poly N := ∑ i : Fin N, MvPolynomial.X i ^ k

private def downAt {N : ℕ} (i : Fin N) (k : ℕ) : Poly N →ₗ[ℝ] Poly N :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap ∘ₗ
    Finsupp.lcomapDomain (R := ℝ) (M := ℝ) (fun d : Exponents N => d + Finsupp.single i k)
      (add_left_injective (Finsupp.single i k)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private def down (N k : ℕ) : Poly N →ₗ[ℝ] Poly N := ∑ i : Fin N, downAt i k

private lemma coeff_down {N k : ℕ} (p : Poly N) (d : Exponents N) :
    (down N k p).coeff d = ∑ i : Fin N, p.coeff (d + Finsupp.single i k) := by
  simp only [down, LinearMap.sum_apply, MvPolynomial.coeff_sum]
  exact sum_congr rfl fun _ _ => rfl

private lemma alt_mul_pSum {N k : ℕ} {p : Poly N} (hp : alt p) :
    alt (pSum N k * p) := by
  intro σ
  have hsym : MvPolynomial.rename σ (pSum N k) = pSum N k := by
    simp only [pSum, map_sum, map_pow, MvPolynomial.rename_X]
    exact Fintype.sum_equiv σ (fun i => (MvPolynomial.X (σ i) : Poly N) ^ k)
      (fun i => MvPolynomial.X i ^ k) (fun _ => rfl)
  rw [map_mul, hsym, hp σ, mul_smul_comm]

private lemma alt_down {N k : ℕ} {p : Poly N} (hp : alt p) : alt (down N k p) := by
  intro σ
  ext d
  let d' : Exponents N := d.mapDomain σ.symm
  have hd : d'.mapDomain σ = d := by
    ext i
    simp [d', Finsupp.mapDomain_equiv_apply]
  nth_rw 1 [← hd]
  rw [MvPolynomial.coeff_rename_mapDomain _ σ.injective, MvPolynomial.coeff_smul, smul_eq_mul,
    coeff_down, coeff_down, mul_sum]
  let f (i : Fin N) := (σ.sign : ℝ) * p.coeff (d + Finsupp.single i k)
  change _ = ∑ i, f i
  rw [← Fintype.sum_equiv σ (fun i => f (σ i)) f (fun _ => rfl)]
  refine sum_congr rfl fun i _ => ?_
  change _ = (σ.sign : ℝ) * p.coeff (d + Finsupp.single (σ i) k)
  rw [← Equiv.Perm.sign_symm σ, ← alt_coeff hp σ.symm, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, σ.symm_apply_apply]


private lemma coeff_mul_pSum {N k : ℕ} (p : Poly N) (d : Exponents N) :
    (pSum N k * p).coeff d =
      ∑ i : Fin N, if k ≤ d i then p.coeff (d-Finsupp.single i k) else 0 := by
  simp only [pSum, sum_mul, MvPolynomial.coeff_sum, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial_mul', one_mul, Finsupp.single_le_iff]

/-- Lowering and raising a power commute in different variables. -/
private lemma down_comm_coeff {N k l : ℕ} (p : Poly N) (d : Exponents N) :
    (down N k (pSum N l * p)).coeff d - (pSum N l * down N k p).coeff d =
      ∑ i : Fin N, if d i < l ∧ l ≤ d i + k then
        p.coeff (d + Finsupp.single i k - Finsupp.single i l) else 0 := by
  classical
  simp only [coeff_down, coeff_mul_pSum]
  have H (i : Fin N) :
      (if l ≤ d i then ∑ j : Fin N, p.coeff (d-Finsupp.single i l+Finsupp.single j k) else 0) =
        ∑ j : Fin N, if l ≤ d i then p.coeff (d-Finsupp.single i l+Finsupp.single j k) else 0 := by
    split_ifs <;> simp
  simp_rw [H]
  rw [sum_comm (f := fun i j : Fin N => if l ≤ d i then p.coeff (d-Finsupp.single i l+Finsupp.single j k) else 0),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    by_cases h : l ≤ d i
    · have hs : d + Finsupp.single i k - Finsupp.single i l = d - Finsupp.single i l + Finsupp.single i k := by
        ext t
        by_cases ht : i = t
        · subst t
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simp [ht]
      rw [if_pos h, if_pos (by omega : l ≤ d i + k), hs, sub_self, if_neg (by omega)]
    · simp [h]
      split_ifs <;> simp_all
  · intro j _ hji
    have hs : d + Finsupp.single i k - Finsupp.single j l = d - Finsupp.single j l + Finsupp.single i k := by
      ext t
      by_cases ht : i = t
      · subst t
        simp [hji]
      · simp [ht]
    have hz : (Finsupp.single i k : Exponents N) j = 0 :=
      Finsupp.single_eq_of_ne hji
    simp [Finsupp.add_apply, hz, hs]
  · simp

private lemma card_small_exponents {N k : ℕ} {d : Exponents N} (hd : Injective d)
    (h : ∀ a < k, a ∈ Set.range d) :
    (∑ i : Fin N, if d i < k then (1 : ℝ) else 0) = k := by
  classical
  let s := (univ : Finset (Fin N)).filter (fun i : Fin N => d i < k)
  have heq : s.image d = range k := by
    ext a
    simp only [s, mem_image, mem_filter, mem_univ, true_and, mem_range]
    refine ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun ha => ?_⟩
    obtain ⟨i, rfl⟩ := h a ha
    exact ⟨i, ha, rfl⟩
  have hc : s.card = k := by rw [← card_image_of_injective s hd, heq, card_range]
  rw [← sum_filter, sum_const]
  change s.card • (1 : ℝ) = _
  simp [hc]

/-- In low degree every sufficiently small exponent is occupied, so the boundary
term in the commutator is scalar. -/
private lemma down_comm {N k l e : ℕ} {p : Poly N} (hp : alt p)
    (hh : p.IsHomogeneous (ground N + e)) (h : e+max k l ≤ N) :
    down N k (pSum N l * p) = pSum N l * down N k p + (if k=l then (k : ℝ) else 0) • p := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul, add_comm, ← sub_eq_iff_eq_add]
  rw [down_comm_coeff]
  by_cases hd : Injective d
  · by_cases hkl : k = l
    · subst l
      simp only [if_true]
      have hterm (i : Fin N) : d + Finsupp.single i k - Finsupp.single i k = d := add_tsub_cancel_right _ _
      simp_rw [hterm]
      by_cases hz : p.coeff d = 0
      · simp [hz]
      · have he := hh hz
        rw [weight_one_degree, Finsupp.degree_eq_sum] at he
        have hcount := card_small_exponents (k := k) hd fun a ha =>
          low_in_range hd he.le (by omega : a + e < N)
        have hsum :
            (∑ i : Fin N, if d i < k ∧ k ≤ d i+k then p.coeff d else 0) =
              (∑ i : Fin N, if d i < k then (1 : ℝ) else 0) * p.coeff d := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          simp [ite_mul]
        rw [hsum, hcount]
    · rw [if_neg hkl, zero_mul]
      apply sum_eq_zero
      intro i _
      split_ifs with hi <;> try rfl
      let d' := d + Finsupp.single i k - Finsupp.single i l
      by_contra hn
      have hinj : Injective d' := by
        by_contra hn'
        exact hn (alt_coeff_zero hp hn')
      have he := hh hn
      rw [weight_one_degree, Finsupp.degree_eq_sum] at he
      obtain ⟨j, hj⟩ := low_in_range hinj he.le (show d i + e < N by omega)
      have hd' (j : Fin N) (hj : i ≠ j) : d' j = d j := by simp [d', hj]
      by_cases hij : i = j
      · subst j
        simp only [d', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hj
        omega
      · rw [hd' j hij] at hj
        exact hij (hd hj.symm)
  · have heP : alt (pSum N l * p) := alt_mul_pSum hp
    have h1 := alt_coeff_zero (alt_down (k := k) heP) hd
    have h2 := alt_coeff_zero (alt_mul_pSum (k := l) (alt_down (k := k) hp)) hd
    rw [← down_comm_coeff, h1, h2, alt_coeff_zero hp hd, sub_self, mul_zero]


private def powers {N : ℕ} (d : Fin N → ℕ) : Exponents N :=
  Finsupp.equivFunOnFinite.symm d

private lemma powers_apply {N : ℕ} (d : Fin N → ℕ) (i : Fin N) : powers d i = d i := by
  simp [powers]

private lemma powers_single_sum {N : ℕ} (d : Fin N → ℕ) :
    (∑ i, Finsupp.single i (d i)) = powers d := by
  classical
  ext i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, powers_apply]

private lemma prod_variables {N : ℕ} (d : Fin N → ℕ) :
    (∏ i : Fin N, (MvPolynomial.X i : Poly N) ^ d i) =
      MvPolynomial.monomial (powers d) 1 := by
  simp_rw [MvPolynomial.X_pow_eq_monomial]
  have h (s : Finset (Fin N)) :
      (∏ i ∈ s, (MvPolynomial.monomial (Finsupp.single i (d i)) (1 : ℝ))) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (d i)) 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => simp [hi, ih, MvPolynomial.monomial_mul]
  rw [h, powers_single_sum]

private def vacuum (N : ℕ) : Poly N :=
  (Matrix.of fun i j : Fin N => MvPolynomial.X i ^ j.rev.val).det

private lemma vacuum_alt (N : ℕ) : alt (vacuum N) := by
  intro σ
  rw [vacuum, AlgHom.map_det]
  have heq : (MvPolynomial.rename (R := ℝ) σ).mapMatrix
      (Matrix.of fun i j : Fin N => MvPolynomial.X i ^ j.rev.val) =
      (Matrix.of fun i j : Fin N => MvPolynomial.X i ^ j.rev.val).submatrix σ id := by
    ext i j
    simp
  rw [heq, Matrix.det_permute, Algebra.smul_def]
  rfl

private lemma det_by_row {N : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin N) (Fin N) R) :
    M.det = ∑ σ : Equiv.Perm (Fin N), (σ.sign : R) * ∏ i : Fin N, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private lemma vacuum_sum (N : ℕ) :
    vacuum N = ∑ σ : Equiv.Perm (Fin N),
      MvPolynomial.monomial (powers (fun i => (σ i).rev.val)) (σ.sign : ℝ) := by
  rw [vacuum, det_by_row]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [prod_variables]
  change MvPolynomial.C (σ.sign : ℝ) * _ = _
  rw [MvPolynomial.C_mul_monomial, mul_one]

private lemma vacuum_hom (N : ℕ) : (vacuum N).IsHomogeneous (ground N) := by
  rw [vacuum_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  apply MvPolynomial.isHomogeneous_monomial
  simp only [Finsupp.degree_eq_sum, powers_apply, ground]
  exact Fintype.sum_equiv (σ.trans Fin.revPerm) _ _ (fun _ => rfl)

private def pairingWith {N : ℕ} (q : Poly N) : Poly N →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun d : Exponents N => q.coeff d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private def pairing {N : ℕ} (p q : Poly N) : ℝ := pairingWith q p

private lemma pairing_sum {N : ℕ} (p q : Poly N) :
    pairing p q = ∑ d ∈ p.support, p.coeff d * q.coeff d := by
  simp only [pairing, pairingWith, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.linearCombination_apply, smul_eq_mul]
  rfl

private lemma pairing_comm {N : ℕ} (p q : Poly N) : pairing p q = pairing q p := by
  classical
  rw [pairing_sum, pairing_sum]
  calc
    _ = ∑ d ∈ p.support ∪ q.support, p.coeff d * q.coeff d := by
      refine sum_subset (f := fun d => p.coeff d * q.coeff d) subset_union_left ?_
      intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    _ = ∑ d ∈ p.support ∪ q.support, q.coeff d * p.coeff d :=
      sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      exact (sum_subset (f := fun d => q.coeff d * p.coeff d) subset_union_right (by
        intro d _ hd
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul])).symm

private lemma pairing_monomial {N : ℕ} (d : Exponents N) (c : ℝ) (q : Poly N) :
    pairing (MvPolynomial.monomial d c) q = c * q.coeff d := by
  change Finsupp.linearCombination ℝ (fun d => q.coeff d) (Finsupp.single d c) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

private lemma pairing_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Poly N) (q : Poly N) :
    pairing (∑ i ∈ s, f i) q = ∑ i ∈ s, pairing (f i) q :=
  map_sum (pairingWith q) _ _

private lemma pairing_smul_right {N : ℕ} (p q : Poly N) (c : ℝ) :
    pairing p (c • q) = c * pairing p q := by
  rw [pairing_comm p, pairing_comm p]
  exact (pairingWith p).map_smul c q

private lemma pairing_adjoint {N k : ℕ} (p q : Poly N) :
    pairing (pSum N k * p) q = pairing p (down N k q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simp only [pSum, sum_mul, pairing_finset_sum, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, pairing_monomial, coeff_down, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by rw [add_comm]
  | add p₁ p₂ h₁ h₂ =>
    rw [mul_add]
    change pairingWith q (_ + _) = pairingWith (down N k q) (p₁ + p₂)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

private lemma sign_sq {N : ℕ} (σ : Equiv.Perm (Fin N)) : (σ.sign : ℝ) ^ 2 = 1 := by
  have h : σ.sign * σ.sign = 1 := by
    conv_lhs => rhs; rw [← Equiv.Perm.sign_inv σ]
    rw [← Equiv.Perm.sign_mul]
    simp
  rw [pow_two]
  have hh := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h
  simpa only [Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using hh

private lemma vacuum_norm (N : ℕ) : pairing (vacuum N) (vacuum N) = N.factorial := by
  classical
  nth_rw 1 [vacuum_sum]
  rw [pairing_finset_sum]
  simp only [pairing_monomial]
  have hcoef (σ : Equiv.Perm (Fin N)) :
      (vacuum N).coeff (powers (fun i => (σ i).rev.val)) = (σ.sign : ℝ) := by
    rw [vacuum_sum, MvPolynomial.coeff_sum, sum_eq_single σ]
    · simp
    · intro τ _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      apply hne
      ext i
      have hh := DFunLike.congr_fun h i
      simp only [powers_apply] at hh
      exact congrArg Fin.val (Fin.rev_injective (Fin.ext hh))
    · simp
  simp only [hcoef, ← pow_two, sign_sq]
  simp [Fintype.card_perm]

private lemma down_vacuum (N k : ℕ) : down N (k+1) (vacuum N) = 0 := by
  classical
  ext d
  change (down N (k+1) (vacuum N)).coeff d = 0
  by_cases hd : Injective d
  · rw [coeff_down]
    apply sum_eq_zero
    intro i _
    by_contra hn
    have hh := vacuum_hom N hn
    rw [weight_one_degree] at hh
    rw [map_add] at hh
    change d.degree + (Finsupp.single i (k+1)).degree = ground N at hh
    rw [Finsupp.degree_single, Finsupp.degree_eq_sum] at hh
    have hg := injective_sum_ge hd
    omega
  · exact alt_coeff_zero (alt_down (vacuum_alt N)) hd

private def modeDegree (μ : Multiset ℕ) : ℕ := (μ.map fun k => k+1).sum

private def state (N : ℕ) (μ : Multiset ℕ) : Poly N :=
  (μ.map fun k => pSum N (k+1)).prod * vacuum N

private lemma state_zero (N : ℕ) : state N 0 = vacuum N := by simp [state]

private lemma state_cons (N k : ℕ) (μ : Multiset ℕ) :
    state N (k ::ₘ μ) = pSum N (k+1) * state N μ := by
  simp [state, mul_assoc]

private lemma modeDegree_cons (k : ℕ) (μ : Multiset ℕ) :
    modeDegree (k ::ₘ μ) = modeDegree μ + (k+1) := by
  simp [modeDegree, add_comm]

private lemma state_alt (N : ℕ) (μ : Multiset ℕ) : alt (state N μ) := by
  induction μ using Multiset.induction_on with
  | empty => rw [state_zero]; exact vacuum_alt N
  | cons k μ ih => rw [state_cons]; exact alt_mul_pSum ih

private lemma state_hom (N : ℕ) (μ : Multiset ℕ) :
    (state N μ).IsHomogeneous (ground N + modeDegree μ) := by
  induction μ using Multiset.induction_on with
  | empty => simpa [state_zero, modeDegree] using vacuum_hom N
  | cons k μ ih =>
    rw [state_cons, modeDegree_cons, ← add_assoc, add_comm _ (k+1)]
    refine MvPolynomial.IsHomogeneous.mul ?_ ih
    apply MvPolynomial.IsHomogeneous.sum
    exact fun i _ => MvPolynomial.isHomogeneous_X_pow i _

private lemma down_state (N k : ℕ) (μ : Multiset ℕ) (h : modeDegree μ + (k+1) ≤ N) :
    down N (k+1) (state N μ) = ((k+1 : ℝ) * (μ.count k)) • state N (μ.erase k) := by
  classical
  induction μ using Multiset.induction_on with
  | empty => simp [state_zero, down_vacuum]
  | cons l μ ih =>
    rw [modeDegree_cons] at h
    rw [state_cons, down_comm (state_alt N μ) (state_hom N μ) (by omega),
      ih (by omega), mul_smul_comm]
    by_cases hkl : k = l
    · subst l
      rw [Multiset.count_cons_self, Multiset.erase_cons_head, if_pos rfl]
      by_cases hk : k ∈ μ
      · rw [← state_cons, Multiset.cons_erase hk, ← add_smul]
        congr 1
        push_cast
        ring
      · simp [Multiset.count_eq_zero_of_notMem hk]
    · have hne : k+1 ≠ l+1 := by omega
      rw [Multiset.count_cons_of_ne hkl, Multiset.erase_cons_tail μ (Ne.symm hkl), if_neg hne,
        zero_smul, add_zero, state_cons]

private def modeNorm (μ : Multiset ℕ) : ℝ :=
  ∏ k ∈ μ.toFinset, ((k+1 : ℝ) ^ μ.count k * ((μ.count k).factorial : ℝ))

private lemma modeNorm_cons (k : ℕ) (μ : Multiset ℕ) :
    modeNorm (k ::ₘ μ) = (((k+1 : ℝ) * ((μ.count k : ℝ) + 1))) * modeNorm μ := by
  classical
  unfold modeNorm
  rw [Multiset.toFinset_cons]
  have hprod :
      (∏ j ∈ μ.toFinset, ((j+1 : ℝ) ^ μ.count j * ((μ.count j).factorial : ℝ))) =
      ∏ j ∈ insert k μ.toFinset, ((j+1 : ℝ) ^ μ.count j * ((μ.count j).factorial : ℝ)) := by
    exact prod_subset (subset_insert _ _) (fun j _ hj' => by
      simp [Multiset.count_eq_zero_of_notMem (fun hj'' => hj' (Multiset.mem_toFinset.mpr hj''))])
  have hh : (∏ j ∈ insert k μ.toFinset, if j = k then
      ((k+1 : ℝ) * ((μ.count k : ℝ) + 1)) else 1) =
      ((k+1 : ℝ) * ((μ.count k : ℝ) + 1)) := by simp
  rw [hprod, ← hh, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst j
    rw [if_pos rfl, Multiset.count_cons_self, pow_succ, Nat.factorial_succ]
    push_cast
    ring
  · simp [hj, Multiset.count_cons_of_ne hj]

private lemma state_pairing (N : ℕ) (μ ν : Multiset ℕ)
    (h : modeDegree μ + modeDegree ν ≤ N) :
    pairing (state N μ) (state N ν) =
      if μ = ν then (N.factorial : ℝ) * modeNorm μ else 0 := by
  classical
  induction μ using Multiset.induction_on generalizing ν with
  | empty =>
    cases ν using Multiset.induction_on with
    | empty => simp [state_zero, vacuum_norm, modeNorm]
    | cons k ν =>
      rw [pairing_comm, state_cons, pairing_adjoint, state_zero, down_vacuum]
      simp only [Multiset.zero_ne_cons, if_false]
      rw [pairing_comm]
      exact (pairingWith _).map_zero
  | cons k μ ih =>
    have hk : modeDegree ν + (k+1) ≤ N := by rw [modeDegree_cons] at h; omega
    rw [state_cons, pairing_adjoint, down_state N k ν hk, pairing_smul_right]
    by_cases hkn : k ∈ ν
    · have hν : ν = k ::ₘ ν.erase k := (Multiset.cons_erase hkn).symm
      have hwt : modeDegree ν = modeDegree (ν.erase k) + (k+1) := by
        conv_lhs => rw [hν]
        exact modeDegree_cons _ _
      rw [ih _ (by rw [modeDegree_cons, hwt] at h; omega)]
      by_cases he : μ = ν.erase k
      · have hv : k ::ₘ μ = ν := by rw [he, Multiset.cons_erase hkn]
        rw [if_pos he, if_pos hv, modeNorm_cons]
        have hc : (ν.count k : ℝ) = (μ.count k : ℝ) + 1 := by rw [← hv, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
        rw [hc]
        ring
      · have hv : k ::ₘ μ ≠ ν := by
          intro h'
          apply he
          rw [← h', Multiset.erase_cons_head]
        simp [he, hv]
    · have hv : k ::ₘ μ ≠ ν := by
        intro h'
        apply hkn
        rw [← h']
        exact Multiset.mem_cons_self _ _
      simp [Multiset.count_eq_zero_of_notMem hkn, hv]

/-! ## The alternant factorization -/

private lemma A_sub : A * (1 - PowerSeries.X^2) = B := by
  have h := bin_add (-1/2) (1 : ℝ)
  rw [show (-1/2 : ℝ) + 1 = 1/2 by norm_num, bin_one] at h
  simp only [A, B, evenSeries, h,
    ← PowerSeries.coe_substAlgHom (.X_pow (by decide : (2 : ℕ) ≠ 0)), map_mul, map_sub, map_one]
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X (.X_pow (by decide))]

private def ev {N : ℕ} (i : Fin N) : PowerSeries ℝ →+* PowerSeries (Poly N) :=
  (PowerSeries.rescale (MvPolynomial.X i)).comp (PowerSeries.map MvPolynomial.C)

private def z {N : ℕ} (i : Fin N) : PowerSeries (Poly N) :=
  PowerSeries.C (MvPolynomial.X i) * PowerSeries.X

private lemma ev_X {N : ℕ} (i : Fin N) : ev i PowerSeries.X = z i := by
  simp [ev, z, PowerSeries.rescale_X]

private lemma ev_C {N : ℕ} (i : Fin N) (c : ℝ) :
    ev i (PowerSeries.C c) = PowerSeries.C (MvPolynomial.C c) := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp [ev, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  · simp [ev, PowerSeries.coeff_rescale, PowerSeries.coeff_C, hn]

private lemma coeff_ev {N : ℕ} (i : Fin N) (p : PowerSeries ℝ) (d : ℕ) :
    PowerSeries.coeff d (ev i p) =
      MvPolynomial.C (PowerSeries.coeff d p) * MvPolynomial.X i ^ d := by
  simp [ev, PowerSeries.coeff_rescale, PowerSeries.coeff_map, mul_comm]

private lemma z_ne_zero {N : ℕ} (i : Fin N) : z i ≠ 0 := by
  apply mul_ne_zero
  · intro hn
    have := congrArg PowerSeries.constantCoeff hn
    simp [MvPolynomial.X_ne_zero] at this
  · exact PowerSeries.X_ne_zero

private def wedge (N : ℕ) : PowerSeries (Poly N) :=
  (Matrix.of fun i j : Fin N => ev i (col N j)).det

private lemma wedge_eq_raw (N : ℕ) :
    wedge N = (Matrix.of fun i j : Fin N => ev i (rawCol N j)).det := by
  classical
  let R : Matrix (Fin N) (Fin N) (PowerSeries (Poly N)) :=
    of fun i j => ev i (rawCol N j)
  let T : Matrix (Fin N) (Fin N) (PowerSeries (Poly N)) :=
    of fun i j => if i ≤ j then PowerSeries.C
      (MvPolynomial.C (PowerSeries.coeff (j.val-i.val) B)) else 0
  have hT : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp [T, coeff_B, b_zero]
    · intro i j hij
      change j < i at hij
      simp [T, not_le.mpr hij]
  have hRT : (Matrix.of fun i j : Fin N => ev i (col N j)) = R * T := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, col, map_sum, map_mul, ev_C, Matrix.mul_apply, R, T]
    rw [← sum_range_reflect _ (j.val+1)]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter]
    have hs : ((univ : Finset (Fin N)).filter fun k : Fin N => k ≤ j).map
        ⟨Fin.val, Fin.val_injective⟩ = range (j.val+1) := by
      ext k
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact Nat.lt_succ_of_le hi
      · intro hk
        exact ⟨⟨k, hk.trans_le j.isLt⟩, Nat.le_of_lt_succ hk, rfl⟩
    rw [← hs, sum_map]
    refine sum_congr rfl fun k hk => ?_
    have h : k.val ≤ j.val := (mem_filter.mp hk).2
    have h₁ : j.val+1-1-k.val = j.val-k.val := by omega
    have h₂ : j.val-(j.val-k.val) = k.val := by omega
    simp only [Function.Embedding.coeFn_mk]
    rw [h₁, h₂, mul_comm]
  rw [wedge, hRT, det_mul, hT, mul_one]

private def cheb (R : Type*) [Ring R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.X
  | n+2 => Polynomial.X * cheb R (n+1) - cheb R n

private lemma cheb_monic_deg {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (cheb R n).Monic ∧ (cheb R n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb, Polynomial.monic_X]
  | more n h h' =>
    have hnd := Polynomial.natDegree_X_mul h'.1.ne_zero
    rw [h'.2] at hnd
    have hlt : (cheb R n).natDegree < (Polynomial.X * cheb R (n+1)).natDegree := by
      rw [h.2, hnd]
      omega
    exact ⟨(Polynomial.monic_X.mul h'.1).sub_of_left
      (Polynomial.degree_lt_degree (by exact_mod_cast hlt)),
      (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hnd⟩

private lemma cheb_eval {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (n : ℕ) :
    x^n * ((1-x^2) * (cheb K n).eval (x+x⁻¹)) = 1-x^(2*n+2) := by
  have h : x * (x+x⁻¹) = 1+x^2 := by rw [mul_add, mul_inv_cancel₀ hx, add_comm, pow_two]
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one =>
    rw [cheb, Polynomial.eval_X, pow_one, ← mul_left_comm, h]
    ring
  | more n hn hn' =>
    calc
      _ = (x*(x+x⁻¹)) * (x^(n+1) * ((1-x^2)*(cheb K (n+1)).eval (x+x⁻¹))) -
            x^2 * (x^n * ((1-x^2)*(cheb K n).eval (x+x⁻¹))) := by
        simp only [cheb, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, pow_add]
        ring
      _ = _ := by
        rw [h, hn, hn']
        rw [show 2*(n+1)+2 = (2*n+2)+2 by omega, show 2*(n+2)+2 = (2*n+2)+4 by omega]
        simp only [pow_add]
        ring

private lemma alternant_factor_field {K : Type*} [Field K] {N : ℕ}
    (x c d : Fin N → K) (hx : ∀ i, x i ≠ 0) (hd : ∀ i, c i * (1-x i^2) = d i) :
    (Matrix.of fun i j : Fin N => c i * (x i^j.rev.val - x i^(N+1+j.val))).det =
      (Matrix.of fun i j : Fin N => x i^j.rev.val).det *
        (∏ i : Fin N, d i) * (∏ i : Fin N, ∏ j ∈ Ioi i, (1-x i*x j)) := by
  classical
  let Y : Fin N → K := fun i => x i + (x i)⁻¹
  have hc : (Matrix.of fun i j : Fin N => c i * (x i^j.rev.val - x i^(N+1+j.val))) =
      Matrix.of (fun i j => (d i * x i^(N-1)) * (cheb K j.val).eval (Y i)) := by
    apply Matrix.ext
    intro i j
    have h := cheb_eval (x i) (hx i) j.val
    have hi : j.rev.val + j.val = N-1 := by simp [Fin.val_rev]; omega
    have hj : j.rev.val + (2*j.val+2) = N+1+j.val := by omega
    simp only [Matrix.of_apply]
    rw [← hj, pow_add (x i) j.rev.val, ← mul_one_sub, ← h, ← hi, pow_add, ← hd i]
    dsimp [Y]
    ring
  rw [hc]
  change (Matrix.of fun i j : Fin N => (d i * x i^(N-1)) *
    (Matrix.of fun a b : Fin N => (cheb K b.val).eval (Y a)) i j).det = _
  rw [Matrix.det_mul_column,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
    (fun j => (cheb_monic_deg j.val).2) (fun j => (cheb_monic_deg j.val).1),
    Matrix.det_vandermonde]
  have hdiff (i j : Fin N) : Y j - Y i = ((x j)⁻¹ - (x i)⁻¹) * (1 - x i*x j) := by
    dsimp [Y]
    field_simp [hx]
    ring
  simp_rw [hdiff, Finset.prod_mul_distrib]
  have hv : (Matrix.of fun i j : Fin N => x i^j.rev.val).det =
      (∏ i : Fin N, x i^(N-1)) * (Matrix.vandermonde fun i => (x i)⁻¹).det := by
    rw [← Matrix.det_mul_column (fun i => x i^(N-1))]
    congr 1
    apply Matrix.ext
    intro i j
    have h : j.rev.val+j.val = N-1 := by simp [Fin.val_rev]; omega
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, inv_pow]
    rw [← h, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ (hx i))]
  rw [hv, Matrix.det_vandermonde]
  ring

private def squeeze (N : ℕ) : PowerSeries (Poly N) :=
  (∏ i : Fin N, PowerSeries.rescale (MvPolynomial.X i ^ 2)
    (PowerSeries.map MvPolynomial.C (bin (1/2)))) *
    ∏ i : Fin N, ∏ j ∈ Ioi i,
      (1 - PowerSeries.C (MvPolynomial.X i * MvPolynomial.X j) * PowerSeries.X)

set_option maxHeartbeats 1500000 in
private lemma wedge_factor (N : ℕ) :
    wedge N = (PowerSeries.C (vacuum N) * PowerSeries.X^(ground N)) *
      (squeeze N).subst (PowerSeries.X^2) := by
  classical
  let S := PowerSeries (Poly N)
  let K := FractionRing S
  let φ : S →+* K := algebraMap S K
  rw [wedge_eq_raw]
  have hm : (Matrix.of fun i j : Fin N => ev i (rawCol N j)) =
      Matrix.of (fun i j : Fin N => ev i A * (z i^j.rev.val - z i^(N+1+j.val))) := by
    apply Matrix.ext
    intro i j
    simp [rawCol, ev_X, Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  rw [hm]
  have hdet :
      (Matrix.of fun i j : Fin N => ev i A * (z i^j.rev.val - z i^(N+1+j.val))).det =
        (Matrix.of fun i j : Fin N => z i^j.rev.val).det *
          (∏ i : Fin N, ev i B) * (∏ i : Fin N, ∏ j ∈ Ioi i, (1-z i*z j)) := by
    apply IsFractionRing.injective S K
    have h := alternant_factor_field (fun i : Fin N => φ (z i))
      (fun i => φ (ev i A)) (fun i => φ (ev i B))
      (fun i => by
        intro hi
        exact z_ne_zero i (IsFractionRing.injective S K (hi.trans (map_zero φ).symm))) (fun i => by
        have h' := congrArg (fun p => φ (ev i p)) A_sub
        simpa [ev_X] using h')
    have map_of (f : Fin N → Fin N → S) :
        (algebraMap S K).mapMatrix (Matrix.of f) =
          Matrix.of (fun i j => (algebraMap S K) (f i j)) := rfl
    simpa only [map_mul, map_prod, map_sub, map_pow, map_one, RingHom.map_det, map_of] using h
  rw [hdet]
  have h0 :
      (Matrix.of fun i j : Fin N => z i^j.rev.val).det =
        PowerSeries.C (vacuum N) * PowerSeries.X^(ground N) := by
    rw [vacuum, RingHom.map_det]
    have hMat :
        (Matrix.of fun i j : Fin N => z i^j.rev.val) =
        Matrix.of (fun i j : Fin N => PowerSeries.X^j.rev.val *
           (PowerSeries.C.mapMatrix (Matrix.of (fun i j : Fin N =>
             MvPolynomial.X i ^ j.rev.val))) i j) := by
      ext i j
      simp [z, mul_pow, mul_comm]
    rw [hMat, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum, mul_comm]
    congr 2
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [h0, mul_assoc]
  congr 1
  let sub : PowerSeries (Poly N) →ₐ[Poly N] PowerSeries (Poly N) :=
    PowerSeries.substAlgHom (.X_pow (by decide : (2 : ℕ) ≠ 0))
  rw [← PowerSeries.coe_substAlgHom (.X_pow (by decide : (2 : ℕ) ≠ 0))]
  change _ = sub (squeeze N)
  have happly (f : PowerSeries (Poly N)) :
      sub f = f.subst (PowerSeries.X^2) := by
    exact congrFun (PowerSeries.coe_substAlgHom (.X_pow (by decide : (2 : ℕ) ≠ 0))) f
  simp only [squeeze, map_mul, map_prod, map_sub, map_one]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply prod_congr rfl
    intro i _
    apply PowerSeries.ext
    intro m
    have hsub := PowerSeries.coeff_subst_X_pow (R := Poly N) (S := Poly N)
      (by decide : (2 : ℕ) ≠ 0)
      (PowerSeries.rescale ((MvPolynomial.X i)^2) (PowerSeries.map MvPolynomial.C (bin (1/2)))) m
    change PowerSeries.coeff m (ev i B) = _
    rw [happly, hsub, coeff_ev, coeff_B]
    split_ifs with h
    · simp [PowerSeries.coeff_rescale, PowerSeries.coeff_map, b, ← pow_mul,
        Nat.mul_div_cancel' h, mul_comm]
    · simp
  · apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    have hsx : sub PowerSeries.X = (PowerSeries.X : PowerSeries (Poly N))^2 :=
      (happly _).trans (PowerSeries.subst_X (.X_pow (by decide : (2 : ℕ) ≠ 0)))
    have hsc (u : Poly N) : sub (PowerSeries.C u) = PowerSeries.C u :=
      (happly _).trans (PowerSeries.subst_C u)
    simp only [hsc, hsx, z, pow_two]
    ring

private lemma coeff_wedge (N w : ℕ) (d : Exponents N) :
    (PowerSeries.coeff w (wedge N)).coeff d =
      if d.degree = w then
        (Matrix.of fun i j : Fin N => PowerSeries.coeff (d i) (col N j)).det else 0 := by
  classical
  let g (σ : Equiv.Perm (Fin N)) (f : Exponents N) :=
    ∏ i : Fin N, PowerSeries.coeff (f i) (col N (σ i))
  have hg (σ : Equiv.Perm (Fin N)) :
      (PowerSeries.coeff w (∏ i : Fin N, ev i (col N (σ i)))).coeff d =
        if d.degree = w then g σ d else 0 := by
    rw [PowerSeries.coeff_prod, MvPolynomial.coeff_sum]
    simp only [coeff_ev, prod_mul_distrib, ← map_prod, prod_variables]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    have heq (f : Exponents N) : powers (fun i => f i) = d ↔ f = d := by
      have hh : powers (fun i => f i) = f := by ext i; simp [powers_apply]
      rw [hh]
    simp_rw [heq]
    by_cases h : d.degree = w
    · rw [if_pos h, sum_eq_single d]
      · simp [g]
      · intro f _ hne
        simp [hne]
      · intro hf
        exact (hf (by simpa [mem_finsuppAntidiag, Finsupp.degree_eq_sum] using h)).elim
    · rw [if_neg h]
      apply sum_eq_zero
      intro f hf
      have hne : f ≠ d := by
        rintro rfl
        exact h (by simpa [mem_finsuppAntidiag, Finsupp.degree_eq_sum] using hf)
      simp [hne]
  rw [wedge, det_by_row, map_sum, MvPolynomial.coeff_sum]
  have hterm (σ : Equiv.Perm (Fin N)) :
      (PowerSeries.coeff w ((σ.sign : PowerSeries (Poly N)) *
        ∏ i : Fin N, ev i (col N (σ i)))).coeff d =
      (σ.sign : ℝ) * (if d.degree = w then g σ d else 0) := by
    rw [show (σ.sign : PowerSeries (Poly N)) = PowerSeries.C (MvPolynomial.C (σ.sign : ℝ)) by simp,
      PowerSeries.coeff_C_mul, MvPolynomial.coeff_C_mul, hg]
  simp only [Matrix.of_apply, hterm]
  split_ifs
  · simp [det_by_row, g]
  · simp


/-! ## The exponential expansion in power sums -/

private abbrev Series (N : ℕ) := PowerSeries (Poly N)

private def geom {R : Type*} [CommRing R] (u : R) : PowerSeries R :=
  PowerSeries.rescale u (PowerSeries.mk 1)

private lemma coeff_geom {R : Type*} [CommRing R] (u : R) (n : ℕ) :
    PowerSeries.coeff n (geom u) = u^n := by simp [geom, PowerSeries.coeff_rescale]

private lemma geom_mul {R : Type*} [CommRing R] (u : R) :
    geom u * (1 - PowerSeries.C u * PowerSeries.X) = 1 := by
  simpa [geom, PowerSeries.rescale_X] using congrArg (PowerSeries.rescale u)
    (PowerSeries.mk_one_mul_one_sub_eq_one R)

private def rootSeries {N : ℕ} (u : Poly N) : Series N :=
  PowerSeries.rescale u (PowerSeries.map MvPolynomial.C (bin (1/2)))

private lemma root_constant {N : ℕ} (u : Poly N) :
    PowerSeries.constantCoeff (rootSeries u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [rootSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_map, pow_zero, one_mul]
  change MvPolynomial.C (b 0) = 1
  simp [b_zero]

private lemma root_sq {N : ℕ} (u : Poly N) :
    (rootSeries u)^2 = 1 - PowerSeries.C u * PowerSeries.X := by
  have hh := bin_add (1/2 : ℝ) (1/2 : ℝ)
  rw [show (1/2 : ℝ)+1/2 = 1 by norm_num, bin_one, ← pow_two] at hh
  have h := congrArg ((PowerSeries.rescale u).comp (PowerSeries.map MvPolynomial.C)) hh
  simpa [rootSeries, PowerSeries.rescale_X] using h.symm

private lemma D_linear {N : ℕ} (u : Poly N) :
    PowerSeries.derivative (Poly N) (1 - PowerSeries.C u * PowerSeries.X) = - PowerSeries.C u := by
  simp [Derivation.leibniz]

private lemma D_root {N : ℕ} (u : Poly N) :
    PowerSeries.derivative (Poly N) (rootSeries u) =
      (PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) * PowerSeries.C u * geom u) * rootSeries u := by
  let f := rootSeries u
  have hf : f ≠ 0 := by
    intro hz
    have h := congrArg PowerSeries.constantCoeff hz
    simp [f, root_constant] at h
  have hd := congrArg (PowerSeries.derivative (Poly N)) (root_sq u)
  rw [D_linear, pow_two, Derivation.leibniz] at hd
  simp only [smul_eq_mul] at hd
  change f * PowerSeries.derivative (Poly N) f + f * PowerSeries.derivative (Poly N) f = - PowerSeries.C u at hd
  apply mul_left_cancel₀ hf
  have hout : f * ((PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) * PowerSeries.C u * geom u) * f) =
      PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) * PowerSeries.C u := by
    calc
      _ = PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) * PowerSeries.C u * (geom u * f^2) := by ring
      _ = _ := by rw [root_sq, geom_mul, mul_one]
  rw [hout]
  have hhalf : PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) + PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) = (-1 : Series N) := by
    rw [← map_add, ← map_add]
    norm_num
  have h2 := calc
    PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) * PowerSeries.C u + PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) * PowerSeries.C u =
        (PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) + PowerSeries.C (MvPolynomial.C (-1/2 : ℝ))) * PowerSeries.C u := by ring
    _ = - PowerSeries.C u := by rw [hhalf, neg_one_mul]
  have hne : (2 : Series N) ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : Series N =>
      MvPolynomial.constantCoeff (PowerSeries.constantCoeff p)) hz
    simp only [map_ofNat, map_zero] at hh
    exact (by norm_num : (2 : ℝ) ≠ 0) hh
  apply mul_left_cancel₀ hne
  simpa only [two_mul] using hd.trans h2.symm

private lemma D_prod {R ι : Type*} [CommRing R] (s : Finset ι) (f g : ι → PowerSeries R)
    (h : ∀ i ∈ s, PowerSeries.derivative R (f i) = g i * f i) :
    PowerSeries.derivative R (∏ i ∈ s, f i) = (∑ i ∈ s, g i) * (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Derivation.leibniz,
      h i (mem_insert_self _ _), ih (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [smul_eq_mul]
    ring

private lemma sum_symmetric {R : Type*} [CommRing R] {N : ℕ}
    (f : Fin N → Fin N → R) (h : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
  classical
  have hsplit (i j : Fin N) : f i j = (if i = j then f i j else 0) +
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, hij.not_gt]
    · simp
    · simp [hji, hji.ne.symm, hji.not_gt]
  have hsum := sum_congr (s₁ := (univ : Finset (Fin N))) rfl fun i _ =>
    sum_congr (s₁ := (univ : Finset (Fin N))) rfl fun j _ => hsplit i j
  rw [hsum]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]
  have hU (i : Fin N) :
      (∑ j, if i < j then f i j else 0) = ∑ j ∈ Ioi i, f i j := by
    rw [← sum_filter]
    congr 1
    ext j
    simp
  simp only [hswap, hU, two_mul, add_assoc]

private def logFactor {N : ℕ} (u : Poly N) : Series N :=
  - PowerSeries.C u * geom u

private lemma coeff_logFactor {N : ℕ} (u : Poly N) (n : ℕ) :
    PowerSeries.coeff n (logFactor u) = -u^(n+1) := by
  simp [logFactor, PowerSeries.coeff_C_mul, coeff_geom, pow_succ']

private def logSeries (N : ℕ) : Series N :=
  PowerSeries.C (MvPolynomial.C (1/2 : ℝ)) * (∑ i : Fin N, logFactor ((MvPolynomial.X i)^2)) +
    ∑ i : Fin N, ∑ j ∈ Ioi i, logFactor (MvPolynomial.X i * MvPolynomial.X j)

set_option maxHeartbeats 800000 in
private lemma coeff_logSeries (N n : ℕ) :
    PowerSeries.coeff n (logSeries N) = MvPolynomial.C (-1/2 : ℝ) * (pSum N (n+1))^2 := by
  simp only [logSeries, PowerSeries.coeff_C_mul, map_add, map_sum, coeff_logFactor]
  let f (i j : Fin N) : Poly N := ((MvPolynomial.X i) * (MvPolynomial.X j))^(n+1)
  have hsym := sum_symmetric f (fun i j => by simp [f, mul_comm])
  have ht : ∑ i, ∑ j, f i j = (pSum N (n+1))^2 := by
    simp [pSum, f, pow_two, Finset.sum_mul_sum, mul_pow]
  rw [ht] at hsym
  have hh : MvPolynomial.C (-1/2 : ℝ) * (2 : Poly N) = -1 := by
    have hC : MvPolynomial.C (2 : ℝ) = (2 : Poly N) := map_ofNat _ _
    rw [← hC, ← map_mul]
    norm_num
  have hn : MvPolynomial.C (-1/2 : ℝ) = -(MvPolynomial.C (1/2 : ℝ) : Poly N) := by
    rw [neg_div, map_neg]
  rw [hsym, mul_add, ← mul_assoc, hh, hn, neg_one_mul]
  simp only [Finset.sum_neg_distrib, f, pow_two, mul_neg, neg_mul]

private lemma D_squeeze (N : ℕ) :
    PowerSeries.derivative (Poly N) (squeeze N) = logSeries N * squeeze N := by
  classical
  let x (i : Fin N) : Poly N := MvPolynomial.X i
  have h₁ (i : Fin N) : PowerSeries.derivative (Poly N) (rootSeries (x i^2)) =
      (PowerSeries.C (MvPolynomial.C (1/2 : ℝ)) * logFactor (x i^2)) * rootSeries (x i^2) := by
    rw [D_root, logFactor, show PowerSeries.C (MvPolynomial.C (-1/2 : ℝ)) = -PowerSeries.C (MvPolynomial.C (1/2 : ℝ)) by rw [neg_div, map_neg, map_neg]]
    ring
  have h₂ (u : Poly N) : PowerSeries.derivative (Poly N) (1 - PowerSeries.C u * PowerSeries.X) =
      logFactor u * (1 - PowerSeries.C u * PowerSeries.X) := by
    rw [D_linear, logFactor, mul_assoc, geom_mul, mul_one]
  have h₃ (i : Fin N) : PowerSeries.derivative (Poly N) (∏ j ∈ Ioi i, (1 - PowerSeries.C (x i*x j) * PowerSeries.X)) =
      (∑ j ∈ Ioi i, logFactor (x i*x j)) * ∏ j ∈ Ioi i, (1 - PowerSeries.C (x i*x j) * PowerSeries.X) :=
    D_prod _ _ _ (fun j _ => h₂ _)
  change PowerSeries.derivative (Poly N) ((∏ i, rootSeries (x i^2)) *
    (∏ i, ∏ j ∈ Ioi i, (1 - PowerSeries.C (x i*x j) * PowerSeries.X))) = _
  rw [Derivation.leibniz,
    D_prod _ _ _ (fun i _ => h₁ i), D_prod _ _ _ (fun i _ => h₃ i)]
  simp only [smul_eq_mul, ← mul_sum, squeeze, logSeries, x, rootSeries]
  ring

private lemma squeeze_constant (N : ℕ) : PowerSeries.constantCoeff (squeeze N) = 1 := by
  change PowerSeries.constantCoeff ((∏ i : Fin N, rootSeries (MvPolynomial.X i ^ 2)) *
    ∏ i : Fin N, ∏ j ∈ Ioi i,
      (1 - PowerSeries.C (MvPolynomial.X i * MvPolynomial.X j) * PowerSeries.X)) = 1
  simp [root_constant]

private def modeScalar (k : ℕ) : ℝ := -1 / (2 * (k+1))

private def modeArg (N k : ℕ) : Poly N := MvPolynomial.C (modeScalar k) * (pSum N (k+1))^2

private def expMode (N k : ℕ) : Series N :=
  (PowerSeries.exp (Poly N)).subst (PowerSeries.C (modeArg N k) * PowerSeries.X^(k+1))

set_option maxHeartbeats 1000000 in
private lemma coeff_expMode (N k d : ℕ) :
    PowerSeries.coeff d (expMode N k) =
      if k+1 ∣ d then MvPolynomial.C ((modeScalar k)^(d/(k+1)) / ((d/(k+1)).factorial : ℝ)) *
        (pSum N (k+1))^(2*(d/(k+1))) else 0 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.C (modeArg N k) * PowerSeries.X^(k+1)) :=
    (PowerSeries.HasSubst.X_pow (by omega : k+1 ≠ 0)).mul_right
  have hpow (m : ℕ) :
      (PowerSeries.C (modeArg N k) * PowerSeries.X^(k+1))^m =
        PowerSeries.monomial ((k+1)*m) ((modeArg N k)^m) := by
    rw [mul_pow, ← pow_mul, ← PowerSeries.C.map_pow, PowerSeries.X_pow_eq,
      ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.monomial_mul_monomial,
      zero_add, mul_one]
  rw [expMode, PowerSeries.coeff_subst' hsub]
  simp only [hpow, PowerSeries.coeff_monomial, smul_eq_mul]
  split_ifs with h
  · rw [finsum_eq_single _ (d/(k+1))]
    · rw [if_pos (Nat.mul_div_cancel' h).symm, PowerSeries.coeff_exp, modeArg,
        mul_pow, ← pow_mul, ← map_pow]
      have hmap : algebraMap ℚ (Poly N) (1 / ((d / (k + 1)).factorial : ℚ)) =
          MvPolynomial.C ((1 : ℝ) / ((d/(k+1)).factorial : ℝ)) := by
        simp
      rw [hmap, ← mul_assoc, ← map_mul]
      congr 2
      ring
    · intro m hm
      have hne : d ≠ (k+1)*m := by
        rintro rfl
        simp at hm
      simp [hne]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro m
    have hne : d ≠ (k+1)*m := by rintro rfl; exact h (dvd_mul_right _ _)
    simp [hne]

private lemma D_expMode (N k : ℕ) :
    PowerSeries.derivative (Poly N) (expMode N k) =
      (PowerSeries.C (MvPolynomial.C (-1/2 : ℝ) * (pSum N (k+1))^2) * PowerSeries.X^k) * expMode N k := by
  have hsub : PowerSeries.HasSubst (PowerSeries.C (modeArg N k) * PowerSeries.X^(k+1)) :=
    (PowerSeries.HasSubst.X_pow (by omega : k+1 ≠ 0)).mul_right
  unfold expMode
  rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
  have hD : PowerSeries.derivative (Poly N) (PowerSeries.C (modeArg N k) * PowerSeries.X^(k+1)) =
      PowerSeries.C (MvPolynomial.C (-1/2 : ℝ) * (pSum N (k+1))^2) * PowerSeries.X^k := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel,
      smul_eq_mul]
    have hm : PowerSeries.C (modeArg N k) * (↑(k+1) : Series N) =
        PowerSeries.C (MvPolynomial.C (-1/2 : ℝ) * (pSum N (k+1))^2) := by
      rw [← map_natCast PowerSeries.C, ← map_mul]
      congr 1
      unfold modeArg
      rw [mul_right_comm, ← map_natCast MvPolynomial.C, ← map_mul]
      congr 2
      unfold modeScalar
      push_cast
      have h : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h]
    rw [← mul_assoc, hm]
  rw [hD]
  exact mul_comm _ _

private def expModes (N d : ℕ) : Series N := ∏ k ∈ range d, expMode N k

private def logModes (N d : ℕ) : Series N :=
  ∑ k ∈ range d, PowerSeries.C (MvPolynomial.C (-1/2 : ℝ) * (pSum N (k+1))^2) * PowerSeries.X^k

private lemma expModes_constant (N d : ℕ) :
    PowerSeries.constantCoeff (expModes N d) = 1 := by
  simp only [expModes, map_prod, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expMode]
  simp

private lemma coeff_logModes (N d n : ℕ) (hn : n < d) :
    PowerSeries.coeff n (logModes N d) = PowerSeries.coeff n (logSeries N) := by
  rw [logModes, map_sum, coeff_logSeries]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rw [sum_eq_single n]
  · simp
  · intro j _ hj
    rw [if_neg hj.symm]
  · exact fun hz => (hz (mem_range.mpr hn)).elim

set_option maxHeartbeats 1000000 in
private lemma coeff_expModes (N d : ℕ) {n : ℕ} (hn : n ≤ d) :
    PowerSeries.coeff n (squeeze N) = PowerSeries.coeff n (expModes N d) := by
  have HD := D_prod (range d) (expMode N)
      (fun k => PowerSeries.C (MvPolynomial.C (-1/2 : ℝ) * (pSum N (k+1))^2) * PowerSeries.X^k)
      (fun k _ => D_expMode N k)
  change PowerSeries.derivative (Poly N) (expModes N d) = logModes N d * expModes N d at HD
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, squeeze_constant,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, expModes_constant]
    | succ n =>
      have h (f : Series N) (L : Series N) (hD : PowerSeries.derivative (Poly N) f = L * f) :=
        congrArg (PowerSeries.coeff n) hD
      have h₁ := h _ _ (D_squeeze N)
      have h₂ := h _ _ HD
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h₁ h₂
      have hs : (∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff a.1 (logSeries N) *
          PowerSeries.coeff a.2 (squeeze N)) =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff a.1 (logModes N d) *
          PowerSeries.coeff a.2 (expModes N d) := by
        refine sum_congr rfl fun a ha => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        rw [coeff_logModes _ _ _ (by omega), ih a.2 (by omega) (by omega)]
      have hN : (↑(n+1) : Poly N) ≠ 0 := by
        intro hz
        have hcast := congrArg (MvPolynomial.constantCoeff : Poly N →+* ℝ) hz
        rw [map_natCast, map_zero] at hcast
        exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hcast
      apply mul_right_cancel₀ hN
      simpa only [Nat.cast_add, Nat.cast_one] using h₁.trans (hs.trans h₂.symm)


/-! ## The norms of the homogeneous components -/

private lemma a_factorial (n : ℕ) :
    a n = ((2*n).factorial : ℝ) / ((n.factorial : ℝ)^2 * 4^n) := by
  induction n with
  | zero => norm_num [a_zero]
  | succ n ih =>
    rw [a_succ, ih, show 2*(n+1) = (2*n+1)+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ (4 : ℝ)]
    push_cast
    have hh : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hh, hf]
    ring

private lemma mode_factor (k m : ℕ) :
    (modeScalar k ^ m / (m.factorial : ℝ))^2 *
      ((k+1 : ℝ)^(2*m) * ((2*m).factorial : ℝ)) = a m := by
  have h : modeScalar k * (k+1 : ℝ) = -1/2 := by
    unfold modeScalar
    have hh : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hh]
  rw [a_factorial, div_pow, show (k+1 : ℝ)^(2*m) = (((k+1 : ℝ)^m)^2) by
    rw [← pow_mul, mul_comm]]
  rw [show (modeScalar k ^ m)^2 / (m.factorial : ℝ)^2 *
      (((k+1 : ℝ)^m)^2 * ((2*m).factorial : ℝ)) =
    ((modeScalar k * (k+1 : ℝ))^m)^2 *
      (((2*m).factorial : ℝ) / (m.factorial : ℝ)^2) by rw [mul_pow, mul_pow]; ring]
  rw [h, ← pow_mul, mul_comm m 2, pow_mul]
  have hs : ((-1/2 : ℝ)^2) = (4 : ℝ)⁻¹ := by norm_num
  rw [hs, inv_pow]
  have hp : (4 : ℝ)^m ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hp, hf]

private def eulerFactor (k : ℕ) : PowerSeries ℝ :=
  (bin (-1/2)).subst (PowerSeries.X^(k+1))

private lemma coeff_eulerFactor (k d : ℕ) :
    PowerSeries.coeff d (eulerFactor k) = if k+1 ∣ d then a (d/(k+1)) else 0 := by
  simp [eulerFactor, a, PowerSeries.coeff_subst_X_pow (Nat.succ_ne_zero k)]

private def euler (d : ℕ) : PowerSeries ℝ := ∏ k ∈ range d, eulerFactor k

private def modeIndices (d : ℕ) : Finset (ℕ →₀ ℕ) :=
  (finsuppAntidiag (range d) d).filter fun f => ∀ k ∈ range d, k+1 ∣ f k

private def modeCount (f : ℕ →₀ ℕ) (k : ℕ) : ℕ := f k / (k+1)

private def modes (d : ℕ) (f : ℕ →₀ ℕ) : Multiset ℕ :=
  ∑ k ∈ range d, (2*modeCount f k) • ({k} : Multiset ℕ)

private def modeWeight (d : ℕ) (f : ℕ →₀ ℕ) : ℝ :=
  ∏ k ∈ range d, modeScalar k ^ modeCount f k / ((modeCount f k).factorial : ℝ)

private lemma modes_count (d : ℕ) (f : ℕ →₀ ℕ) (k : ℕ) :
    (modes d f).count k = if k ∈ range d then 2*modeCount f k else 0 := by
  change (Multiset.countAddMonoidHom k) (∑ j ∈ range d, _) = _
  rw [map_sum]
  simp [Multiset.count_nsmul, Multiset.count_singleton, mul_ite]

private lemma modes_degree {d : ℕ} {f : ℕ →₀ ℕ} (hf : f ∈ modeIndices d) :
    modeDegree (modes d f) = 2*d := by
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hf
  have hsum := (mem_finsuppAntidiag.mp h₁).1
  let w : Multiset ℕ →+ ℕ :=
    (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom fun k : ℕ => k+1)
  change w (∑ k ∈ range d, (2*modeCount f k) • ({k} : Multiset ℕ)) = _
  rw [map_sum]
  calc
    _ = ∑ k ∈ range d, 2 * f k := by
      refine sum_congr rfl fun k hk => ?_
      have h : (k+1) * modeCount f k = f k := Nat.mul_div_cancel' (h₂ k hk)
      simp only [map_nsmul, w, AddMonoidHom.comp_apply, Multiset.coe_mapAddMonoidHom,
        Multiset.map_singleton, Multiset.coe_sumAddMonoidHom, Multiset.sum_singleton, nsmul_eq_mul]
      change (2 * modeCount f k) * (k+1) = 2*f k
      rw [mul_assoc, mul_comm (modeCount f k), h]
    _ = _ := by rw [← Finset.mul_sum, hsum]

private lemma modes_injective {d : ℕ} {f g : ℕ →₀ ℕ} (hf : f ∈ modeIndices d)
    (hg : g ∈ modeIndices d) (h : modes d f = modes d g) : f = g := by
  obtain ⟨hf', hfD⟩ := mem_filter.mp hf
  obtain ⟨hg', hgD⟩ := mem_filter.mp hg
  ext k
  by_cases hk : k ∈ range d
  · have hh := congrArg (Multiset.count k) h
    simp only [modes_count, if_pos hk] at hh
    have hcount : modeCount f k = modeCount g k := by omega
    exact (Nat.mul_div_cancel' (hfD k hk)).symm.trans
      ((congrArg ((k+1) * ·) hcount).trans (Nat.mul_div_cancel' (hgD k hk)))
  · have hf₀ : k ∉ f.support := fun hf₀ => hk ((mem_finsuppAntidiag.mp hf').2 hf₀)
    have hg₀ : k ∉ g.support := fun hg₀ => hk ((mem_finsuppAntidiag.mp hg').2 hg₀)
    simp [Finsupp.notMem_support_iff.mp hf₀, Finsupp.notMem_support_iff.mp hg₀]

private lemma state_modes (N d : ℕ) (f : ℕ →₀ ℕ) :
    state N (modes d f) = (∏ k ∈ range d, (pSum N (k+1))^(2*modeCount f k)) * vacuum N := by
  unfold state modes
  congr 1
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine prod_congr rfl fun k _ => ?_
  let g (k : ℕ) := pSum N (k+1)
  have hh := map_nsmul (Multiset.mapAddMonoidHom g) (2*modeCount f k) ({k} : Multiset ℕ)
  change Multiset.map g ((2*modeCount f k) • ({k} : Multiset ℕ)) =
    (2*modeCount f k) • Multiset.map g ({k} : Multiset ℕ) at hh
  change (Multiset.map g ((2*modeCount f k) • ({k} : Multiset ℕ))).prod = _
  rw [hh, Multiset.map_singleton, Multiset.prod_nsmul, Multiset.prod_singleton]

private lemma modeNorm_modes (d : ℕ) (f : ℕ →₀ ℕ) :
    modeNorm (modes d f) =
      ∏ k ∈ range d, ((k+1 : ℝ)^(2*modeCount f k) * ((2*modeCount f k).factorial : ℝ)) := by
  classical
  unfold modeNorm
  have hs : (modes d f).toFinset ⊆ range d := by
    intro k hk
    by_contra hn
    have hz : (modes d f).count k = 0 := by simp [modes_count, hn]
    exact (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hk)) hz
  calc
    _ = ∏ k ∈ range d, ((k+1 : ℝ) ^ (modes d f).count k *
        (((modes d f).count k).factorial : ℝ)) := by
      apply prod_subset hs
      intro k _ hk
      have hh := Multiset.count_eq_zero_of_notMem
        (fun h => hk (Multiset.mem_toFinset.mpr h))
      simp [hh]
    _ = _ := by
      refine prod_congr rfl fun k hk => ?_
      simp [modes_count, hk]

private lemma coeff_euler_eq (d : ℕ) :
    PowerSeries.coeff d (euler d) =
      ∑ f ∈ modeIndices d, ∏ k ∈ range d, a (modeCount f k) := by
  classical
  rw [euler, PowerSeries.coeff_prod, modeIndices]
  symm
  rw [sum_filter]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : ∀ k ∈ range d, k+1 ∣ f k
  · rw [if_pos h]
    refine prod_congr rfl fun k hk => ?_
    simp [coeff_eulerFactor, modeCount, h k hk]
  · push Not at h
    obtain ⟨k, hk, hkn⟩ := h
    rw [if_neg (fun hf => hkn (hf k hk))]
    exact (prod_eq_zero hk (by simp [coeff_eulerFactor, hkn])).symm

private lemma vacuum_squeeze_coeff (N d : ℕ) :
    vacuum N * PowerSeries.coeff d (squeeze N) =
      ∑ f ∈ modeIndices d, modeWeight d f • state N (modes d f) := by
  classical
  rw [coeff_expModes N d le_rfl, expModes, PowerSeries.coeff_prod, modeIndices, sum_filter, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : ∀ k ∈ range d, k+1 ∣ f k
  · rw [if_pos h, state_modes, modeWeight]
    have hfac : (∏ k ∈ range d, PowerSeries.coeff (f k) (expMode N k)) =
        MvPolynomial.C (∏ k ∈ range d, modeScalar k ^ modeCount f k /
          ((modeCount f k).factorial : ℝ)) *
          ∏ k ∈ range d, (pSum N (k+1))^(2*modeCount f k) := by
      rw [map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun k hk => ?_
      simp [coeff_expMode, modeCount, h k hk]
    rw [hfac, Algebra.smul_def]
    change _ = MvPolynomial.C _ * (_ * vacuum N)
    ring
  · push Not at h
    obtain ⟨k, hk, hkn⟩ := h
    rw [if_neg (fun hf => hkn (hf k hk)), prod_eq_zero hk (by simp [coeff_expMode, hkn]), mul_zero]

private lemma pairing_finset_sum_right {N : ℕ} {ι : Type*} (p : Poly N)
    (s : Finset ι) (f : ι → Poly N) :
    pairing p (∑ i ∈ s, f i) = ∑ i ∈ s, pairing p (f i) := by
  rw [pairing_comm, pairing_finset_sum]
  exact sum_congr rfl fun i _ => pairing_comm _ _

private lemma pairing_smul_left {N : ℕ} (p q : Poly N) (c : ℝ) :
    pairing (c • p) q = c * pairing p q :=
  (pairingWith q).map_smul c p

private lemma squeeze_pairing (N d : ℕ) (h : 4*d ≤ N) :
    pairing (vacuum N * PowerSeries.coeff d (squeeze N))
      (vacuum N * PowerSeries.coeff d (squeeze N)) =
      (N.factorial : ℝ) * PowerSeries.coeff d (euler d) := by
  classical
  rw [vacuum_squeeze_coeff, coeff_euler_eq, pairing_finset_sum, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [pairing_smul_left, pairing_finset_sum_right, mul_sum, sum_eq_single f]
  · rw [pairing_smul_right, state_pairing _ _ _ (by have := modes_degree hf; omega),
      if_pos rfl, modeNorm_modes]
    calc
      _ = (N.factorial : ℝ) * ((modeWeight d f)^2 * ∏ k ∈ range d,
          ((k+1 : ℝ)^(2*modeCount f k) * ((2*modeCount f k).factorial : ℝ))) := by ring
      _ = _ := by
        rw [modeWeight, ← Finset.prod_pow, ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun k _ => mode_factor k (modeCount f k)
  · intro g hg hgf
    rw [pairing_smul_right, state_pairing _ _ _ (by
      have := modes_degree hf
      have := modes_degree hg
      omega), if_neg (fun he => hgf (modes_injective hg hf he.symm)), mul_zero, mul_zero]
  · exact fun hg => (hg hf).elim


/-! ## Gram minors and stable coefficients -/

private lemma det_mul_sum_functions {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) ι ℝ) (B : Matrix ι (Fin N) ℝ) :
    (A*B).det = ∑ f : Fin N → ι, (A.submatrix id f).det * (∏ i, B (f i) i) := by
  classical
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib]
  simp only [submatrix_apply, id_eq]
  ring

private lemma gram_sum_functions {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin N) ℝ) :
    (Aᵀ*A).det * (N.factorial : ℝ) =
      ∑ f : Fin N → ι, (A.submatrix f id).det ^ 2 := by
  classical
  let V (f : Fin N → ι) := (A.submatrix f id).det
  have hGram : (Aᵀ*A).det = ∑ f : Fin N → ι, V f * ∏ i : Fin N, A (f i) i := by
    rw [det_mul_sum_functions]
    refine sum_congr rfl fun f _ => ?_
    have ht : Aᵀ.submatrix id f = (A.submatrix f id)ᵀ := rfl
    rw [ht, det_transpose]
  symm
  calc
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ f : Fin N → ι,
        (σ.sign : ℝ) * V f * ∏ i : Fin N, A (f (σ i)) i := by
      conv_lhs =>
        arg 2
        ext f
        rw [pow_two]
        arg 2
        rw [Matrix.det_apply' (A.submatrix f id)]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun σ _ => by simp [V, mul_left_comm, mul_assoc]
    _ = ∑ σ : Equiv.Perm (Fin N), (Aᵀ*A).det := by
      refine sum_congr rfl fun σ _ => ?_
      rw [hGram]
      let e : (Fin N → ι) ≃ (Fin N → ι) :=
        { toFun := fun f => f ∘ σ
          invFun := fun f => f ∘ σ.symm
          left_inv := fun f => by funext i; simp
          right_inv := fun f => by funext i; simp }
      refine Fintype.sum_equiv e _ _ fun f => ?_
      have he : V (e f) = (σ.sign : ℝ) * V f :=
        Matrix.det_permute σ (A.submatrix f id)
      rw [he]
      rfl
    _ = _ := by simp [Fintype.card_perm, mul_comm]

private def blockG (N : ℕ) (r : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => G i j * r^(i.val+j.val+1)

private def gramDet (N : ℕ) (q : ℝ) : ℝ :=
  (1 + (blockG N (Real.sqrt q))ᵀ * blockG N (Real.sqrt q)).det

private def minorCol {N : ℕ} (d : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => PowerSeries.coeff (d i) (col N j)

private lemma minor_of_collision {N : ℕ} {d : Fin N → ℕ} (h : ¬ Injective d) :
    (minorCol d).det = 0 := by
  obtain ⟨i,j,hij,he⟩ := Function.not_injective_iff.mp h
  exact Matrix.det_zero_of_row_eq he (funext fun k => by simp [minorCol, hij])

private def scaledCol (N : ℕ) (r : ℝ) : Matrix (Fin (N+N)) (Fin N) ℝ :=
  Matrix.of fun i j => PowerSeries.coeff i.val (col N j) * r^i.val / r^j.rev.val

private lemma scaledCol_low (N : ℕ) {r : ℝ} (hr : r ≠ 0) (i j : Fin N) :
    scaledCol N r (Fin.castAdd N i) j = if i = j.rev then 1 else 0 := by
  simp only [scaledCol, Matrix.of_apply, Fin.val_castAdd, coeff_col_low _ _ _ j.isLt i.isLt]
  have h : N-1-j.val = j.rev.val := by simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  rw [h]
  by_cases he : i = j.rev
  · subst i
    simp [hr]
  · have hne : i.val ≠ j.rev.val := fun h' => he (Fin.ext h')
    simp only [if_neg he, if_neg hne, zero_mul, zero_div]

private lemma scaledCol_high (N : ℕ) {r : ℝ} (hr : r ≠ 0) (i j : Fin N) :
    scaledCol N r (Fin.natAdd N i) j = blockG N r i j := by
  simp only [scaledCol, blockG, Matrix.of_apply, Fin.val_natAdd, coeff_col_high _ _ _ j.isLt]
  have h : N+i.val = (i.val+j.val+1)+j.rev.val := by
    have := j.isLt
    simp [Fin.val_rev]
    omega
  rw [h, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hr)]

private lemma gram_scaledCol (N : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (scaledCol N r)ᵀ * scaledCol N r = 1 + (blockG N r)ᵀ * blockG N r := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_add,
    scaledCol_low _ hr, scaledCol_high _ hr, Matrix.add_apply]
  congr 1
  rw [sum_eq_single i.rev]
  · simp [Matrix.one_apply]
  · intro k _ hne
    simp [hne]
  · simp

private def rowDegree {N : ℕ} (f : Fin N → Fin (N+N)) : ℕ := ∑ i, (f i).val

private lemma rowDegree_bound {N : ℕ} (f : Fin N → Fin (N+N)) :
    rowDegree f ≤ N*(N+N) := by
  calc
    _ ≤ ∑ _ : Fin N, (N+N) := sum_le_sum fun i _ => (f i).isLt.le
    _ = _ := by simp

private def gramCoeff (N k : ℕ) : ℝ :=
  (∑ f : Fin N → Fin (N+N), if rowDegree f = ground N + k then
      (minorCol fun i => (f i).val).det^2 else 0) / (N.factorial : ℝ)

private lemma gramCoeff_nonneg (N k : ℕ) : 0 ≤ gramCoeff N k := by
  classical
  unfold gramCoeff
  exact div_nonneg (sum_nonneg fun f _ => by split_ifs <;> positivity) (by positivity)

private lemma gramCoeff_zero_of_lt (N k : ℕ) (h : N*(N+N) < k) : gramCoeff N k = 0 := by
  unfold gramCoeff
  rw [sum_eq_zero, zero_div]
  intro f _
  have := rowDegree_bound f
  simp [show rowDegree f ≠ ground N+k by omega]

private lemma scaledMinor_sq (N : ℕ) {q : ℝ} (hq : 0 < q)
    (f : Fin N → Fin (N+N)) :
    ((scaledCol N (Real.sqrt q)).submatrix f id).det ^ 2 =
      (minorCol fun i => (f i).val).det ^ 2 * q^(rowDegree f - ground N) := by
  let r := Real.sqrt q
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  let d : Fin N → ℕ := fun i => (f i).val
  let U := minorCol d
  change ((scaledCol N r).submatrix f id).det ^ 2 = U.det^2 * q^(rowDegree f - ground N)
  have heq : (scaledCol N r).submatrix f id =
      Matrix.of (fun i j : Fin N => r^(d i) *
        (Matrix.of fun i j : Fin N => (r^j.rev.val)⁻¹ * U i j) i j) := by
    ext i j
    simp [scaledCol, U, minorCol, d, div_eq_mul_inv]
    ring
  rw [heq, Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hv : (∑ i : Fin N, i.rev.val) = ground N := Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl
  rw [hv]
  change (r^rowDegree f * ((r^ground N)⁻¹ * U.det))^2 = _
  by_cases h : Injective d
  · have hle : ground N ≤ rowDegree f := injective_sum_ge h
    have hpow : r^rowDegree f = r^(rowDegree f-ground N) * r^ground N := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hcancel : r^rowDegree f * ((r^ground N)⁻¹ * U.det) =
        r^(rowDegree f-ground N) * U.det := by
      rw [hpow, mul_assoc, ← mul_assoc (r^ground N), mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]
    rw [hcancel, mul_pow, ← pow_mul, mul_comm (rowDegree f-ground N) 2, pow_mul,
      Real.sq_sqrt hq.le, mul_comm]
  · rw [show U.det = 0 from minor_of_collision h]
    simp

private lemma gram_eval (N : ℕ) {q : ℝ} (hq : 0 < q) :
    HasSum (fun k => gramCoeff N k * q^k) (gramDet N q) := by
  classical
  have hsum : gramDet N q * (N.factorial : ℝ) =
      ∑ f : Fin N → Fin (N+N),
        (minorCol fun i => (f i).val).det^2 * q^(rowDegree f-ground N) := by
    simp_rw [← scaledMinor_sq N hq]
    rw [← gram_sum_functions, gram_scaledCol N (Real.sqrt_pos.mpr hq).ne', gramDet]
  let s := range (N*(N+N)+1)
  have hfin : ∀ k ∉ s, gramCoeff N k * q^k = 0 := by
    intro k hk
    have h := not_lt.mp (fun h => hk (mem_range.mpr h))
    rw [gramCoeff_zero_of_lt N k (by omega), zero_mul]
  have hfact : (N.factorial : ℝ) ≠ 0 := by positivity
  have he := (eq_div_iff hfact).2 hsum
  suffices hh : gramDet N q = ∑ k ∈ s, gramCoeff N k * q^k by
    rw [hh]
    exact hasSum_sum_of_ne_finset_zero hfin
  rw [he]
  simp only [gramCoeff, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  symm
  by_cases h : Injective (fun i => (f i).val)
  · have hd : ground N ≤ rowDegree f := injective_sum_ge h
    rw [sum_eq_single (rowDegree f - ground N)]
    · simp [Nat.add_sub_of_le hd]
    · intro k _ hk
      simp [show rowDegree f ≠ ground N+k by omega]
    · intro hk
      have hh := rowDegree_bound f
      exact (hk (mem_range.mpr (by omega))).elim
  · simp [minor_of_collision h]

private def wedgePoly (N k : ℕ) : Poly N :=
  PowerSeries.coeff (ground N+k) (wedge N)

private lemma wedgePoly_eq (N k : ℕ) :
    wedgePoly N k =
      vacuum N * (if 2 ∣ k then PowerSeries.coeff (k/2) (squeeze N) else 0) := by
  rw [wedgePoly, wedge_factor, mul_assoc, PowerSeries.coeff_C_mul,
    add_comm, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  simp

private lemma gramCoeff_pairing (N k : ℕ) (hk : k ≤ N) :
    (N.factorial : ℝ) * gramCoeff N k = pairing (wedgePoly N k) (wedgePoly N k) := by
  classical
  let f (e : Fin N → Fin (N+N)) : Exponents N := powers (fun i => (e i).val)
  have hf : Injective f := by
    intro u v h
    funext i
    exact Fin.ext (by simpa only [f, powers_apply] using DFunLike.congr_fun h i)
  have H (e : Fin N → Fin (N+N)) :
      (wedgePoly N k).coeff (f e)^2 =
        if rowDegree e = ground N + k then (minorCol fun i => (e i).val).det^2 else 0 := by
    rw [wedgePoly, coeff_wedge]
    have h : (f e).degree = rowDegree e := by
      simp only [Finsupp.degree_eq_sum, f, powers_apply, rowDegree]
    rw [h]
    split_ifs
    · congr 2
    · simp
  have hs : (wedgePoly N k).support ⊆ univ.image f := by
    intro d hd
    have hne := MvPolynomial.mem_support_iff.mp hd
    rw [wedgePoly, coeff_wedge] at hne
    have hdg : d.degree = ground N+k := by
      by_contra hn
      simp [hn] at hne
    rw [if_pos hdg] at hne
    have hm : (minorCol (fun i => d i)).det ≠ 0 := hne
    have hinj : Injective d := fun i j h => by
      by_contra hn
      exact hm (minor_of_collision (fun hh => hn (hh h)))
    have hh : ∀ i : Fin N, d i < N+N := by
      intro i
      rw [Finsupp.degree_eq_sum] at hdg
      have h := exponent_upper hinj hdg.le i
      have := i.isLt
      omega
    refine mem_image.mpr ⟨fun i => ⟨_, hh i⟩, mem_univ _, ?_⟩
    ext i
    simp [f, powers_apply]
  rw [pairing_sum, gramCoeff, mul_div_cancel₀ _ (by positivity : (N.factorial : ℝ) ≠ 0)]
  simp only [← H, ← sq]
  have hh : (∑ e, (wedgePoly N k).coeff (f e)^2) =
      ∑ d ∈ univ.image f, (wedgePoly N k).coeff d^2 := by
    rw [sum_image]
    exact fun _ _ _ _ h => hf h
  rw [hh]
  refine (sum_subset hs fun d _ hd => ?_).symm
  simp [MvPolynomial.notMem_support_iff.mp hd]

private def eulerEven (N : ℕ) : PowerSeries ℝ :=
  (euler N).subst ((PowerSeries.X : PowerSeries ℝ)^2)

private def targetCoeff (k : ℕ) : ℝ := PowerSeries.coeff k (eulerEven (k/2))

private lemma gramCoeff_stable (N k : ℕ) (h : 2*k ≤ N) : gramCoeff N k = targetCoeff k := by
  have hfact : (N.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hfact
  rw [gramCoeff_pairing N k (by omega), wedgePoly_eq, targetCoeff, eulerEven,
    PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  by_cases hd : 2 ∣ k
  · have hD : 4*(k/2) ≤ N := by omega
    simp only [if_pos hd, Algebra.algebraMap_self_apply]
    exact squeeze_pairing N (k/2) hD
  · simp only [if_neg hd, mul_zero]
    exact (pairingWith 0).map_zero


/-! ## Convergence of the determinant and Euler product -/

private lemma a_bounds (n : ℕ) : 0 ≤ a n ∧ a n ≤ 1 := by
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    rw [a_succ]
    have h₀ : 0 ≤ ((n : ℝ) + 1/2) / ((n : ℝ)+1) := by positivity
    have h₁ : ((n : ℝ) + 1/2) / ((n : ℝ)+1) ≤ 1 := by
      exact (div_le_one (by positivity)).mpr (by linarith)
    exact ⟨mul_nonneg h₀ ih.1, mul_le_one₀ h₁ ih.1 ih.2⟩

private lemma half_diff_abs (i j : ℕ) : 1/2 ≤ |(i : ℝ) - j - 1/2| := by
  rw [le_abs]
  by_cases h : i ≤ j
  · have hh : (i : ℝ) ≤ j := by exact_mod_cast h
    exact Or.inr (by linarith)
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    exact Or.inl (by linarith)

private lemma cross_abs (i j : ℕ) : |cross i j| ≤ 1 + 2*(i : ℝ) := by
  have ha := a_bounds i
  have hb := a_bounds j
  have hc : 0 ≤ (i : ℝ) + 1/2 := by positivity
  have h₁ : |((i : ℝ) + 1/2) / (i+j+1)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₀ : 0 < |(i : ℝ) - j - 1/2| := lt_of_lt_of_le (by norm_num) (half_diff_abs i j)
  have h₂ : |(i : ℝ) / ((i : ℝ)-j-1/2)| ≤ 2*(i : ℝ) := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg i), div_le_iff₀ h₀]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
      (sub_nonneg.mpr (half_diff_abs i j))]
  rw [cross, abs_mul, abs_of_nonneg (mul_nonneg ha.1 hb.1)]
  calc
    _ ≤ 1 * |((i : ℝ) + 1/2) / (i+j+1) - (i : ℝ) / ((i : ℝ)-j-1/2)| :=
      mul_le_mul_of_nonneg_right (mul_le_one₀ ha.2 hb.1 hb.2) (abs_nonneg _)
    _ ≤ _ := by
      rw [one_mul, sub_eq_add_neg]
      exact (abs_add_le ..).trans (by rw [abs_neg]; linarith)

private lemma G_abs (m n : ℕ) : |G m n| ≤ 2*((m : ℝ)+1)*((n : ℝ)+1) := by
  have hm : (m/2 : ℕ) ≤ m := Nat.div_le_self _ _
  have hn : (n/2 : ℕ) ≤ n := Nat.div_le_self _ _
  have hmb : ((m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have hnb : ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have hpm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hpn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  unfold G
  split_ifs
  · simp; positivity
  · exact (cross_abs _ _).trans (by nlinarith [mul_nonneg hpm hpn])
  · rw [abs_neg]
    exact (cross_abs _ _).trans (by nlinarith [mul_nonneg hpm hpn])
  · simp; positivity

private lemma det_gram_le_exp_trace {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) :
    (1+Tᵀ*T).det ≤ Real.exp (Tᵀ*T).trace := by
  classical
  let A := Tᵀ*T
  have hA : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T
  let lam := hA.isHermitian.eigenvalues
  let U := hA.isHermitian.eigenvectorUnitary
  have hU : A = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal lam) := by
    simpa [lam,U] using hA.isHermitian.spectral_theorem
  have hdet : (1+A).det = ∏ i : Fin N, (1+lam i) := by
    have he : 1+A = Unitary.conjStarAlgAut ℝ _ U (1+Matrix.diagonal lam) := by
      rw [map_add, map_one, ← hU]
    rw [he, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
    have h : (U : Matrix (Fin N) (Fin N) ℝ).det * (star (U : Matrix (Fin N) (Fin N) ℝ)).det = 1 := by
      rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
    rw [mul_right_comm, h, one_mul]
    have hdiag : (1 : Matrix (Fin N) (Fin N) ℝ) + diagonal lam = diagonal (fun i => 1+lam i) := by
      ext i j
      by_cases he : i = j <;> simp [he]
    rw [hdiag, Matrix.det_diagonal]
  change (1+A).det ≤ Real.exp A.trace
  rw [hdet, hA.isHermitian.trace_eq_sum_eigenvalues, Real.exp_sum]
  exact prod_le_prod (fun i _ => by have := hA.eigenvalues_nonneg i; dsimp [lam]; linarith)
    (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (lam i))

private def traceBound (q : ℝ) : ℝ := 4 * (∑' n : ℕ, ((n : ℝ)+1)^2 * q^n)^2

private lemma gram_bound (N : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    gramDet N q ≤ Real.exp (traceBound q) := by
  let r := Real.sqrt q
  let T := blockG N r
  let v (n : ℕ) := ((n : ℝ)+1)^2 * q^n
  have hqabs : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hq'
  have hv : Summable v := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 2 hqabs
    have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 1 hqabs).mul_left (2 : ℝ)
    have h₃ := summable_geometric_of_norm_lt_one hqabs
    refine ((h₁.add h₂).add h₃).congr fun n => ?_
    dsimp [v]
    ring
  have hv₀ (n : ℕ) : 0 ≤ v n := by dsimp [v]; positivity
  have ht (i j : Fin N) : T i j ^ 2 ≤ 4 * v i * v j := by
    have hsq : G i j ^ 2 ≤ (2 * (((i : ℕ) : ℝ)+1) * (((j : ℕ) : ℝ)+1))^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (G_abs (i:ℕ) (j:ℕ)) 2
      simpa only [sq_abs] using hh
    have hp : (r^(i.val+j.val+1))^2 = q^(i.val+j.val+1) := by
      rw [← pow_mul, mul_comm (i.val+j.val+1) 2, pow_mul, show r^2 = q from Real.sq_sqrt hq.le]
    change (G i j * r^(i.val+j.val+1))^2 ≤ _
    rw [mul_pow, hp, pow_succ q (i.val+j.val), pow_add q i.val j.val]
    calc
      _ ≤ (2 * (((i : ℕ) : ℝ)+1) * (((j : ℕ) : ℝ)+1))^2 * (q^i.val*q^j.val*q) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ _ := by
        have hle : q^i.val*q^j.val*q ≤ q^i.val*q^j.val := mul_le_of_le_one_right (by positivity) hq'.le
        calc
          _ ≤ (2 * (((i : ℕ) : ℝ)+1) * (((j : ℕ) : ℝ)+1))^2 * (q^i.val*q^j.val) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 4*v i*v j := by simp only [v]; ring
  have hpartial : (∑ i : Fin N, v i) ≤ ∑' n, v n := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hv.sum_le_tsum _ (fun n _ => hv₀ n)
  have htrace : (Tᵀ*T).trace ≤ traceBound q := by
    calc
      _ = ∑ j : Fin N, ∑ i : Fin N, T i j ^ 2 := by
        simp [Matrix.trace, Matrix.mul_apply, pow_two]
      _ ≤ ∑ j : Fin N, ∑ i : Fin N, 4*v i*v j :=
        sum_le_sum fun j _ => sum_le_sum fun i _ => ht i j
      _ = 4*(∑ i : Fin N, v i)^2 := by
        simp only [← sum_mul, ← mul_sum]
        ring
      _ ≤ _ := by
        change _ ≤ 4*(∑' n, v n)^2
        have h₀ : 0 ≤ ∑ i : Fin N, v i := sum_nonneg fun i _ => hv₀ i
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hpartial 2) (by norm_num)
  exact (det_gram_le_exp_trace T).trans (Real.exp_le_exp.mpr htrace)

private lemma hasSum_series_mul {u v : PowerSeries ℝ} {x a b : ℝ}
    (hu : HasSum (fun n => PowerSeries.coeff n u * x^n) a)
    (hv : HasSum (fun n => PowerSeries.coeff n v * x^n) b) :
    HasSum (fun n => PowerSeries.coeff n (u*v) * x^n) (a*b) := by
  rw [← hu.tsum_eq, ← hv.tsum_eq]
  refine HasSum.congr_fun (hasSum_sum_range_mul_of_summable_norm hu.summable.norm hv.summable.norm) ?_
  intro n
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i u * PowerSeries.coeff j v), sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [show x^n = x^k * x^(n-k) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
  ring

private lemma hasSum_series_pow_subst (u : PowerSeries ℝ) (m : ℕ) (hm : m ≠ 0)
    {x a : ℝ} (hx : HasSum (fun n => PowerSeries.coeff n u * (x^m)^n) a) :
    HasSum (fun n => PowerSeries.coeff n (u.subst (PowerSeries.X^m)) * x^n) a := by
  let s (n : ℕ) := PowerSeries.coeff n (u.subst (PowerSeries.X^m)) * x^n
  have hinj : Injective (m * ·) := mul_right_injective₀ hm
  apply (hinj.hasSum_iff (f := s) (a := a) (fun n hn => ?_)).mp
  · apply HasSum.congr_fun hx
    intro n
    simp [s, PowerSeries.coeff_subst_X_pow hm, pow_mul,
      Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero hm)]
  · have hn' : ¬ m ∣ n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, rfl⟩
    simp [s, PowerSeries.coeff_subst_X_pow hm, hn']

private lemma bin_neg_half_sq :
    bin (-1/2) * bin (-1/2) = geom (1 : ℝ) := by
  have h := bin_add (-1/2 : ℝ) (-1/2 : ℝ)
  rw [show (-1/2 : ℝ) + (-1/2) = -1 by norm_num] at h
  have h' := bin_add (-1 : ℝ) 1
  rw [neg_add_cancel, bin_zero, bin_one, h] at h'
  have h₁ : geom (1 : ℝ) * (1-PowerSeries.X) = 1 := by simpa using geom_mul (1 : ℝ)
  have hne : (1-PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    intro hz
    have hh := congrArg PowerSeries.constantCoeff hz
    simp at hh
  exact mul_right_cancel₀ hne (h'.symm.trans h₁.symm)

private lemma hasSum_bin_half {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n => a n * x^n) ((1-x)^(-(1/2 : ℝ))) := by
  have hs : Summable (fun n => a n * x^n) :=
    (summable_geometric_of_lt_one hx hx').of_nonneg_of_le
      (fun n => mul_nonneg (a_bounds n).1 (pow_nonneg hx _))
      (fun n => mul_le_of_le_one_left (pow_nonneg hx _) (a_bounds n).2)
  let A := ∑' n : ℕ, a n * x^n
  have hSA : HasSum (fun n => PowerSeries.coeff n (bin (-1/2)) * x^n) A := hs.hasSum
  have hsq := hasSum_series_mul hSA hSA
  rw [bin_neg_half_sq] at hsq
  simp only [coeff_geom, one_pow, one_mul] at hsq
  have hrw : (1-x)^(-(1/2 : ℝ)) = (Real.sqrt (1-x))⁻¹ := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
  have h₁ : A^2 = (1-x)⁻¹ := by rw [pow_two]; exact hsq.unique (hasSum_geometric_of_lt_one hx hx')
  have h₂ : ((1-x)^(-(1/2 : ℝ)))^2 = (1-x)⁻¹ := by
    rw [hrw, inv_pow, Real.sq_sqrt (by linarith)]
  have h₀ : 0 ≤ A := tsum_nonneg fun n => mul_nonneg (a_bounds n).1 (pow_nonneg hx _)
  have h₃ : 0 ≤ (1-x)^(-(1/2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have he : A = (1-x)^(-(1/2 : ℝ)) := by nlinarith
  exact he ▸ hs.hasSum

private def poch (q : ℝ) : ℝ := ∏' k : ℕ, (1 - q^(2*(k+1)))
private def pochPart (q : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, (1 - q^(2*(k+1)))
private def eulerVal (q : ℝ) (n : ℕ) : ℝ := (pochPart q n)^(-(1/2 : ℝ))

set_option maxHeartbeats 650000 in
private lemma poch_tendsto {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    0 < poch q ∧ Tendsto (pochPart q) atTop (𝓝 (poch q)) := by
  have hpow (k : ℕ) : 0 < 1-q^(2*(k+1)) := by
    exact sub_pos.mpr (pow_lt_one₀ hq.le hq' (by omega))
  have hs : Summable (fun k : ℕ => q^(2*(k+1))) := by
    have hq₂ : q^2 < 1 := pow_lt_one₀ hq.le hq' (by decide)
    refine ((summable_geometric_of_lt_one (sq_nonneg q) hq₂).mul_right (q^2)).congr ?_
    intro k
    rw [pow_mul q 2 (k+1), pow_succ (q^2) k]
  have hlog : Summable (fun k : ℕ => Real.log (1-q^(2*(k+1)))) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  have h := Real.hasProd_of_hasSum_log hpow hlog.hasSum
  have he : poch q = _ := h.tprod_eq
  rw [he]
  exact ⟨Real.exp_pos _, h.tendsto_prod_nat⟩

private lemma eulerVal_tendsto {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Tendsto (eulerVal q) atTop (𝓝 ((poch q)^(-(1/2 : ℝ)))) :=
  (poch_tendsto hq hq').2.rpow_const (Or.inl (poch_tendsto hq hq').1.ne')

set_option maxHeartbeats 650000 in
private lemma euler_eval (N : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    HasSum (fun k => PowerSeries.coeff k (eulerEven N) * q^k) (eulerVal q N) := by
  have hq₂ : q^2 < 1 := pow_lt_one₀ hq.le hq' (by decide)
  have hprod (n : ℕ) :
      HasSum (fun k => PowerSeries.coeff k (euler n) * (q^2)^k)
        (∏ j ∈ range n, (1-q^(2*(j+1)))^(-(1/2 : ℝ))) := by
    induction n with
    | zero =>
      simp only [euler, range_zero, prod_empty, PowerSeries.coeff_one]
      refine HasSum.congr_fun (hasSum_ite_eq 0 (1 : ℝ) (SummationFilter.unconditional ℕ)) ?_
      intro k
      by_cases hk : k = 0
      · subst k
        simp
      · simp [hk]
    | succ n ih =>
      unfold euler
      rw [prod_range_succ, prod_range_succ]
      change HasSum (fun k => PowerSeries.coeff k (euler n * eulerFactor n) * (q^2)^k) _
      apply hasSum_series_mul ih
      rw [pow_mul q 2 (n+1)]
      have hb : (q^2)^(n+1) < 1 := pow_lt_one₀ (sq_nonneg q) hq₂ (Nat.succ_ne_zero n)
      exact hasSum_series_pow_subst (bin (-1/2)) (n+1) (Nat.succ_ne_zero n)
        (hasSum_bin_half (by positivity) hb)
  have hp := hasSum_series_pow_subst (euler N) 2 (by decide) (hprod N)
  have he : (∏ j ∈ range N, (1-q^(2*(j+1)))^(-(1/2 : ℝ))) = eulerVal q N := by
    unfold eulerVal pochPart
    exact Real.finsetProd_rpow _ _ (fun j _ => sub_nonneg.mpr (pow_le_one₀ hq.le hq'.le)) _
  exact he ▸ hp

private lemma euler_coeff_nonneg (N k : ℕ) : 0 ≤ PowerSeries.coeff k (euler N) := by
  classical
  rw [euler, PowerSeries.coeff_prod]
  exact sum_nonneg fun f _ => prod_nonneg fun i _ => by
    rw [coeff_eulerFactor]
    split_ifs
    · exact (a_bounds _).1
    · exact le_rfl

private lemma eulerEven_coeff_nonneg (N k : ℕ) : 0 ≤ PowerSeries.coeff k (eulerEven N) := by
  rw [eulerEven, PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  split_ifs <;> simp [euler_coeff_nonneg]

private lemma euler_coeff_stable {N k : ℕ} (h : k ≤ N) :
    PowerSeries.coeff k (euler N) = PowerSeries.coeff k (euler k) := by
  classical
  induction N with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ N ih =>
    by_cases h₀ : k ≤ N
    · have hprod : euler (N+1) = euler N * eulerFactor N := prod_range_succ _ _
      rw [← ih h₀, hprod, PowerSeries.coeff_mul, sum_eq_single (k,0)]
      · simp [coeff_eulerFactor, a_zero]
      · rintro ⟨i,j⟩ hij hn
        have hsum : i+j=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have hj : 0 < j := by
          by_contra hl
          apply hn
          ext <;> omega
        have hz : ¬ N+1 ∣ j := fun hdiv => by have := Nat.le_of_dvd hj hdiv; omega
        simp [coeff_eulerFactor, hz]
      · intro hh
        exact (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))).elim
    · obtain rfl : k = N+1 := by omega
      rfl

private lemma eulerEven_coeff_stable {N k : ℕ} (h : k/2 ≤ N) :
    PowerSeries.coeff k (eulerEven N) = targetCoeff k := by
  simp only [targetCoeff, eulerEven, PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
    euler_coeff_stable h]

private lemma tendsto_series {f : ℕ → ℕ → ℝ} {g v w : ℕ → ℝ} {q r C : ℝ}
    (hq : 0 < q) (hqr : q < r) (hf : ∀ n k, 0 ≤ f n k)
    (hval : ∀ n, HasSum (fun k => f n k * q^k) (v n))
    (hval' : ∀ n, HasSum (fun k => f n k * r^k) (w n))
    (hw : ∀ᶠ n in atTop, w n ≤ C)
    (hstab : ∀ k, ∀ᶠ n in atTop, f n k = g k) :
    Tendsto v atTop (𝓝 (∑' k, g k * q^k)) := by
  have hr := hq.trans hqr
  have hR : 0 ≤ q/r := by positivity
  have hL : q/r < 1 := (div_lt_one hr).mpr hqr
  have hs := (summable_geometric_of_lt_one hR hL).mul_left C
  have hh : Tendsto (fun n => ∑' k, f n k * q^k) atTop (𝓝 (∑' k, g k * q^k)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun k => ?_) ?_
    · apply tendsto_const_nhds.congr'
      filter_upwards [hstab k] with n hn
      simp [hn]
    · filter_upwards [hw] with n hn
      intro k
      have hbound := (hval' n).summable.le_tsum k
        (fun j _ => mul_nonneg (hf n j) (pow_nonneg hr.le _))
      rw [(hval' n).tsum_eq] at hbound
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf n k) (pow_nonneg hq.le _))]
      have he : f n k * q^k = (f n k * r^k) * (q/r)^k := by
        rw [div_pow]
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound.trans hn) (pow_nonneg hR _)
  exact hh.congr' (Filter.Eventually.of_forall fun n => (hval n).tsum_eq)

private lemma gram_tendsto {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Tendsto (fun N => gramDet N q) atTop (𝓝 ((poch q)^(-(1/2 : ℝ)))) := by
  let r := (q+1)/2
  have hqr : q < r := by dsimp [r]; linarith
  have hr := hq.trans hqr
  have hr' : r < 1 := by dsimp [r]; linarith
  have hg : Tendsto (fun N => gramDet N q) atTop (𝓝 (∑' k, targetCoeff k * q^k)) :=
    tendsto_series hq hqr gramCoeff_nonneg (fun N => gram_eval N hq) (fun N => gram_eval N hr)
      (Eventually.of_forall fun N => gram_bound N hr hr')
      (fun k => (eventually_ge_atTop (2*k)).mono fun N h => gramCoeff_stable N k h)
  have he : Tendsto (eulerVal q) atTop (𝓝 (∑' k, targetCoeff k * q^k)) :=
    tendsto_series hq hqr eulerEven_coeff_nonneg (fun N => euler_eval N hq hq')
      (fun N => euler_eval N hr hr')
      (((eulerVal_tendsto hr hr').eventually_lt_const (lt_add_one _)).mono
        fun _ h => h.le)
      (fun k => (eventually_ge_atTop (k/2)).mono fun N h => eulerEven_coeff_stable h)
  rwa [tendsto_nhds_unique he (eulerVal_tendsto hq hq')] at hg

private def parityIndex (M : ℕ) : Fin M ⊕ Fin M → Fin (M+M)
  | Sum.inl i => ⟨2*i.val, by have := i.isLt; omega⟩
  | Sum.inr i => ⟨2*i.val+1, by have := i.isLt; omega⟩

private def parityEquiv (M : ℕ) : Fin M ⊕ Fin M ≃ Fin (M+M) :=
  Equiv.ofBijective (parityIndex M) (by
    constructor
    · intro a b hab
      have h := congrArg Fin.val hab
      cases a <;> cases b <;> simp only [parityIndex] at h ⊢
      all_goals first
        | congr 1; apply Fin.ext; omega
        | omega
    · intro i
      have h := i.isLt
      let j : Fin M := ⟨i.val/2, by omega⟩
      rcases (show i.val = 2*(i.val/2) ∨ i.val = 2*(i.val/2)+1 by omega) with hh | hh
      · exact ⟨Sum.inl j, Fin.ext hh.symm⟩
      · exact ⟨Sum.inr j, Fin.ext hh.symm⟩)

private lemma parityEquiv_inl {M : ℕ} (i : Fin M) :
    (parityEquiv M (Sum.inl i)).val = 2*i.val := rfl

private lemma parityEquiv_inr {M : ℕ} (i : Fin M) :
    (parityEquiv M (Sum.inr i)).val = 2*i.val+1 := rfl

private lemma gram_even (M : ℕ) {q : ℝ} (hq : 0 < q) :
    gramDet (M+M) q = (1 + (OMA.S_mo_325886.X M q)ᵀ * (OMA.S_mo_325886.X M q)).det^2 := by
  classical
  let r := Real.sqrt q
  let E := parityEquiv M
  let X := OMA.S_mo_325886.X M q
  let T := blockG (M+M) r
  have he : T.submatrix E E = Matrix.fromBlocks 0 (-X) Xᵀ 0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [T, blockG, E, parityEquiv_inl, G_even_even]
    · have h : 2*i.val+(2*j.val+1)+1 = 2*(i.val+j.val+1) := by omega
      simp [T, blockG, E, parityEquiv_inl, parityEquiv_inr, G_even_odd, X, cross_X, h,
        pow_mul, Real.sq_sqrt hq.le, r]
    · have h : 2*i.val+1+2*j.val+1 = 2*(j.val+i.val+1) := by omega
      simp [T, blockG, E, parityEquiv_inl, parityEquiv_inr, G_odd_even, X, cross_X, h,
        pow_mul, Real.sq_sqrt hq.le, r]
    · simp [T, blockG, E, parityEquiv_inr, G_odd_odd]
  have hT : Tᵀ.submatrix E E = Matrix.fromBlocks 0 X (-Xᵀ) 0 := by
    change (T.submatrix E E)ᵀ = _
    rw [he]
    ext i j
    cases i <;> cases j <;> simp
  change (1+Tᵀ*T).det = _
  rw [← Matrix.det_submatrix_equiv_self E]
  simp only [Matrix.submatrix_add, Pi.add_apply]
  rw [Matrix.submatrix_one_equiv, ← Matrix.submatrix_mul_equiv Tᵀ T E E E, he, hT]
  have hblock : (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) +
      (Matrix.fromBlocks 0 X (-Xᵀ) 0) * (Matrix.fromBlocks 0 (-X) Xᵀ 0) =
      Matrix.fromBlocks (1+X*Xᵀ) 0 0 (1+Xᵀ*X) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← Matrix.fromBlocks_one (l := Fin M) (m := Fin M), Matrix.fromBlocks_add]
    simp
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, pow_two]
  have heq : (1+X*Xᵀ).det = (1+Xᵀ*X).det := by
    simpa only [add_comm] using Matrix.det_one_add_mul_comm X Xᵀ
  rw [heq]

private lemma det_X_nonneg (M : ℕ) (q : ℝ) :
    0 ≤ (1 + (OMA.S_mo_325886.X M q)ᵀ * (OMA.S_mo_325886.X M q)).det := by
  have h := Matrix.PosSemidef.one.add
    (Matrix.posSemidef_conjTranspose_mul_self (OMA.S_mo_325886.X M q))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.det_nonneg

private theorem determinant_limit (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    Tendsto (fun M => (1 + (OMA.S_mo_325886.X M q)ᵀ *
      (OMA.S_mo_325886.X M q)).det) atTop (𝓝 ((poch q)^(-(1/4 : ℝ)))) := by
  have hpos := (poch_tendsto hq hq').1
  have hn : Tendsto (fun M : ℕ => M+M) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.le_add_right _ _) tendsto_id
  have h := (gram_tendsto hq hq').comp hn
  have hs := (Real.continuous_sqrt.tendsto ((poch q)^(-(1/2 : ℝ)))).comp h
  have hroot : Real.sqrt ((poch q)^(-(1/2 : ℝ))) = (poch q)^(-(1/4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    congr 1
    norm_num
  rw [hroot] at hs
  apply hs.congr'
  exact Eventually.of_forall fun M => by
    change Real.sqrt (gramDet (M+M) q) = _
    rw [gram_even M hq, Real.sqrt_sq (det_X_nonneg M q)]

end
end OMA.Mo325886

theorem OMA.solution : type_of% @OMA.S_mo_325886.main := by
  intro q hq hq'
  exact OMA.Mo325886.determinant_limit q hq hq'
