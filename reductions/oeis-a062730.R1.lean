import OMAStatements.S_oeis_a062730

-- Reduction oeis-a062730.R1 of A062730: Rows of Pascal's triangle which contain 3 terms in arithmetic progression.
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of the A062730 formula to the classification of large rows.

Proved here: row `m^2 - 2` (for `m >= 3`) has three consecutive entries in arithmetic progression,
row `m^2 - 4` (for `m >= 4`) has the entries at positions `u, u + 2, u + 4` in arithmetic progression,
rows below `24` are checked directly (they are `7, 12, 14, 19, 21, 23`), and the counting argument
that turns this description into the closed form for `a n`.

Remaining hypothesis `H1`: a row `r >= 24` with three distinct entries in arithmetic progression
has `r + 2` or `r + 4` a perfect square. -/

namespace OMA.R_oeis_a062730_R1

open OMA.S_oeis_a062730

/-- Large rows with a three-term arithmetic progression are `m^2 - 2` or `m^2 - 4`. -/
def H1 : Prop := ∀ r : ℕ, 24 ≤ r → HasThreeTermAP r → IsSquare (r + 2) ∨ IsSquare (r + 4)

lemma choose_succ_rel (n k : ℕ) : (n.choose (k + 1) : ℤ) * (k + 1) = n.choose k * (n - k : ℕ) := by
  exact_mod_cast Nat.choose_succ_right_eq n k

/-- Consecutive entries `t, t+1, t+2` of row `2t+m+2` when `2t+m+4 = m^2`. -/
lemma ap_consecutive (m t : ℕ) (hm : 3 ≤ m) (ht : 2 * t + m + 4 = m ^ 2) :
    HasThreeTermAP (2 * t + m + 2) := by
  set r := 2 * t + m + 2 with hr
  have h1 := choose_succ_rel r t
  have h2 := choose_succ_rel r (t + 1)
  have e1 : (r - t : ℕ) = t + m + 2 := by omega
  have e2 : (r - (t + 1) : ℕ) = t + m + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have pa : 0 < r.choose t := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose t : ℤ) with ha
  set b : ℤ := (r.choose (t + 1) : ℤ) with hb
  set c : ℤ := (r.choose (t + 1 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at h1 h2
  have hrel : (2 * t + m + 4 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast ht
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have key : (a + c) * ((t + m + 2) * (t + 2)) = 2 * b * ((t + m + 2) * (t + 2)) := by
    linear_combination (-((t : ℤ) + 2)) * h1 + ((t : ℤ) + m + 2) * h2 - b * hrel
  have hpos : ((t : ℤ) + m + 2) * (t + 2) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨t, t + 1, t + 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · zify; exact hab
  · zify; exact hbc
  · zify; exact key2.symm


/-- Entries `u, u+2, u+4` of row `2u+m+4` when `2u+m+8 = m^2`. -/
lemma ap_step2 (m u : ℕ) (hm : 4 ≤ m) (hu : 2 * u + m + 8 = m ^ 2) :
    HasThreeTermAP (2 * u + m + 4) := by
  set r := 2 * u + m + 4 with hr
  have g1 := choose_succ_rel r u
  have g2 := choose_succ_rel r (u + 1)
  have g3 := choose_succ_rel r (u + 2)
  have g4 := choose_succ_rel r (u + 3)
  have e1 : (r - u : ℕ) = u + m + 4 := by omega
  have e2 : (r - (u + 1) : ℕ) = u + m + 3 := by omega
  have e3 : (r - (u + 2) : ℕ) = u + m + 2 := by omega
  have e4 : (r - (u + 3) : ℕ) = u + m + 1 := by omega
  rw [e1] at g1
  rw [e2] at g2
  rw [e3] at g3
  rw [e4] at g4
  have pa : 0 < r.choose u := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose u : ℤ) with ha
  set b1 : ℤ := (r.choose (u + 1) : ℤ) with hb1
  set b : ℤ := (r.choose (u + 1 + 1) : ℤ) with hb
  set c1 : ℤ := (r.choose (u + 2 + 1) : ℤ) with hc1
  set c : ℤ := (r.choose (u + 3 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at g1 g2 g3 g4
  have hrel : (2 * u + m + 8 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hu
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hab1 : a < b1 := by nlinarith
  have hb1b : b1 < b := by nlinarith
  have hbc1 : b < c1 := by nlinarith
  have hc1c : c1 < c := by nlinarith
  have hA : b * ((u + 1) * (u + 2)) = a * ((u + m + 4) * (u + m + 3)) := by
    linear_combination ((u : ℤ) + 1) * g2 + ((u : ℤ) + m + 3) * g1
  have hC : c * ((u + 3) * (u + 4)) = b * ((u + m + 2) * (u + m + 1)) := by
    linear_combination ((u : ℤ) + 3) * g4 + ((u : ℤ) + m + 1) * g3
  have key : (a + c) * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) =
      2 * b * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) := by
    linear_combination (-(((u : ℤ) + 3) * (u + 4))) * hA + (((u : ℤ) + m + 4) * (u + m + 3)) * hC +
      b * (-(m : ℤ) ^ 2 - 4 * m * u - 11 * m - 4 * u ^ 2 - 22 * u - 30) * hrel
  have hpos : (((u : ℤ) + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4)) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨u, u + 2, u + 4, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have : a < b := lt_trans hab1 hb1b
    zify; exact this
  · have : b < c := lt_trans hbc1 hc1c
    zify; exact this
  · zify; exact key2.symm

/-- Binomial coefficients through factorials, for fast kernel evaluation. -/
def fc (r i : ℕ) : ℕ := r.factorial / (i.factorial * (r - i).factorial)

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
lemma small_check : ∀ r < 24, ∀ k < r + 1, ∀ j < k, ∀ i < j,
    (fc r i < fc r j ∧ fc r j < fc r k ∧ 2 * fc r j = fc r i + fc r k) →
    (r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23) := by
  decide +kernel

lemma small_rows (r : ℕ) (hr : r < 24) (h : HasThreeTermAP r) :
    r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
  obtain ⟨i, j, k, hij, hjk, hkr, h1, h2, h3⟩ := h
  rw [Nat.choose_eq_factorial_div_factorial (by omega : i ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r)] at h1 h3
  rw [Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h2
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h3
  exact small_check r hr k (by omega) j hjk i hij ⟨h1, h2, h3⟩

/-- The closed form of the statement. -/
def F (n : ℕ) : ℕ := if Even n then (n ^ 2 + 8 * n + 8) / 4 else (n ^ 2 + 10 * n + 9) / 4

lemma F_even (t : ℕ) : F (2 * t) = t ^ 2 + 4 * t + 2 := by
  have he : Even (2 * t) := even_two_mul t
  rw [F, if_pos he]
  have : (2 * t) ^ 2 + 8 * (2 * t) + 8 = 4 * (t ^ 2 + 4 * t + 2) := by ring
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

lemma F_odd (t : ℕ) : F (2 * t + 1) = t ^ 2 + 6 * t + 5 := by
  have he : ¬ Even (2 * t + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
  rw [F, if_neg he]
  have : (2 * t + 1) ^ 2 + 10 * (2 * t + 1) + 9 = 4 * (t ^ 2 + 6 * t + 5) := by ring
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The candidate enumeration of the rows, `f k = a (k + 1)`. -/
def f (k : ℕ) : ℕ :=
  if k = 0 then 7 else if k = 1 then 12 else if k = 2 then 14 else if k = 3 then 19
  else F (k + 1)

lemma f_big (k : ℕ) (hk : 4 ≤ k) : f k = F (k + 1) := by
  unfold f
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma F_lt (n : ℕ) : F n < F (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · rw [F_even, F_odd]; nlinarith
  · rw [F_odd, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, F_even]; nlinarith

lemma f_strictMono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> decide
  · rw [f_big k hk, f_big (k + 1) (by omega)]
    exact F_lt (k + 1)

lemma row_sq_sub_two (m : ℕ) (hm : 3 ≤ m) : HasThreeTermAP (m ^ 2 - 2) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
  have h1 : (s + 3) * (s + 3 - 1) = (s + 3) * (s + 2) := by congr 1
  rw [h1] at hw'
  have ht : 2 * (w - 2) + (s + 3) + 4 = (s + 3) ^ 2 := by
    have : 2 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_consecutive (s + 3) (w - 2) hm ht
  have hr : 2 * (w - 2) + (s + 3) + 2 = (s + 3) ^ 2 - 2 := by omega
  rwa [hr] at this

lemma row_sq_sub_four (m : ℕ) (hm : 4 ≤ m) : HasThreeTermAP (m ^ 2 - 4) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 4 := ⟨m - 4, by omega⟩
  have h1 : (s + 4) * (s + 4 - 1) = (s + 4) * (s + 3) := by congr 1
  rw [h1] at hw'
  have hu : 2 * (w - 4) + (s + 4) + 8 = (s + 4) ^ 2 := by
    have : 4 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_step2 (s + 4) (w - 4) hm hu
  have hr : 2 * (w - 4) + (s + 4) + 4 = (s + 4) ^ 2 - 4 := by omega
  rwa [hr] at this

lemma row_19 : HasThreeTermAP 19 := by
  refine ⟨4, 6, 7, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Nat.choose_eq_factorial_div_factorial (by omega : 4 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 6 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 7 ≤ 19)] <;> decide +kernel

lemma f_mem (k : ℕ) : HasThreeTermAP (f k) := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact row_sq_sub_two 3 (by omega)
    · exact row_sq_sub_four 4 (by omega)
    · exact row_sq_sub_two 4 (by omega)
    · exact row_19
  · rw [f_big k hk]
    rcases Nat.even_or_odd' (k + 1) with ⟨t, ht | ht⟩
    · rw [ht, F_even]
      have := row_sq_sub_two (t + 2) (by omega)
      have e : (t + 2) ^ 2 - 2 = t ^ 2 + 4 * t + 2 := by
        have : (t + 2) ^ 2 = t ^ 2 + 4 * t + 2 + 2 := by ring
        omega
      rwa [e] at this
    · rw [ht, F_odd]
      have := row_sq_sub_four (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 4 = t ^ 2 + 6 * t + 5 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 5 + 4 := by ring
        omega
      rwa [e] at this

lemma f_surj (h : H1) (r : ℕ) (hr : HasThreeTermAP r) : ∃ k, f k = r := by
  rcases Nat.lt_or_ge r 24 with hlt | hge
  · rcases small_rows r hlt hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, by rw [f_big 4 le_rfl, show 4 + 1 = 2 * 2 + 1 by rfl, F_odd]; norm_num⟩
    · exact ⟨5, by rw [f_big 5 (by omega), show 5 + 1 = 2 * 3 by rfl, F_even]; norm_num⟩
  · rcases h r hge hr with ⟨m, hm⟩ | ⟨m, hm⟩
    · have m6 : 6 ≤ m := by nlinarith
      refine ⟨2 * m - 5, ?_⟩
      rw [f_big _ (by omega), show 2 * m - 5 + 1 = 2 * (m - 2) by omega, F_even]
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
      rw [show s + 2 - 2 = s by omega]
      nlinarith
    · have m6 : 6 ≤ m := by nlinarith
      refine ⟨2 * m - 6, ?_⟩
      rw [f_big _ (by omega), show 2 * m - 6 + 1 = 2 * (m - 3) + 1 by omega, F_odd]
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      rw [show s + 3 - 3 = s by omega]
      nlinarith

lemma infinite_rows : (Set.ofPred HasThreeTermAP).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  exact ⟨f (x + 1), f_mem (x + 1), lt_of_lt_of_le (Nat.lt_succ_self x) (f_strictMono.id_le _)⟩

theorem main : H1 → type_of% @OMA.S_oeis_a062730.main := by
  intro h n hn
  have hinf := infinite_rows
  have hS : ∀ k, k ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred HasThreeTermAP),
      n < hf.toFinset.card } := fun k hf => absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := HasThreeTermAP) f
    (fun r hr => by
      obtain ⟨k, hk⟩ := f_surj h r hr
      exact ⟨k, hS k, hk⟩)
    (fun k _ => f_mem k) (f_strictMono.strictMonoOn _)
  have := heq (hS (n - 1))
  rw [a, ← this, f_big _ (by omega), show n - 1 + 1 = n by omega]
  rfl

end OMA.R_oeis_a062730_R1
