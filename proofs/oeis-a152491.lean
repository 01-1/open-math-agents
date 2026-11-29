import OMAStatements.S_oeis_a152491
import Mathlib

/-!
Proof for A152491. For n > 0 the digit sum S is positive, and a positive integer c with
1/c = 1/n + 1/S exists exactly when n + S divides n * S. As n * S + S^2 = (n + S) * S, then
n + S divides S^2, so n + S ≤ S^2. With L decimal digits, S ≤ 9 L and 10^L ≤ 10 n, so
10^L < 810 L^2, which forces L ≤ 4; hence S ≤ 36 and n < 1296. A finite check below 1296, with
the digit sum written as n % 10 + n / 10 % 10 + n / 100 % 10 + n / 1000 % 10, leaves exactly
2, 4, 6, 8, 18 and 72.
-/

namespace OMA.P_oeis_a152491

/-- One step of the decimal digit-sum recursion, valid also at `n = 0`. -/
theorem ds_step (n : ℕ) : (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

/-- The digit sum of a number below `10^4`. -/
theorem ds_four (n : ℕ) (h : n < 10000) :
    (Nat.digits 10 n).sum = n % 10 + n / 10 % 10 + n / 100 % 10 + n / 1000 % 10 := by
  rw [ds_step, ds_step (n / 10), ds_step (n / 10 / 10), ds_step (n / 10 / 10 / 10)]
  have h4 : n / 10 / 10 / 10 / 10 = 0 := by omega
  rw [h4, Nat.digits_zero, List.sum_nil]
  omega

/-- The digit sum of a positive number is positive. -/
theorem ds_pos : ∀ n : ℕ, 0 < n → 0 < (Nat.digits 10 n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [ds_step]
    by_cases h : n % 10 = 0
    · have := ih (n / 10) (by omega) (by omega)
      omega
    · omega

/-- Each decimal digit is at most 9. -/
theorem ds_le_len (n : ℕ) : (Nat.digits 10 n).sum ≤ 9 * (Nat.digits 10 n).length := by
  have h : ∀ x ∈ Nat.digits 10 n, x ≤ 9 := fun x hx => by
    have := Nat.digits_lt_base (by norm_num : 1 < 10) hx
    omega
  have := List.sum_le_card_nsmul _ 9 h
  rw [smul_eq_mul] at this
  omega

theorem pow_big (k : ℕ) : 810 * (k + 5) ^ 2 < 10 ^ (k + 5) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e1 : (k + 1 + 5) ^ 2 = k ^ 2 + 12 * k + 36 := by ring
    have e2 : (k + 5) ^ 2 = k ^ 2 + 10 * k + 25 := by ring
    have h1 : 810 * (k + 1 + 5) ^ 2 ≤ 10 * (810 * (k + 5) ^ 2) := by
      rw [e1, e2]; linarith [Nat.zero_le (k ^ 2), Nat.zero_le k]
    have h2 : 10 ^ (k + 1 + 5) = 10 * 10 ^ (k + 5) := by ring
    omega

/-- The size bound: a solution is below `1296`. -/
theorem bound (n : ℕ) (hn : 0 < n)
    (hd : n + (Nat.digits 10 n).sum ∣ n * (Nat.digits 10 n).sum) : n < 1296 := by
  have hS : 0 < (Nat.digits 10 n).sum := ds_pos n hn
  have h5 := ds_le_len n
  have h6 : 10 ^ (Nat.digits 10 n).length ≤ 10 * n :=
    Nat.base_pow_length_digits_le 10 n (by norm_num) hn.ne'
  generalize (Nat.digits 10 n).sum = S at hS hd h5
  generalize (Nat.digits 10 n).length = L at h5 h6
  have h2 : n + S ∣ S * S := by
    have h3 : n + S ∣ n * S + S * S := ⟨S, by ring⟩
    exact (Nat.dvd_add_right hd).mp h3
  have h4 : n + S ≤ S * S := Nat.le_of_dvd (Nat.mul_pos hS hS) h2
  have h7 : S * S ≤ (9 * L) * (9 * L) := Nat.mul_le_mul h5 h5
  have hL4 : L ≤ 4 := by
    by_contra hc
    obtain ⟨k, hk⟩ : ∃ k, L = k + 5 := ⟨L - 5, by omega⟩
    have := pow_big k
    rw [← hk] at this
    nlinarith
  have h8 : (9 * L) * (9 * L) ≤ 36 * 36 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- For positive `n` and `S`, a positive integer `c` with `1/c = 1/n + 1/S` exists exactly when
`n + S` divides `n * S`. -/
theorem iff_dvd (n S : ℕ) (hn : 0 < n) (hS : 0 < S) :
    (∃ c : ℕ, 0 < c ∧ (1 : ℚ) / c = 1 / n + 1 / (S : ℚ)) ↔ n + S ∣ n * S := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hS' : (S : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨c, hc, h⟩
    have hc' : (c : ℚ) ≠ 0 := by positivity
    rw [div_add_div _ _ hn' hS', div_eq_div_iff hc' (mul_ne_zero hn' hS')] at h
    refine ⟨c, ?_⟩
    have : ((n * S : ℕ) : ℚ) = ((n + S) * c : ℕ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨c, hc⟩
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, mul_zero] at hc
        exact absurd hc (Nat.mul_pos hn hS).ne'
      · exact h0
    refine ⟨c, hcpos, ?_⟩
    have hc' : (c : ℚ) ≠ 0 := by positivity
    have hq : (n : ℚ) * S = (n + S) * c := by exact_mod_cast hc
    rw [div_add_div _ _ hn' hS', div_eq_div_iff hc' (mul_ne_zero hn' hS')]
    linarith

theorem finite_check : ∀ n < 1296, 0 < n →
    n + (n % 10 + n / 10 % 10 + n / 100 % 10 + n / 1000 % 10) ∣
      n * (n % 10 + n / 10 % 10 + n / 100 % 10 + n / 1000 % 10) →
    n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 18 ∨ n = 72 := by
  decide +kernel

end OMA.P_oeis_a152491

theorem OMA.solution : type_of% @OMA.S_oeis_a152491.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hc⟩
    have hS := OMA.P_oeis_a152491.ds_pos n hn
    have hd := (OMA.P_oeis_a152491.iff_dvd n _ hn hS).mp hc
    have hb := OMA.P_oeis_a152491.bound n hn hd
    rw [OMA.P_oeis_a152491.ds_four n (by omega)] at hd
    exact OMA.P_oeis_a152491.finite_check n hb hn hd
  · intro h
    have hn : 0 < n ∧ n < 10000 := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨hn.1, (OMA.P_oeis_a152491.iff_dvd n _ hn.1 (OMA.P_oeis_a152491.ds_pos n hn.1)).mpr ?_⟩
    rw [OMA.P_oeis_a152491.ds_four n hn.2]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

