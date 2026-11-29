import OMAStatements.S_oeis_a096091
import Mathlib

namespace OMA.P096091

open OMA.S_oeis_a096091

lemma pow_mod9 (k : ℕ) : (10 : ℕ) ^ k % 9 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e : (10 : ℕ) ^ (k + 1) = 10 * 10 ^ k := by ring
    rw [e]
    generalize (10 : ℕ) ^ k = x at ih ⊢
    omega

lemma lt_ten_pow (N : ℕ) : N < 10 ^ N := by
  induction N with
  | zero => norm_num
  | succ k ih =>
    have e : (10 : ℕ) ^ (k + 1) = 10 * 10 ^ k := by ring
    rw [e]
    generalize (10 : ℕ) ^ k = x at ih ⊢
    omega

lemma digits_witness (i : ℕ) :
    Nat.digits 10 (10 ^ (i + 2) + 5) = 5 :: (List.replicate (i + 1) 0 ++ [1]) := by
  have hone : Nat.digits 10 1 = [1] := by norm_num
  have h10 : Nat.digits 10 (10 ^ (i + 1)) = List.replicate (i + 1) 0 ++ [1] := by
    have h := Nat.digits_base_pow_mul (b := 10) (k := i + 1) (m := 1) (by norm_num) (by norm_num)
    rw [mul_one] at h
    rw [h, hone]
  have hb : (1 : ℕ) < 10 := by norm_num
  have hpos : 0 < 10 ^ (i + 2) + 5 := by positivity
  have e0 : (10 : ℕ) ^ (i + 2) = 10 * 10 ^ (i + 1) := by ring
  have e1 : (10 ^ (i + 2) + 5) % 10 = 5 := by
    rw [e0]
    generalize (10 : ℕ) ^ (i + 1) = x
    omega
  have e2 : (10 ^ (i + 2) + 5) / 10 = 10 ^ (i + 1) := by
    rw [e0]
    generalize (10 : ℕ) ^ (i + 1) = x
    omega
  rw [Nat.digits_def' hb hpos, e1, e2, h10]

lemma sorted_desc_witness (i : ℕ) :
    sortedDigits [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (10 ^ (i + 2) + 5)
      = List.replicate (i + 1) 0 ++ [1, 5] := by
  simp only [sortedDigits, digits_witness i]
  simp [List.count_cons, List.count_append, List.count_replicate]

lemma sorted_asc_witness (i : ℕ) :
    sortedDigits [9, 8, 7, 6, 5, 4, 3, 2, 1, 0] (10 ^ (i + 2) + 5)
      = [5, 1] ++ List.replicate (i + 1) 0 := by
  simp only [sortedDigits, digits_witness i]
  simp [List.count_cons, List.count_append, List.count_replicate]

lemma ofDigits_51 : Nat.ofDigits 10 [1, 5] = 51 := by
  rfl

lemma ofDigits_15 : Nat.ofDigits 10 [5, 1] = 15 := by
  rfl

lemma witness_mem (i : ℕ) : A004185 (10 ^ (i + 2) + 5) ∣ A004186 (10 ^ (i + 2) + 5) := by
  have hA : A004186 (10 ^ (i + 2) + 5) = 10 ^ (i + 1) * 51 := by
    unfold A004186
    rw [sorted_desc_witness, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate, ofDigits_51, zero_add]
  have hB : A004185 (10 ^ (i + 2) + 5) = 15 := by
    unfold A004185
    rw [sorted_asc_witness, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, ofDigits_15,
      mul_zero, add_zero]
  rw [hA, hB]
  refine Dvd.intro (10 ^ i * 34) ?_
  ring

lemma witness_not_form (i d m k : ℕ) (hd1 : 1 < d) (hd2 : d < 10) :
    10 ^ (i + 2) + 5 ≠ d * 10 ^ m * ((10 ^ k - 1) / 9) := by
  intro h
  have e : (10 : ℕ) ^ (i + 2) = 100 * 10 ^ i := by ring
  rw [e] at h
  clear e
  have hy : 0 < (10 : ℕ) ^ i := by positivity
  generalize (10 : ℕ) ^ i = y at h hy
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [pow_zero, mul_one] at h
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with hk' | hk'
      · subst hk'
        have e6 : ((10 : ℕ) ^ 0 - 1) / 9 = 0 := by norm_num
        rw [e6] at h
        omega
      · subst hk'
        have e5 : ((10 : ℕ) ^ 1 - 1) / 9 = 1 := by norm_num
        rw [e5] at h
        omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hx := pow_mod9 j
      have e2 : (10 : ℕ) ^ (j + 2) = 100 * 10 ^ j := by ring
      rw [e2] at h
      generalize (10 : ℕ) ^ j = x at h hx
      obtain ⟨t, ht⟩ : ∃ t, (100 * x - 1) / 9 = 100 * t + 11 :=
        ⟨(100 * x - 1) / 9 / 100, by omega⟩
      rw [ht] at h
      have e3 : d * (100 * t + 11) = 100 * (d * t) + 11 * d := by ring
      rw [e3] at h
      generalize d * t = w at h
      omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e4 : d * 10 ^ (j + 1) * ((10 ^ k - 1) / 9) = 10 * (d * 10 ^ j * ((10 ^ k - 1) / 9)) := by
      ring
    rw [e4] at h
    generalize d * 10 ^ j * ((10 ^ k - 1) / 9) = w at h
    omega

end OMA.P096091

open OMA.S_oeis_a096091 OMA.P096091 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096091.main := by
  intro N
  refine ⟨10 ^ (N + 2) + 5, ?_, witness_mem N, ?_⟩
  · have h := lt_ten_pow (N + 2)
    omega
  · rintro ⟨d, m, k, h1, h2, h⟩
    exact witness_not_form N d m k h1 h2 h
