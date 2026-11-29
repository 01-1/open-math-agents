import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3
-- Credit: @edzhuang
-- The refined carry criterion. Compare p-adic valuations prime by prime:
--   * the valuation of n (n - 1) ... (n - k) is the sum of the valuations of its factors;
--   * by Kummer's theorem (Nat.factorization_choose) the valuation of choose (2n) n is the number of
--     j in [1, 2n] with p ^ j <= 2 * (n % p ^ j);
--   * a prime p > k divides at most one of the k + 1 consecutive factors, so the sum has one term.

namespace OMA.P_Erdos396_R1_H2_R3_H1

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : Nat.descFactorial n m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (Nat.descFactorial n m).factorization p =
      ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

/-- Kummer's theorem for the central binomial coefficient, with the range used by the step. -/
lemma carries (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hlog : Nat.log p (2 * n) < 2 * n + 1 := by
    have h := Nat.log_le_self p (2 * n)
    omega
  rw [Nat.factorization_choose hp (by omega) hlog]
  congr 1
  apply Finset.filter_congr
  intro j _
  have h2 : 2 * n - n = n := by omega
  rw [h2]
  omega

/-- A prime larger than k divides at most one of n, n - 1, ..., n - k. -/
lemma not_dvd_other {n k p i j : ℕ} (hnk : k < n) (hpk : k < p)
    (hi : i < k + 1) (hj : j < k + 1) (hne : i ≠ j) (hdiv : p ∣ n - i) :
    ¬ p ∣ n - j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := hdiv
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hd : p ∣ j - i := ⟨a - b, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ i - j := ⟨b - a, by rw [Nat.mul_sub]; omega⟩
    have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
    omega

end OMA.P_Erdos396_R1_H2_R3_H1

open OMA.P_Erdos396_R1_H2_R3_H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3.H1 := by
  intro k n hkn hs hl
  rw [← Nat.factorization_le_iff_dvd (descFactorial_ne_zero_of_le (by omega))
    (Nat.centralBinom_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · rw [factorization_descFactorial_eq_sum (by omega) p, carries p n hp]
    by_cases hpk : p ≤ k
    · rw [Finset.sum_congr rfl (fun i _ => Nat.factorization_def (n - i) hp)]
      exact hs p hp hpk
    · have hpk' : k < p := by omega
      by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
      · obtain ⟨i₀, hi₀, hdiv₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.mem_range] at hi₀
          rw [Nat.factorization_def _ hp]
          exact hl p hp hpk' i₀ (by omega) hdiv₀
        · intro j hj hne
          rw [Finset.mem_range] at hi₀ hj
          exact Nat.factorization_eq_zero_of_not_dvd
            (not_dvd_other hkn hpk' hi₀ hj hne.symm hdiv₀)
        · intro hnot
          exact absurd hi₀ hnot
      · have hzero : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 :=
          Finset.sum_eq_zero fun i hi =>
            Nat.factorization_eq_zero_of_not_dvd fun hdiv => hex ⟨i, hi, hdiv⟩
        rw [hzero]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
