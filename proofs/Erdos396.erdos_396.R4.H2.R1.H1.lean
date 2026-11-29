import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R1
-- Credit: @futurum-dev

/-! Explicit witnesses: n = 1109591 for k = 2, n = 156090239 for k = 3 and n = 22003965899999 for k = 4. In each case
n + 1 is divisible by the required prime powers, and every prime p > 2k dividing some n - i (i <= k) divides it exactly
once and has a digit position j >= 2 with p ^ j <= 2 * (n mod p ^ j), which is one element of the counted set. -/

namespace OMA396Wit

lemma carry {n m p j : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h2 : ¬ p ^ 2 ∣ m) (hj : 2 ≤ j)
    (hc : p ^ j ≤ 2 * (n % p ^ j)) :
    m.factorization p ≤
      ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have h1 : m.factorization p ≤ 1 := by
    by_contra h
    exact h2 ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))
  have hle : p ^ j ≤ 2 * n := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  exact h1.trans (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le hp.one_lt hle⟩, hc⟩⟩)

lemma pr611069 : Nat.Prime 611069 := by norm_num

lemma pr3644743 : Nat.Prime 3644743 := by norm_num

lemma pr6057937 : Nat.Prime 6057937 := by norm_num

end OMA396Wit

open OMA396Wit in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1.H1 := by
  intro k hk2 hk4
  interval_cases k
  · refine ⟨1109591, by norm_num, ?_, ?_, ?_⟩
    · intro p hp hle
      have h2 := hp.two_le
      interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | norm_num
    · intro p hp h1 h2
      interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | norm_num
    · intro p hp hgt i hi
      interval_cases i
      · have e : (1109591 - 0 : ℕ) = 1109591 := by norm_num
        rw [e]
        by_cases hd : p ∣ 1109591
        · have hprod : (1109591 : ℕ) = ([7, 293, 541] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (1109591 - 1 : ℕ) = 1109590 := by norm_num
        rw [e]
        by_cases hd : p ∣ 1109590
        · have hprod : (1109590 : ℕ) = ([2, 5, 17, 61, 107] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (1109591 - 2 : ℕ) = 1109589 := by norm_num
        rw [e]
        by_cases hd : p ∣ 1109589
        · have hprod : (1109589 : ℕ) = ([3, 13, 23, 1237] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
  · refine ⟨156090239, by norm_num, ?_, ?_, ?_⟩
    · intro p hp hle
      have h2 := hp.two_le
      interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | norm_num
    · intro p hp h1 h2
      interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | norm_num
    · intro p hp hgt i hi
      interval_cases i
      · have e : (156090239 - 0 : ℕ) = 156090239 := by norm_num
        rw [e]
        by_cases hd : p ∣ 156090239
        · have hprod : (156090239 : ℕ) = ([31, 41, 127, 967] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (156090239 - 1 : ℕ) = 156090238 := by norm_num
        rw [e]
        by_cases hd : p ∣ 156090238
        · have hprod : (156090238 : ℕ) = ([2, 29, 367, 7333] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (156090239 - 2 : ℕ) = 156090237 := by norm_num
        rw [e]
        by_cases hd : p ∣ 156090237
        · have hprod : (156090237 : ℕ) = ([3, 181, 263, 1093] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (156090239 - 3 : ℕ) = 156090236 := by norm_num
        rw [e]
        by_cases hd : p ∣ 156090236
        · have hprod : (156090236 : ℕ) = ([2, 2, 23, 673, 2521] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
  · refine ⟨22003965899999, by norm_num, ?_, ?_, ?_⟩
    · intro p hp hle
      have h2 := hp.two_le
      interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | norm_num
    · intro p hp h1 h2
      interval_cases p <;> first | (exfalso; revert hp; norm_num; done) | norm_num
    · intro p hp hgt i hi
      interval_cases i
      · have e : (22003965899999 - 0 : ℕ) = 22003965899999 := by norm_num
        rw [e]
        by_cases hd : p ∣ 22003965899999
        · have hprod : (22003965899999 : ℕ) = ([19, 61, 31069, 611069] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp pr611069).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (22003965899999 - 1 : ℕ) = 22003965899998 := by norm_num
        rw [e]
        by_cases hd : p ∣ 22003965899998
        · have hprod : (22003965899998 : ℕ) = ([2, 17, 47, 2273, 6057937] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 4) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp pr6057937).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (22003965899999 - 2 : ℕ) = 22003965899997 := by norm_num
        rw [e]
        by_cases hd : p ∣ 22003965899997
        · have hprod : (22003965899997 : ℕ) = ([3, 37, 137, 397, 3644743] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 4) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp pr3644743).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (22003965899999 - 3 : ℕ) = 22003965899996 := by norm_num
        rw [e]
        by_cases hd : p ∣ 22003965899996
        · have hprod : (22003965899996 : ℕ) = ([2, 2, 71, 79, 19181, 51131] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
      · have e : (22003965899999 - 4 : ℕ) = 22003965899995 := by norm_num
        rw [e]
        by_cases hd : p ∣ 22003965899995
        · have hprod : (22003965899995 : ℕ) = ([5, 23, 877, 10037, 21737] : List ℕ).prod := by
            norm_num [List.prod_cons, List.prod_nil]
          rw [hprod] at hd
          obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
          simp at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            omega
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3) (by norm_num)
          · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpa
            subst this
            exact carry hp (by norm_num) (by norm_num) (by norm_num : 2 ≤ 2) (by norm_num)
        · rw [Nat.factorization_eq_zero_of_not_dvd hd]
          exact Nat.zero_le _
