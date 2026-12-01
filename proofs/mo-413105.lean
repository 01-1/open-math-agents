import OMAStatements.S_mo_413105

namespace OMA.X_mo_413105

private lemma factors {n p : ℕ} (hn : 1 < n) (hp : n.primeFactors = {p}) :
    ∃ k : ℕ, 0 < k ∧ n = p ^ k := by
  have h := Nat.prod_primeFactors_pow_factorization (n := n) (by omega)
  rw [hp, Finset.prod_singleton] at h
  refine ⟨n.factorization p, Nat.pos_of_ne_zero (fun hz => ?_), h⟩
  rw [hz, pow_zero] at h
  omega

private lemma two_power_mod8 (a : ℕ) (ha : 3 ≤ a) : (2 : ZMod 8) ^ a = 0 := by
  rw [show a = 3 + (a - 3) by omega, pow_add]
  have hz : (2 : ZMod 8) ^ 3 = 0 := by decide
  rw [hz, zero_mul]

private lemma three_power_mod8 (a : ℕ) :
    ((3 : ZMod 8) ^ a) = if a % 2 = 0 then 1 else 3 := by
  have hs : (3 : ZMod 8) ^ 2 = 1 := by decide
  by_cases h : a % 2 = 0
  · rw [if_pos h]
    nth_rw 1 [show a = 2 * (a / 2) by omega]
    rw [pow_mul, hs, one_pow]
  · rw [if_neg h]
    nth_rw 1 [show a = 2 * (a / 2) + 1 by omega]
    rw [pow_succ, pow_mul, hs, one_pow, one_mul]

private lemma two_then_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 ^ a + 1 = 3 ^ b) : 2 ^ a = 2 ∨ 2 ^ a = 8 := by
  by_cases ha3 : 3 ≤ a
  swap
  · interval_cases a
    · exact Or.inl (by decide)
    · norm_num at h
      by_cases h1 : b = 1
      · simp [h1] at h
      · have h9 : 9 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ b)
        omega
  have hz : (3 : ZMod 8) ^ b = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod 8)) h
    push_cast at he
    rw [two_power_mod8 a ha3, zero_add] at he
    exact he.symm
  have hbE : b % 2 = 0 := by
    by_contra hn
    rw [three_power_mod8, if_neg hn] at hz
    exact (by decide : (3 : ZMod 8) ≠ 1) hz
  let t := 3 ^ (b / 2)
  have ht : 3 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 1 ≤ b / 2)
  have ht2 : t ^ 2 = 3 ^ b := by
    dsimp [t]
    rw [← pow_mul, show b / 2 * 2 = b by omega]
  have hprod : (t - 1) * (t + 1) = 2 ^ a := by
    have hq : t ^ 2 - 1 = 2 ^ a := by simp [ht2, ← h]
    calc
      (t - 1) * (t + 1) = t ^ 2 - (1 : ℕ) ^ 2 := by rw [Nat.sq_sub_sq] <;> ring
      _ = 2 ^ a := by simpa using hq
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨t + 1, hprod.symm⟩
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    ⟨t - 1, hprod.symm.trans (Nat.mul_comm _ _)⟩
  have huv : u < v := by
    by_contra! hvu
    have hle : 2 ^ v ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hvu
    omega
  have hu1 : u ≤ 1 := by
    by_contra! hu2
    have hm1 : 4 ∣ t - 1 := by rw [hu]; exact pow_dvd_pow 2 hu2
    have hm2 : 4 ∣ t + 1 := by rw [hv]; exact pow_dvd_pow 2 ((show 2 ≤ u from hu2).trans huv.le)
    have he : (t + 1) - (t - 1) = 2 := by omega
    exact (by decide : ¬ (4 : ℕ) ∣ 2) (he ▸ Nat.dvd_sub hm2 hm1)
  have ht3 : t = 3 := by
    interval_cases u <;> norm_num at hu <;> omega
  exact Or.inr (by rw [← hprod, ht3])

private lemma three_then_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 3 ^ a + 1 = 2 ^ b) : 3 ^ a = 3 := by
  have hb2 : b ≤ 2 := by
    by_contra! hb3
    have he := congrArg (fun n : ℕ => (n : ZMod 8)) h
    push_cast at he
    rw [two_power_mod8 b hb3, three_power_mod8] at he
    split at he
    · exact (by decide : ¬ ((1 : ZMod 8) + 1 = 0)) he
    · exact (by decide : ¬ ((3 : ZMod 8) + 1 = 0)) he
  have hp : 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  interval_cases b <;> norm_num at h <;> omega

end OMA.X_mo_413105

open OMA.X_mo_413105

theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    constructor
    · rintro ⟨hn, h2, h3⟩
      obtain ⟨a, ha, he⟩ := factors hn h2
      obtain ⟨b, hb, he'⟩ := factors (n := n + 1) (by omega) h3
      have heq := two_then_three ha hb (by rw [← he, ← he'])
      simpa [he] using heq
    · intro hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl
      · exact ⟨by decide, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · exact ⟨by decide, Nat.primeFactors_prime_pow (by decide : (3 : ℕ) ≠ 0) Nat.prime_two,
          Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_three⟩
  · ext n
    constructor
    · rintro ⟨hn, h3, h2⟩
      obtain ⟨a, ha, he⟩ := factors hn h3
      obtain ⟨b, hb, he'⟩ := factors (n := n + 1) (by omega) h2
      have heq := three_then_two ha hb (by rw [← he, ← he'])
      exact he.trans heq
    · rintro rfl
      exact ⟨by decide, Nat.prime_three.primeFactors,
        Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_two⟩
  · intro n hn
    simp only [Nat.mem_primeFactors, Nat.prime_two, true_and, show n ≠ 0 by omega,
      show n + 1 ≠ 0 by omega, and_true]
    omega
