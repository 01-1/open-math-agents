import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R1.H2.R1

Credit: @Kay0k1. The step is the branch where 11 is the only repeated odd prime of `n`, `e = n.factorization 11`
with `128 ∣ e`, the 2-adic valuations 14 and 15 of `e` excluded, and `a = padicValNat 2 n` with `a % 4 = 2`.

Proved here: the 2-adic valuation `t` of `e` is not 7, 8, 9, 10, 11, 16 or 19. If `e % (2 * 2 ^ t) = 2 ^ t` then
`1 + 11 ^ (2 ^ t)` divides `1 + 11 ^ e`. For each of these `t` a divisor `D` of `1 + 11 ^ (2 ^ t)` with
`D % 3 = 2` is known (prime factors from FactorDB; the divisibility and the residues are checked by the kernel), so
`D` has a prime factor `q` with `q % 3 = 2`, which is neither 2, 5 nor 11. By the lemma `layer` of the parent
reduction, `q + 1` would be a second source of 3 besides `5 + 1`: impossible. The divisors:
`t = 7`: `D = 111489577217`,
`t = 8`: `D = 15190529`,
`t = 9`: `D = 1578535964835518545627495431146947018052208210150401`,
`t = 10`: `D = 42237203863381694192672035203997697`,
`t = 11`: `D = 3351550775297`,
`t = 16`: `D = 149300051969`,
`t = 19`: `D = 70254593`.

The hypotheses are the remaining valuations: `H1` is `t = 12`, `H2` is `t = 13`, `H3` is `t ∈ {17, 18}`,
`H4` is `t ≥ 20` (other conditions unchanged).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1 (layer)

/-- The case where the 2-adic valuation of `e` is 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8192 = 4096 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- The case where the 2-adic valuation of `e` is 13. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 16384 = 8192 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- The case where the 2-adic valuation of `e` is 17 or 18. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    131072 ∣ n.factorization 11 → ¬ 524288 ∣ n.factorization 11 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- The case where the 2-adic valuation of `e` is at least 20. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    1048576 ∣ n.factorization 11 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ r : ℕ, r.Prime → Odd r → r ∣ padicValNat 2 n → 131 ≤ r) → padicValNat 2 n ≤ A

/-- A number that is `2 mod 3` has a prime factor that is `2 mod 3`. -/
theorem exists_prime_two_mod_three : ∀ m : ℕ, m % 3 = 2 → ∃ q, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hdvd := Nat.minFac_dvd m
    by_cases h2 : m.minFac % 3 = 2
    · exact ⟨_, hq, hdvd, h2⟩
    · have h0 : m.minFac % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ m := (Nat.dvd_of_mod_eq_zero h0).trans hdvd
        omega
      have h1 : m.minFac % 3 = 1 := by omega
      set p := m.minFac with hp
      obtain ⟨k, hk⟩ := hdvd
      have hk3 : k % 3 = 2 := by
        have h' : (p * k) % 3 = 2 := by rw [← hk]; exact hm
        rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at h'
        exact h'
      have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hk3; simp at hk3
        · exact h
      have hk_lt : k < m := by
        have := hq.two_le
        rw [hk]
        nlinarith
      obtain ⟨q, hq', hqk, hq3⟩ := ih k hk_lt hk3
      exact ⟨q, hq', hk ▸ Dvd.dvd.mul_left hqk _, hq3⟩

/-- One more factor 2 in `e`: if `m ∣ e` and `e % (2 * m) ≠ m` then `2 * m ∣ e`. -/
theorem step {e m : ℕ} (hm : 0 < m) (h : m ∣ e) (h' : e % (2 * m) ≠ m) : 2 * m ∣ e := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨u, by ring⟩
  · exfalso
    apply h'
    rw [show m * (2 * u + 1) = m + 2 * m * u by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A divisor `D = 2 mod 3` of `1 + 11 ^ d` rules out the level `e % (2 * d) = d`. -/
theorem kill {n d D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) (h5n : 5 ∣ n) (hl : n.factorization 11 % (2 * d) = d)
    (hD : D ∣ 1 + 11 ^ d) (h3 : D % 3 = 2) (h2 : D % 2 = 1) (h5 : D % 5 ≠ 0) (h11 : D % 11 ≠ 0) : False := by
  obtain ⟨q, hq, hqD, hq3⟩ := exists_prime_two_mod_three D h3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqD
    omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqD
    omega
  have hq11 : q ≠ 11 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqD
    omega
  exact layer hn hs h5n hl q hq hq2 hq11 hq5 (hqD.trans hD) (by omega)

theorem ex7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 256 ≠ 128 := fun hl =>
  kill (d := 128) (D := 111489577217) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 512 ≠ 256 := fun hl =>
  kill (d := 256) (D := 15190529) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 1024 ≠ 512 := fun hl =>
  kill (d := 512) (D := 1578535964835518545627495431146947018052208210150401) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 2048 ≠ 1024 := fun hl =>
  kill (d := 1024) (D := 42237203863381694192672035203997697) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 4096 ≠ 2048 := fun hl =>
  kill (d := 2048) (D := 3351550775297) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 131072 ≠ 65536 := fun hl =>
  kill (d := 65536) (D := 149300051969) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ex19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h5n : 5 ∣ n) : n.factorization 11 % 1048576 ≠ 524288 := fun hl =>
  kill (d := 524288) (D := 70254593) hn hs h5n (by omega) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n hn hs h128 h14 h15 ha h20 h28 h3n h5n h7n h13 hr => ?_⟩
  have e8 : 256 ∣ n.factorization 11 := step (m := 128) (by norm_num) h128 (by simpa using ex7 hn hs h5n)
  have e9 : 512 ∣ n.factorization 11 := step (m := 256) (by norm_num) e8 (by simpa using ex8 hn hs h5n)
  have e10 : 1024 ∣ n.factorization 11 := step (m := 512) (by norm_num) e9 (by simpa using ex9 hn hs h5n)
  have e11 : 2048 ∣ n.factorization 11 := step (m := 1024) (by norm_num) e10 (by simpa using ex10 hn hs h5n)
  have e12 : 4096 ∣ n.factorization 11 := step (m := 2048) (by norm_num) e11 (by simpa using ex11 hn hs h5n)
  by_cases c12 : n.factorization 11 % 8192 = 4096
  · exact le_trans (h1 n hn hs c12 ha h20 h28 h3n h5n h7n h13 hr) (by omega)
  have e13 : 8192 ∣ n.factorization 11 := step (m := 4096) (by norm_num) e12 (by simpa using c12)
  by_cases c13 : n.factorization 11 % 16384 = 8192
  · exact le_trans (h2 n hn hs c13 ha h20 h28 h3n h5n h7n h13 hr) (by omega)
  have e14 : 16384 ∣ n.factorization 11 := step (m := 8192) (by norm_num) e13 (by simpa using c13)
  have e15 : 32768 ∣ n.factorization 11 := step (m := 16384) (by norm_num) e14 (by simpa using h14)
  have e16 : 65536 ∣ n.factorization 11 := step (m := 32768) (by norm_num) e15 (by simpa using h15)
  have e17 : 131072 ∣ n.factorization 11 :=
    step (m := 65536) (by norm_num) e16 (by simpa using ex16 hn hs h5n)
  by_cases c19 : 524288 ∣ n.factorization 11
  · have e20 : 1048576 ∣ n.factorization 11 :=
      step (m := 524288) (by norm_num) c19 (by simpa using ex19 hn hs h5n)
    exact le_trans (h4 n hn hs e20 ha h20 h28 h3n h5n h7n h13 hr) (by omega)
  · exact le_trans (h3 n hn hs e17 c19 ha h20 h28 h3n h5n h7n h13 hr) (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1_H2_R1
