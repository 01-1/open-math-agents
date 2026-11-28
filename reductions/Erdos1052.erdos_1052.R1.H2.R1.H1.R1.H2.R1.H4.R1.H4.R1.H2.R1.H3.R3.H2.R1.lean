import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2
-- Credit: @albertmorenos

/-!
# The `19 ∣ n`, `¬ 13 ∣ n` branch for `z = 257`, `32 ∣ e`, `a ≡ 8 (mod 16)`, `a ≥ 24`

Write `P` for the simple odd primes of `n` (every odd prime but `257`). In this branch `5` is the only
`p ∈ P` with `3 ∣ p + 1` and `19` the only one with `5 ∣ p + 1`, so every other `p ∈ P` is `1 (mod 3)`.

1. `31 ∉ P` is impossible: a case split on `127 ∈ P`, `37 ∈ P` (the possible kept parent of `19`),
   then `73` (of `37`) and `223` (of `7`), each leaf closed by the abundancy bound `close257` (weights on
   the chains `3 ← 5 ← 19 ← 37 ← …`, `7 ← …`, `127 ← …`) or by `lower_kill` (a subset with
   abundancy `≥ 2`).
2. `31 ∈ P` forces `37, 61, 127, 151 ∉ P` (each would push the abundancy of `{3, 5, 7, 19, 31, ·}`
   to `≥ 2`). What is left is split on the kept parent `223` of `7`:
   H1 (`223 ∣ n`) and H2 (`¬ 223 ∣ n`).
   Near this branch the abundancy comes within `0.002` of `2`, so the closing bound needs finer
   constants than `close257` (for the Mersenne and `257`-type leaves) or more case splits.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  master_gen mersenne_bound two_pow_of_no_odd_prime one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill
  far_step zleaves_one)

/-- `31 ∣ n` and `223 ∣ n` (the kept parent of `7` is `223`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n →
    padicValNat 2 n ≤ A

/-- `31 ∣ n` and `¬ 223 ∣ n`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → ¬ 223 ∣ n →
    padicValNat 2 n ≤ A

-- Section 1. The closing bound for `z = 257` (copied from the parent reduction, where it is private).

theorem zl257 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
        ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
          (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))) := by
  refine zleaves_one (z := 257) (s := 5) (q0 := 4111) (by norm_num) (by norm_num) (by norm_num)
    ?_ hLp hleaf
  intro k hk1 hk5 hp
  interval_cases k <;> first | rfl | (norm_num at hp)

theorem close257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hM : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) *
      ((β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hMb : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hpos x hxL, hBq x hxL⟩
    · exact h1
  have hZ1 : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hZ2 := zl257 (fun x hx => hP x (hLP hx)) hleaf
  have hZ := hZ1.trans hZ2
  have hZ0 : (0 : ℚ) ≤ ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x :=
    Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity
  have hLprod : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) *
        ((257 : ℚ) ^ 2 / ((257 : ℚ) ^ 2 - 3) *
          ((((4111 : ℕ) : ℚ) + 1) / (((4111 : ℕ) : ℚ) - 1) *
            (((2 ^ 5 * 257 : ℕ) : ℚ) / (((2 ^ 5 * 257 : ℕ) : ℚ) - 2)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hMb hZ hZ0 hM0
  have hpow : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
    have hle : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hdiv : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 24 := one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hkk : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2 := by
    have hpow2 : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    have hpos2 : (0 : ℚ) < (257 : ℚ) ^ 2 := by positivity
    have hpose : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
    push_cast
    rw [div_le_div_iff₀ hpose hpos2]
    nlinarith
  have hfront : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 24) * ((1 + (257 : ℚ) ^ 2) / (257 : ℚ) ^ 2) :=
    mul_le_mul hpow hkk (by positivity) (by positivity)
  have hL0 : (0 : ℚ) ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have htot := hmain.trans (mul_le_mul hfront hLprod hL0 (by positivity))
  linarith

-- Section 2. Arithmetic helpers and kept-parent lower bounds.
theorem mod3_of_unique {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hno3 : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have h1 : p % 3 ≠ 0 := fun h0 => hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
    (Nat.dvd_of_mod_eq_zero h0)).symm
  have h2 : p % 3 ≠ 2 := fun h2 => hno3 (Nat.dvd_of_mod_eq_zero (by omega))
  omega


-- Section 1b. Lower bounds for kept parents (each candidate below the bound is excluded explicitly).

theorem nx19_151 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hne : p ∉ ({37} : Finset ℕ))
    : 151 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 9 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx7_223 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({13} : Finset ℕ))
    : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 33 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx37_3181 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 31} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({73} : Finset ℕ))
    : 3181 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 87 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 11 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 31 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx127_39877 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 31} : Finset ℕ), ¬ q ∣ p + 1)
    : 39877 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 315 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 13 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 31 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 37 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 29 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 61 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 73 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 103 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 7 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 17 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 71 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 37 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

theorem nx7_1777 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hd : 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c')
    (hbad : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1)
    (hsq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1)
    (hx : ∀ q ∈ ({13, 19, 31, 43, 61, 67, 73} : Finset ℕ), ¬ q ∣ p + 1)
    (hne : p ∉ ({13, 223} : Finset ℕ))
    : 1777 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hkK : k ≤ 255 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  clear hk
  interval_cases k
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (by decide) hne)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 31 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 43 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 13 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 61 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 67 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 73 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hx 19 (by decide) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hbad 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact absurd (hl 5 (by norm_num) (by norm_num) (by decide) (by norm_num)) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (exact hsq 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · (norm_num at hp)
  · omega
  · omega
  · omega
  · omega

-- Section 2. Facts shared by every case of the branch `3, 5, 7, 19 ∈ P`, `13 ∉ P`.

theorem base_facts {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) :
    (∀ p ∈ P, 3 ∣ p + 1 → p = 5) ∧ (∀ p ∈ P, 5 ∣ p + 1 → p = 19) ∧
    (∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q % 3 = 2 → q ≠ 5 → ¬ q ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q * q ∣ p + 1) ∧
    (∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∈ P) ∧
    (∀ p ∈ P, ∀ p' ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∣ p' + 1 →
      p = p') := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have n257 : ∀ q : ℕ, q ≠ 257 → q ∉ ({257} : Finset ℕ) := fun q hq h =>
    hq (Finset.mem_singleton.mp h)
  have hu3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp h3p =>
    F3 3 (by norm_num) (by norm_num) (by decide) p hp 5 h5P h3p (by decide)
  have hu5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp h5p =>
    F3 5 (by norm_num) (by norm_num) (by decide) p hp 19 h19P h5p (by decide)
  have hmod : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 := fun p hp hp3 hp5 =>
    mod3_of_unique (hP p hp).1 hp3 (fun h3p => hp5 (hu3 p hp h3p))
  refine ⟨hu3, hu5, hmod, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hq2 hq257 hq3 hq5 hd
    have hqP := F1 q hq hq2 (n257 q hq257) p hp hd
    have := hmod q hqP (by omega) hq5
    omega
  · intro p hp q hq hq2 hq257
    exact F6 q hq hq2 (n257 q hq257) p hp
  · intro p hp q hq hq2 hq257 hd
    exact F1 q hq hq2 (n257 q hq257) p hp hd
  · intro p hp p' hp' q hq hq2 hq257 hd hd'
    exact F3 q hq hq2 (n257 q hq257) p hp p' hp' hd hd'

theorem ne35_of_dvd {p c : ℕ} (hc : 7 ≤ c) (hd : c ∣ p + 1) : p ≠ 3 ∧ p ≠ 5 := by
  constructor
  · rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  · rintro rfl
    have := Nat.le_of_dvd (by norm_num) hd
    obtain ⟨k, hk⟩ := hd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · nlinarith
    subst hk1
    omega

-- Section 3. The four leaves of the branch `31 ∉ P`.

/-- `127 ∉ P`, `37 ∉ P`. -/
theorem leafA {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h127P : 127 ∉ P) (h37P : 37 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, -⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (152 / 150))
    else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150))
    else if x = 19 then 20 / 19 * (152 / 150)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 31 then 1
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, hp31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2, hc31, hc127, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx19_151 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h37P hp)
      exact far_step (c := 19) (N := 151) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∉ P`, `37 ∈ P`, `73 ∉ P`. -/
theorem leafB {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h127P : 127 ∉ P) (h37P : 37 ∈ P) (h73P : 73 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180))
    else if x = 37 then 38 / 37 * (3182 / 3180)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 31 then 1
    else if x = 127 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    have hp127 : p ≠ 127 := fun h => h127P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e5 : p = 37; · subst e5; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    simp only [β, e1, e2, e3, e5, e4, hp31, hp127, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc127 : c ≠ 127 := fun h => h127P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 7 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hc31, hc127,
        ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · rw [hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)]
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx37_3181 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h73P hp)
      exact far_step (c := 37) (N := 3181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∈ P`, `37 ∉ P`. -/
theorem leafC {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h37P : 37 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, -⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (152 / 150))
    else if x = 5 then 6 / 5 * (20 / 19 * (152 / 150))
    else if x = 19 then 20 / 19 * (152 / 150)
    else if x = 7 then 8 / 7 * (224 / 222)
    else if x = 127 then 128 / 127 * (39878 / 39876)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
    simp only [β, e1, e2, e3, e4, e5, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 7 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hc31,
        ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx19_151 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h37P hp)
      exact far_step (c := 19) (N := 151) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_223 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact hno13 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h13P hp)
      exact far_step (c := 7) (N := 223) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx127_39877 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
      exact far_step (c := 127) (N := 39877) (by norm_num) hfar (hBd p hp).2
        (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- `127 ∈ P`, `37 ∈ P`, `73 ∉ P`, `223 ∉ P`. -/
theorem leafD {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h5P : 5 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P) (h31P : 31 ∉ P)
    (h37P : 37 ∈ P) (h73P : 73 ∉ P) (h223P : 223 ∉ P) : False := by
  classical
  obtain ⟨hu3, hu5, hmod, hbad, hsq, hF1, hF3⟩ := base_facts hP E h5P h19P
  have hno13 : ∀ p ∈ P, ¬ 13 ∣ p + 1 := fun p hp h =>
    h13P (hF1 p hp 13 (by norm_num) (by norm_num) (by norm_num) h)
  have hno31 : ∀ p ∈ P, ¬ 31 ∣ p + 1 := fun p hp h =>
    h31P (hF1 p hp 31 (by norm_num) (by norm_num) (by norm_num) h)
  have hno73 : ∀ p ∈ P, ¬ 73 ∣ p + 1 := fun p hp h =>
    h73P (hF1 p hp 73 (by norm_num) (by norm_num) (by norm_num) h)
  -- `43`, `61`, `67` are not in `P`: their successors carry `11`, `31`, `17`.
  have hno43 : ∀ p ∈ P, ¬ 43 ∣ p + 1 := fun p hp h => by
    have h43 := hF1 p hp 43 (by norm_num) (by norm_num) (by norm_num) h
    exact hbad 43 h43 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hno61 : ∀ p ∈ P, ¬ 61 ∣ p + 1 := fun p hp h => by
    have h61 := hF1 p hp 61 (by norm_num) (by norm_num) (by norm_num) h
    exact hno31 61 h61 (by norm_num)
  have hno67 : ∀ p ∈ P, ¬ 67 ∣ p + 1 := fun p hp h => by
    have h67 := hF1 p hp 67 (by norm_num) (by norm_num) (by norm_num) h
    exact hbad 67 h67 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 8 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 5 then 6 / 5 * (20 / 19 * (38 / 37 * (3182 / 3180)))
    else if x = 19 then 20 / 19 * (38 / 37 * (3182 / 3180))
    else if x = 37 then 38 / 37 * (3182 / 3180)
    else if x = 7 then 8 / 7 * (1778 / 1776)
    else if x = 127 then 128 / 127 * (39878 / 39876)
    else if x = 31 then 1
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp31 : p ≠ 31 := fun h => h31P (h ▸ hp)
    by_cases e1 : p = 3; · subst e1; simp [β]; norm_num
    by_cases e2 : p = 5; · subst e2; simp [β]; norm_num
    by_cases e3 : p = 19; · subst e3; simp [β]; norm_num
    by_cases e6 : p = 37; · subst e6; simp [β]; norm_num
    by_cases e4 : p = 7; · subst e4; simp [β]; norm_num
    by_cases e5 : p = 127; · subst e5; simp [β]; norm_num
    simp only [β, e1, e2, e3, e6, e4, e5, hp31, ↓reduceIte]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hc31 : c ≠ 31 := fun h => h31P (h ▸ hc)
    have hc' : c = 3 ∨ c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 7 ∨ c = 127 := by
      by_contra hcon; push Not at hcon
      simp only [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2.1, hcon.2.2.2.2.2,
        hc31, ↓reduceIte] at hne
      exact hne rfl
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hu3 p hp hd]; simp [β]; norm_num
    · rw [hu5 p hp hd]; simp [β]; norm_num
    · rw [hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)]
      simp [β]; norm_num
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx37_3181 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
        (by rw [Finset.mem_singleton]; rintro rfl; exact h73P hp)
      exact far_step (c := 37) (N := 3181) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx7_1777 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hno13 p hp
          · intro h19
            have := hF3 p hp 37 h37P 19 (by norm_num) (by norm_num) (by norm_num) h19 (by norm_num)
            subst this
            norm_num at hd
          · exact hno31 p hp
          · exact hno43 p hp
          · exact hno61 p hp
          · exact hno67 p hp
          · exact hno73 p hp)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact h13P hp
          · exact h223P hp)
      exact far_step (c := 7) (N := 1777) (by norm_num) hfar (hBd p hp).2 (by simp [β]; norm_num)
    · obtain ⟨hp3, hp5⟩ := ne35_of_dvd (by norm_num) hd
      have hfar := nx127_39877 (hP p hp).1 (hmod p hp hp3 hp5) hd hl (hbad p hp) (hsq p hp)
        (by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hno13 p hp
          · exact hno31 p hp)
      exact far_step (c := 127) (N := 39877) (by norm_num) hfar (hBd p hp).2
        (by simp [β]; norm_num)
  exact close257 hP hm he E β hBd h4 (by simp [β]; norm_num) (by simp [β]; norm_num)

/-- The whole branch `31 ∉ P` is impossible. -/
theorem no31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 2 ≤ e)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h7P : 7 ∈ P) (h19P : 19 ∈ P) (h13P : 13 ∉ P)
    (h31P : 31 ∉ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  by_cases h37P : 37 ∈ P
  · have h73P : 73 ∉ P := fun h73P => by
      have hsub : ({3, 5, 7, 19, 37, 73} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact lower_kill hP hz E hsub (by norm_num)
    by_cases h127P : 127 ∈ P
    · have h223P : 223 ∉ P := fun h223P => by
        have hsub : ({3, 5, 7, 19, 37, 127, 223} : Finset ℕ) ⊆ P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        exact lower_kill hP hz E hsub (by norm_num)
      exact leafD hP hm he E h5P h19P h13P h31P h37P h73P h223P
    · exact leafB hP hm he E h5P h19P h13P h31P h127P h37P h73P
  · by_cases h127P : 127 ∈ P
    · exact leafC hP hm he E h5P h19P h13P h31P h37P
    · exact leafA hP hm he E h5P h19P h13P h31P h127P h37P

-- Section 4. Assembly.

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hz : Nat.Prime 257 := by norm_num
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 257).mpr rfl).2.2
  have hmem_dvd : ∀ p, p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) →
      p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hdvd_mem : ∀ p, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n →
      p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
    fun p hp h2 h257 hd =>
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
        Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using h257⟩
  have h3P := hdvd_mem 3 (by norm_num) (by norm_num) (by norm_num) h3
  have h5P := hdvd_mem 5 (by norm_num) (by norm_num) (by norm_num) h5
  have h7P := hdvd_mem 7 (by norm_num) (by norm_num) (by norm_num) h7
  have h19P := hdvd_mem 19 (by norm_num) (by norm_num) (by norm_num) h19
  have h13P : 13 ∉ (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) :=
    fun h => h13 (hmem_dvd 13 h)
  by_cases h31 : 31 ∣ n
  · have h31P := hdvd_mem 31 (by norm_num) (by norm_num) (by norm_num) h31
    -- each of `37, 61, 127, 151` would bring the abundancy of `{3, 5, 7, 19, 31, ·}` to `≥ 2`
    have hkill : ∀ q ∈ ({37, 61, 127, 151} : Finset ℕ), ¬ q ∣ n := by
      intro q hq hqn
      have hqP := hdvd_mem q (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num)
        (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> norm_num) hqn
      have hsub : ({3, 5, 7, 19, 31, q} : Finset ℕ) ⊆
          (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      refine lower_kill hP hz E hsub ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    have h37 := hkill 37 (by decide)
    have h61 := hkill 61 (by decide)
    have h127 := hkill 127 (by decide)
    have h151 := hkill 151 (by decide)
    by_cases h223 : 223 ∣ n
    · exact (hA1 n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223).trans
        (le_max_left _ _)
    · exact (hA2 n hn hS he32 ha16 ha24 h3 h5 h7 h13 h19 h31 h37 h61 h127 h151 h223).trans
        (le_max_right _ _)
  · exact (no31 hP ha24 he2 E h3P h5P h7P h19P h13P (fun h => h31 (hmem_dvd 31 h))).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1
