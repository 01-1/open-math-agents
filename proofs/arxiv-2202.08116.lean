import OMAStatements.S_arxiv_2202_08116
import Mathlib

/-!
# arXiv 2202.08116: `G · H = I²` for an Eulerian odd perfect number `qᵏ n²`

Write `S = σ(qᵏ)` and `T = σ(n²)`. Multiplicativity gives `S · T = 2 qᵏ n²`, and
`S = 1 + q + ⋯ + qᵏ ≡ 1 (mod q)` is coprime to `q`, so `T = qᵏ t` and `S · t = 2 n²`. Since
`q ≡ k ≡ 1 (mod 4)`, `S ≡ k + 1 ≡ 2 (mod 4)`, so `S = 2s` with `s` odd and `s · t = n²`;
`t` is odd because `n` is. As `q` is coprime to `S` and to `n`:
- `G = gcd(2s, qᵏ t) = gcd(s, t)`;
- `H = gcd(n², qᵏ t) = gcd(st, t) = t`;
- `I = gcd(n, qᵏ t) = gcd(n, t)`.

Finally `I² = gcd(n², t²) = gcd(st, t·t) = gcd(s, t) · t = G · H`.
-/

namespace OMA.P2202_08116

open OMA.S_arxiv_2202_08116 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- If `s * t = n²` then `gcd(n, t)² = gcd(s, t) * t`. -/
lemma key {s t n : ℕ} (h : s * t = n ^ 2) : Nat.gcd n t ^ 2 = Nat.gcd s t * t := by
  rw [← Nat.pow_gcd_pow, ← h, sq t, Nat.gcd_mul_right]

theorem main' : ∀ q k n : ℕ, IsEulerianOddPerfect q k n → G q k n * H n = I n ^ 2 := by
  rintro q k n ⟨hodd, hperf, hq, hq4, hk4, hcop⟩
  have hqk : Nat.Coprime (q ^ k) (n ^ 2) := Nat.Coprime.pow k 2 hcop
  have hmul : σ 1 (q ^ k * n ^ 2) = σ 1 (q ^ k) * σ 1 (n ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hqk
  -- `σ(qᵏ) = 1 + q · m`, so it is coprime to `q`
  obtain ⟨m, hm⟩ : q ∣ ∑ i ∈ Finset.range k, q ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self q (Nat.succ_ne_zero i)
  have hSdef : σ 1 (q ^ k) = q * m + 1 := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ', hm, pow_zero]
  have hSq : Nat.Coprime (σ 1 (q ^ k)) q := by
    rw [hSdef, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro h
    have := (Nat.dvd_add_right (dvd_mul_right q m)).1 h
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have hS4 : σ 1 (q ^ k) % 4 = 2 := by
    rw [sigma_one_apply_prime_pow hq, Finset.sum_nat_mod]
    have : ∀ i ∈ Finset.range (k + 1), q ^ i % 4 = 1 := fun i _ => by
      rw [Nat.pow_mod, hq4, one_pow]; norm_num
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  -- `qᵏ ∣ σ(n²)`
  have hST : σ 1 (q ^ k) * σ 1 (n ^ 2) = q ^ k * (2 * n ^ 2) := by
    rw [← hmul, hperf]; ring
  obtain ⟨t, ht⟩ : q ^ k ∣ σ 1 (n ^ 2) :=
    (Nat.Coprime.pow_left k hSq.symm).dvd_of_dvd_mul_left ⟨2 * n ^ 2, hST⟩
  have hqpos : 0 < q ^ k := pow_pos hq.pos k
  have hSt : σ 1 (q ^ k) * t = 2 * n ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hqpos
    rw [← hST, ht]; ring
  -- `σ(qᵏ) = 2 s` with `s * t = n²`
  set S := σ 1 (q ^ k) with hS
  obtain ⟨s, hs⟩ : ∃ s, S = 2 * s := ⟨S / 2, by omega⟩
  have hst : s * t = n ^ 2 := by
    have : 2 * (s * t) = 2 * n ^ 2 := by rw [← hSt, hs]; ring
    omega
  have hn_odd : Odd n := by
    have := (Nat.odd_mul.1 hodd).2
    exact (Nat.odd_pow_iff (by norm_num)).1 this
  have ht_odd : Odd t := by
    have h2 : Odd (n ^ 2) := hn_odd.pow
    rw [← hst] at h2
    exact (Nat.odd_mul.1 h2).2
  have h2t : Nat.Coprime 2 t := (Nat.coprime_two_left).2 ht_odd
  have hqkS : Nat.Coprime (q ^ k) S := Nat.Coprime.pow_left k hSq.symm
  have hqn : Nat.Coprime (q ^ k) n := Nat.Coprime.pow_left k hcop
  have hG : G q k n = Nat.gcd s t := by
    unfold G
    rw [← hS, ht, Nat.Coprime.gcd_mul_left_cancel_right t hqkS, hs,
      Nat.Coprime.gcd_mul_left_cancel s h2t]
  have hH : H n = t := by
    unfold H
    rw [ht, Nat.Coprime.gcd_mul_left_cancel_right t hqk, ← hst, Nat.gcd_mul_left_left]
  have hI : I n = Nat.gcd n t := by
    unfold I
    rw [ht, Nat.Coprime.gcd_mul_left_cancel_right t hqn]
  rw [hG, hH, hI, key hst]

end OMA.P2202_08116

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08116.main := OMA.P2202_08116.main'
