import OMAReductions.R_mo_315770_R1

-- Reduction mo-315770.R1.H2.R1 of step mo-315770.R1.H2
-- Credit: @lb7932

/-!
# MathOverflow 315770, step R1.H2: a unique p-adic maximum

The sum `S(n) = ∑_{d ∣ n} 1/(d+1)` fails to be an integer as soon as a single term has a
strictly larger power of some prime `p` in its denominator than every other term.

* `H1` (key lemma): if `p^a ∣ d₀ + 1` for one divisor `d₀` of `n` and `p^a ∤ d + 1` for every
  other divisor `d`, then `S(n)` is not an integer. With `B` the lcm of the other `d + 1`,
  `p^a ∤ B`. If `S(n) = z`, clearing denominators gives `B ≡ 0 (mod p^a)`, a contradiction.
* Proved here (`big_prime_power`): if `q = p^{v_p(n+1)}` satisfies `q² > n + 1`, then `d₀ = n`
  works. If `q ∣ d + 1` for a divisor `d = n / e` with `e > 1`, then `e ≡ 1 (mod q)`. So `e ≥ q + 1`
  and `d ≥ q - 1`, which gives `n + 1 ≥ q²`.
* `H2` (the open rest): when every prime power exactly dividing `n + 1` is at most `√(n+1)`,
  some divisor and some prime power still have the unique-divisibility property. A computer
  check finds such a pair for every `n ≤ 200000`, but it does not always come from a prime of
  `n + 1`. The first `n` where it does not is `n = 104`.
-/

namespace OMA.R_mo_315770_R1_H2_R1

/-- Key lemma: a prime power dividing exactly one of the denominators `d + 1` makes the
divisor sum non-integral. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ d₀ ∈ n.divisors, ∀ p a : ℕ, p.Prime → p ^ a ∣ d₀ + 1 →
    (∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1) →
    ∀ z : ℤ, ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z

/-- The open rest: when `n` is not a prime power and no prime power exactly dividing `n + 1`
exceeds `√(n+1)`, some prime power divides exactly one of the numbers `d + 1`, `d ∣ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) →
    ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧
      ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1

/-- If the `p`-part `q` of `n + 1` satisfies `q² > n + 1`, then `q` divides `d + 1` for no
proper divisor `d` of `n`. -/
theorem big_prime_power (n p : ℕ) (hn : 0 < n)
    (hlt : n + 1 < (p ^ (n + 1).factorization p) ^ 2)
    (d : ℕ) (hd : d ∣ n) (hdn : d ≠ n) (hqd : p ^ (n + 1).factorization p ∣ d + 1) : False := by
  have hqn : p ^ (n + 1).factorization p ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
  generalize p ^ (n + 1).factorization p = q at hlt hqd hqn
  obtain ⟨e, rfl⟩ := hd
  have he2 : 2 ≤ e := by
    rcases e with _ | _ | e
    · simp at hn
    · simp at hdn
    · omega
  have h1 : q ∣ (d + 1) * e := Dvd.dvd.mul_right hqd e
  have h2 : q ∣ e - 1 := by
    have h := Nat.dvd_sub h1 hqn
    have e' : (d + 1) * e - (d * e + 1) = e - 1 := by
      have : (d + 1) * e = d * e + e := by ring
      omega
    rwa [e'] at h
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqd (by omega)
  have hq1 : q ≤ e - 1 := Nat.le_of_dvd (by omega) h2
  have hq2 : q ≤ d + 1 := Nat.le_of_dvd (by omega) hqd
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hm : r * (r + 2) ≤ d * e := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem main : H1 → H2 → OMA.R_mo_315770_R1.H2 := by
  intro h1 h2 n hn hpp z
  by_cases hbig : ∃ p : ℕ, p.Prime ∧ n + 1 < (p ^ (n + 1).factorization p) ^ 2
  · obtain ⟨p, hp, hlt⟩ := hbig
    exact h1 n hn n (Nat.mem_divisors_self n hn.ne') p _ hp (Nat.ordProj_dvd (n + 1) p)
      (fun d hd hdn hqd => big_prime_power n p hn hlt d (Nat.dvd_of_mem_divisors hd) hdn hqd) z
  · push_neg at hbig
    obtain ⟨d₀, hd₀, p, a, hp, hdvd, huniq⟩ := h2 n hn hpp hbig
    exact h1 n hn d₀ hd₀ p a hp hdvd huniq z

end OMA.R_mo_315770_R1_H2_R1
