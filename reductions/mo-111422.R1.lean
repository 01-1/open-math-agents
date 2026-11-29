import OMAStatements.S_mo_111422

-- Reduction mo-111422.R1 of MathOverflow 111422
-- Credit: @timehub-uk
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Everything except the unknown Wieferich exponents is proved here.

* `pow_sq_dvd`: if `x ^ p = 2` in `ZMod (2 ^ p - 1)`, then every prime `q ∣ 2 ^ p - 1` has
  `p ^ 2 ∣ q - 1`. Indeed `2` has order `p` modulo `q`, so the image of `x` has order `p ^ 2`,
  and this order divides `q - 1`.
* Multiplying over the prime factors gives `2 ^ p - 1 ≡ 1 (mod p ^ 2)`, so `p` is a Wieferich
  prime: `p ^ 2 ∣ 2 ^ (p - 1) - 1` (and `p = 2` is excluded by `q = 3`).
* The two known Wieferich primes are settled by explicit prime factors:
  `43721 ∣ 2 ^ 1093 - 1` with `1093 ^ 2 ∤ 43720`, and `35111 ∣ 2 ^ 3511 - 1` with
  `3511 ^ 2 ∤ 35110`.

The remaining exponents are Wieferich primes other than `1093` and `3511` (none is known).
* H1: for such `p`, `2 ^ p - 1` is not prime. (If it were prime, `2` would be a `p`-th power,
  since the unit group is cyclic of order `2 ^ p - 2` and `p ^ 2 ∣ 2 ^ p - 2`.)
* H2: for such `p` with `2 ^ p - 1` composite, some prime factor `q` has `q ≢ 1 (mod p ^ 2)`.
  (If every prime factor were `≡ 1 (mod p ^ 2)`, `2` would be a `p`-th power modulo every prime
  power factor, hence modulo `2 ^ p - 1`.)
So each hypothesis is equivalent to the question on its range of exponents.
-/

namespace OMA.R_mo_111422_R1

/-- A Wieferich prime other than `1093` and `3511` is not the exponent of a Mersenne prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 1093 → p ≠ 3511 → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ (2 ^ p - 1).Prime

/-- For a Wieferich prime `p` other than `1093` and `3511` with `2 ^ p - 1` composite, some prime
factor `q` of `2 ^ p - 1` has `q ≢ 1 (mod p ^ 2)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 1093 → p ≠ 3511 → p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ (2 ^ p - 1).Prime →
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 1 ∧ ¬ p ^ 2 ∣ q - 1

/-- `2 ^ p - 1` is odd. -/
lemma not_two_dvd {p : ℕ} (hp : p ≠ 0) : ¬ 2 ∣ 2 ^ p - 1 := by
  have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  omega

/-- If `x ^ p = 2` modulo `2 ^ p - 1`, every prime factor `q` of `2 ^ p - 1` has
`p ^ 2 ∣ q - 1`. -/
lemma pow_sq_dvd {p : ℕ} (hp : p.Prime) {x : ZMod (2 ^ p - 1)} (hx : x ^ p = 2)
    {q : ℕ} (hq : q.Prime) (hqd : q ∣ 2 ^ p - 1) : p ^ 2 ∣ q - 1 := by
  have := Fact.mk hq
  have := Fact.mk hp
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact not_two_dvd hp.ne_zero hqd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  set y : ZMod q := ZMod.castHom hqd (ZMod q) x with hydef
  have hy : y ^ p = 2 := by
    have h := congrArg (ZMod.castHom hqd (ZMod q)) hx
    rw [map_pow, map_ofNat] at h
    exact h
  have h2p : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have h21 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by exact_mod_cast h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at h'
    omega
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hord : orderOf y = p ^ 2 := by
    have h := orderOf_eq_prime_pow (p := p) (n := 1) (x := y) ?_ ?_
    · simpa using h
    · rw [pow_one, hy]
      exact h21
    · rw [pow_succ, pow_one, pow_mul, hy, h2p]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hy
    exact h20 hy.symm
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hy0

/-- A positive number whose prime factors are all `≡ 1 (mod m)` is `≡ 1 (mod m)`. -/
lemma modEq_one_of_primeFactors (m : ℕ) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → m ∣ q - 1) → n ≡ 1 [MOD m] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hfac
    by_cases h1 : n = 1
    · subst h1
      rfl
    · have hq : n.minFac.Prime := Nat.minFac_prime h1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h
          omega
        · exact h
      have hklt : k < n := by
        have := hq.two_le
        nlinarith
      have hkfac : ∀ r : ℕ, r.Prime → r ∣ k → m ∣ r - 1 := fun r hr hrk =>
        hfac r hr (hk ▸ Dvd.dvd.mul_left hrk _)
      have hkmod := ih k hklt hk0 hkfac
      have hqmod : n.minFac ≡ 1 [MOD m] :=
        ((Nat.modEq_iff_dvd' hq.one_le).2 (hfac _ hq (Nat.minFac_dvd n))).symm
      rw [hk]
      simpa using hqmod.mul hkmod

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_111422.main := by
  intro h1 h2 p hp x hx
  have key : ∀ q : ℕ, q.Prime → q ∣ 2 ^ p - 1 → p ^ 2 ∣ q - 1 :=
    fun q hq hqd => pow_sq_dvd hp hx hq hqd
  -- The exponent `2`: the prime `3 = 2 ^ 2 - 1` has `4 ∤ 2`.
  by_cases e0 : p = 2
  · subst e0
    have := key 3 (by norm_num) (by norm_num)
    norm_num at this
  -- The two known Wieferich primes.
  by_cases e1 : p = 1093
  · subst e1
    have := key 43721 (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide))
    norm_num at this
  by_cases e2 : p = 3511
  · subst e2
    have := key 35111 (by norm_num) (Nat.dvd_of_mod_eq_zero (by decide))
    norm_num at this
  -- Every other exponent is a Wieferich prime.
  have hM : 2 ^ p - 1 ≡ 1 [MOD p ^ 2] :=
    modEq_one_of_primeFactors (p ^ 2) (2 ^ p - 1)
      (by have := Nat.one_lt_two_pow hp.ne_zero; omega) key
  have hW : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    have h1le : 1 ≤ 2 ^ p - 1 := by have := Nat.one_lt_two_pow hp.ne_zero; omega
    have hd : p ^ 2 ∣ (2 ^ p - 1) - 1 := (Nat.modEq_iff_dvd' h1le).1 hM.symm
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have hsplit : (2 ^ (k + 1) - 1) - 1 = 2 * (2 ^ k - 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    rw [hsplit] at hd
    have hodd : Nat.Coprime ((k + 1) ^ 2) 2 := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hp Nat.prime_two).2 e0
    simpa using hodd.dvd_of_dvd_mul_left hd
  by_cases hprime : (2 ^ p - 1).Prime
  · exact h1 p hp e1 e2 hW hprime
  · obtain ⟨q, hq, hqd, hnd⟩ := h2 p hp e1 e2 hW hprime
    exact hnd (key q hq hqd)

end OMA.R_mo_111422_R1
