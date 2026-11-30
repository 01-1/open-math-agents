import OMAStatements.S_oeis_a069051

/-!
# A069051: the congruence half, proved; the squarefree half split by primality of n

The second conjunct of the statement is proved here in full. If `b ^ n ≡ b (mod (n-1)n)` for every
integer `b`, then `(n-1)n` is squarefree (take `b = p`), and every prime `p ∣ (n-1)n` has
`p - 1 ∣ n - 1` (take a generator of `(ZMod p)ˣ`). So `m = n - 1` is squarefree and `q - 1 ∣ m` for
each prime `q ∣ m`; by strong induction on `q` every such prime is 2, 3, 7 or 43, hence `m ∣ 1806`.
Of the divisors of 1806 only 1, 2, 6, 42 survive (1806 fails because `13 ∣ 1807` and `12 ∤ 1806`),
so `n ∈ {2, 3, 7, 43}`. The converse is Fermat's little theorem for the primes of `(n-1)n`.

The first conjunct, that `(2^n - 2)/(n - 1)` is squarefree whenever `n - 1 ∣ 2^n - 2`, is left as
two steps: H1 for prime `n` (the terms of A069051) and H2 for composite `n` (55, 295, 343, …).
-/

namespace OMA.R_oeis_a069051_R2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p - 1 ∣ 2 ^ p - 2 → Squarefree ((2 ^ p - 2) / (p - 1))

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → Squarefree ((2 ^ n - 2) / (n - 1))

/-- Fermat: if `p - 1 ∣ n - 1` then `p ∣ b ^ n - b`. -/
lemma fermat_dvd {p n : ℕ} (hp : p.Prime) (hd : p - 1 ∣ n - 1) (hn : 1 ≤ n) (b : ℤ) :
    (p : ℤ) ∣ b ^ n - b := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  obtain ⟨k, hk⟩ := hd
  by_cases hb : (b : ZMod p) = 0
  · rw [hb, zero_pow (by omega)]
  · have h : (b : ZMod p) ^ n = (b : ZMod p) * ((b : ZMod p) ^ (p - 1)) ^ k := by
      rw [← pow_mul, ← hk, ← pow_succ']
      congr 1
      omega
    rw [h, ZMod.pow_card_sub_one_eq_one hb, one_pow, mul_one]

/-- Korselt-type criterion: every prime `p ∣ N` has `p - 1 ∣ n - 1`. -/
lemma prime_sub_one_dvd {n N p : ℕ} (hC : ∀ b : ℤ, b ^ n ≡ b [ZMOD (N : ℤ)]) (hn : 1 ≤ n)
    (hp : p.Prime) (hpN : p ∣ N) : p - 1 ∣ n - 1 := by
  have := Fact.mk hp
  have hx : ∀ x : ZMod p, x ^ n = x := by
    intro x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
    have h1 : b ^ n ≡ b [ZMOD (p : ℤ)] := (hC b).of_dvd (Int.natCast_dvd_natCast.mpr hpN)
    have h2 := (ZMod.intCast_eq_intCast_iff (b ^ n) b p).mpr h1
    push_cast at h2
    exact h2
  have hu : ∀ g : (ZMod p)ˣ, g ^ (n - 1) = 1 := by
    intro g
    have h2 : (g : ZMod p) ^ (n - 1) = 1 := by
      have h3 : (g : ZMod p) ^ (n - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel hn, one_mul]
        exact hx g
      exact mul_right_cancel₀ g.ne_zero h3
    ext
    simpa using h2
  have hexp := Monoid.exponent_dvd_of_forall_pow_eq_one hu
  rwa [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units] at hexp

/-- If `b ^ n ≡ b (mod N)` for all `b` and `2 ≤ n`, then `N` is squarefree. -/
lemma squarefree_mod {n N : ℕ} (hC : ∀ b : ℤ, b ^ n ≡ b [ZMOD (N : ℤ)]) (hn : 2 ≤ n) :
    Squarefree N := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) - (p : ℤ) ^ n :=
    (Int.natCast_dvd_natCast.mpr hpp).trans (Int.modEq_iff_dvd.mp (hC p))
  have h2 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) ^ n := by
    push_cast
    rw [← pow_two]
    exact pow_dvd_pow _ hn
  have h3 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) := by
    have h4 := dvd_add h1 h2
    simpa using h4
  have h4 : p * p ∣ p := Int.natCast_dvd_natCast.mp h3
  have h5 := Nat.le_of_dvd hp.pos h4
  nlinarith [hp.two_le]

/-- A squarefree number whose primes are among 2, 3, 7, 43 divides 1806. -/
lemma dvd_1806 {a : ℕ} (ha : Squarefree a)
    (hS : ∀ r, r.Prime → r ∣ a → r ∈ ({2, 3, 7, 43} : Finset ℕ)) : a ∣ 1806 := by
  rw [← Nat.prod_primeFactors_of_squarefree ha]
  have hsub : a.primeFactors ⊆ {2, 3, 7, 43} := fun r hr =>
    hS r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub
  have h1806 : ∏ x ∈ ({2, 3, 7, 43} : Finset ℕ), x = 1806 := by decide
  rwa [h1806] at h

/-- A prime `q` with `q - 1 ∣ 1806` is 2, 3, 7 or 43. -/
lemma prime_of_dvd_1806 {q : ℕ} (hq : q.Prime) (hd : q - 1 ∣ 1806) :
    q ∈ ({2, 3, 7, 43} : Finset ℕ) := by
  have h2 := hq.two_le
  by_cases h43 : 43 ∣ q - 1
  · obtain ⟨e, he⟩ := h43
    have he42 : e ∣ 42 := by
      have h' : 43 * e ∣ 43 * 42 := by
        rw [← he]
        simpa using hd
      exact (mul_dvd_mul_iff_left (by norm_num : (43 : ℕ) ≠ 0)).mp h'
    have hle : e ≤ 42 := Nat.le_of_dvd (by norm_num) he42
    have hq' : q = 43 * e + 1 := by omega
    subst hq'
    interval_cases e <;> revert he42 hq <;> norm_num
  · have hcop : Nat.Coprime (q - 1) 43 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h43)
    have h42 : q - 1 ∣ 42 := hcop.dvd_of_dvd_mul_right (by simpa using hd)
    have hle : q ≤ 43 := by
      have := Nat.le_of_dvd (by norm_num) h42
      omega
    interval_cases q <;> revert hq h42 <;> norm_num

/-- If `m` is squarefree and `q - 1 ∣ m` for every prime `q ∣ m`, the primes of `m` are 2, 3, 7, 43. -/
lemma primes_of_m {m : ℕ} (hsq : Squarefree m) (hP : ∀ q, q.Prime → q ∣ m → q - 1 ∣ m) :
    ∀ q, q.Prime → q ∣ m → q ∈ ({2, 3, 7, 43} : Finset ℕ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq hqm
    have h1 := hP q hq hqm
    have hsq1 : Squarefree (q - 1) := Squarefree.squarefree_of_dvd h1 hsq
    apply prime_of_dvd_1806 hq
    apply dvd_1806 hsq1
    intro r hr hrd
    have hpos : 0 < q - 1 := by
      have := hq.two_le
      omega
    have hrle : r ≤ q - 1 := Nat.le_of_dvd hpos hrd
    exact ih r (by omega) hr (hrd.trans h1)

/-- The second conjunct of the statement. -/
lemma congruence_part (n : ℕ) (hn : 1 < n) :
    ((∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)]) ↔
      n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 43) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : m + 1 - 1 = m := by omega
  rw [hm1]
  constructor
  · intro hC
    have hsqN := squarefree_mod hC (by omega)
    have hsq : Squarefree m := Squarefree.squarefree_of_dvd (dvd_mul_right m (m + 1)) hsqN
    have hP : ∀ q, q.Prime → q ∣ m → q - 1 ∣ m := fun q hq hqm => by
      have := prime_sub_one_dvd hC (by omega) hq (dvd_mul_of_dvd_left hqm (m + 1))
      rwa [hm1] at this
    have hP' : ∀ q, q.Prime → q ∣ m + 1 → q - 1 ∣ m := fun q hq hqm => by
      have := prime_sub_one_dvd hC (by omega) hq (dvd_mul_of_dvd_right hqm m)
      rwa [hm1] at this
    have hd : m ∣ 1806 := dvd_1806 hsq (primes_of_m hsq hP)
    by_cases h43 : 43 ∣ m
    · have h42 : 42 ∣ m := by simpa using hP 43 (by norm_num) h43
      have h1806 : 1806 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h42 h43
      have hm : m = 1806 := Nat.dvd_antisymm hd h1806
      subst hm
      have h13 := hP' 13 (by norm_num) (by norm_num)
      norm_num at h13
    · have hd42 : m ∣ 42 := by
        have hcop : Nat.Coprime m 43 :=
          Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h43)
        exact hcop.dvd_of_dvd_mul_right (by simpa using hd)
      by_cases h7 : 7 ∣ m
      · have h6 : 6 ∣ m := by simpa using hP 7 (by norm_num) h7
        have h42 : 42 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h6 h7
        have hm : m = 42 := Nat.dvd_antisymm hd42 h42
        subst hm
        norm_num
      · have hd6 : m ∣ 6 := by
          have hcop : Nat.Coprime m 7 :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7)
          exact hcop.dvd_of_dvd_mul_right (by simpa using hd42)
        by_cases h3 : 3 ∣ m
        · have h2 : 2 ∣ m := by simpa using hP 3 (by norm_num) h3
          have h6 : 6 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
          have hm : m = 6 := Nat.dvd_antisymm hd6 h6
          subst hm
          norm_num
        · have hd2 : m ∣ 2 := by
            have hcop : Nat.Coprime m 3 :=
              Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3)
            exact hcop.dvd_of_dvd_mul_right (by simpa using hd6)
          rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with hm | hm <;> subst hm <;> norm_num
  · intro hcase b
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have hmn : 1 ≤ m + 1 := by omega
    have f := fun (p : ℕ) (hp : p.Prime) (hd : p - 1 ∣ m) => fermat_dvd (n := m + 1) hp
      (by rwa [hm1]) hmn b
    have cop : ∀ x y : ℤ, Int.gcd x y = 1 → IsCoprime x y := fun x y h =>
      Int.isCoprime_iff_gcd_eq_one.mpr h
    rcases hcase with h | h | h | h
    · obtain rfl : m = 1 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      norm_num at h2 ⊢
      exact h2
    · obtain rfl : m = 2 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      have h3 := f 3 Nat.prime_three (by norm_num)
      norm_num at h2 h3 ⊢
      have := IsCoprime.mul_dvd (cop 2 3 (by rfl)) h2 h3
      norm_num at this
      exact this
    · obtain rfl : m = 6 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      have h3 := f 3 Nat.prime_three (by norm_num)
      have h7 := f 7 (by norm_num) (by norm_num)
      norm_num at h2 h3 h7 ⊢
      have := IsCoprime.mul_dvd (cop (2 * 3) 7 (by rfl))
        (IsCoprime.mul_dvd (cop 2 3 (by rfl)) h2 h3) h7
      norm_num at this
      exact this
    · obtain rfl : m = 42 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      have h3 := f 3 Nat.prime_three (by norm_num)
      have h7 := f 7 (by norm_num) (by norm_num)
      have h43 := f 43 (by norm_num) (by norm_num)
      norm_num at h2 h3 h7 h43 ⊢
      have := IsCoprime.mul_dvd (cop (2 * 3 * 7) 43 (by rfl))
        (IsCoprime.mul_dvd (cop (2 * 3) 7 (by rfl))
          (IsCoprime.mul_dvd (cop 2 3 (by rfl)) h2 h3) h7) h43
      norm_num at this
      exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069051.main := by
  intro h1 h2
  refine ⟨fun n hn hd => ?_, congruence_part⟩
  by_cases hp : n.Prime
  · exact h1 n hp hd
  · exact h2 n hn hp hd

end OMA.R_oeis_a069051_R2
