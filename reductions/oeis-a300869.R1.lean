import OMAStatements.S_oeis_a300869

-- Reduction oeis-a300869.R1 of A300869 (31 is the only odd prime with two sigma preimages).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A300869 to the Goormaghtigh equation with prime bases.

Proved here: if `sigma x` is prime then `x = q^a` for a prime `q` and `a >= 1`, so
`sigma x = 1 + q + ... + q^a`. An odd prime value rules out `a = 1` except for `sigma 2 = 3`,
which has only one preimage, and equal bases force equal exponents.

Remaining hypothesis `H1`: two repunits `1 + q + ... + q^a = 1 + s + ... + s^b` with distinct prime
bases and `a, b >= 2` whose common value is prime have value `31`. This is the prime-base case of
the Goormaghtigh conjecture (the other known solution `8191` has base `90`). -/

namespace OMA.R_oeis_a300869_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The repunit `1 + q + ... + q^a`. -/
def S (q a : ℕ) : ℕ := ∑ i ∈ Finset.range (a + 1), q ^ i

/-- Goormaghtigh with prime bases and prime value. -/
def H1 : Prop :=
  ∀ q s a b : ℕ, q.Prime → s.Prime → q ≠ s → 2 ≤ a → 2 ≤ b →
    S q a = S s b → (S q a).Prime → S q a = 31

lemma sigma_prime_pow_of_prime (x : ℕ) (h : (σ 1 x).Prime) :
    ∃ q a : ℕ, q.Prime ∧ 1 ≤ a ∧ x = q ^ a := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_zero h
  have hx1 : x ≠ 1 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_one h
  set q := x.minFac with hq_def
  have hq : q.Prime := Nat.minFac_prime hx1
  have hcop : Nat.Coprime (q ^ x.factorization q) (x / q ^ x.factorization q) :=
    (Nat.coprime_ordCompl hq hx0).pow_left _
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self x q
  have hσ : σ 1 x = σ 1 (q ^ x.factorization q) * σ 1 (x / q ^ x.factorization q) := by
    conv_lhs => rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hpos : 0 < x.factorization q := hq.factorization_pos_of_dvd hx0 (Nat.minFac_dvd x)
  rw [hσ, Nat.prime_mul_iff] at h
  rcases h with ⟨-, h1⟩ | ⟨-, h1⟩
  · rw [sigma_eq_one_iff] at h1
    refine ⟨q, x.factorization q, hq, hpos, ?_⟩
    rw [h1, mul_one] at hsplit
    exact hsplit.symm
  · rw [sigma_eq_one_iff] at h1
    have : x.factorization q = 0 := by
      rcases Nat.pow_eq_one.mp h1 with h | h
      · exact absurd h hq.one_lt.ne'
      · exact h
    omega

lemma S_succ (q a : ℕ) : S q (a + 1) = S q a + q ^ (a + 1) := by
  unfold S
  rw [Finset.sum_range_succ]

lemma S_strictMono (q : ℕ) (hq : 1 ≤ q) : StrictMono (S q) := by
  apply strictMono_nat_of_lt_succ
  intro a
  rw [S_succ]
  have : 0 < q ^ (a + 1) := pow_pos (by omega) _
  omega

lemma S_one (q : ℕ) : S q 1 = 1 + q := by
  simp [S, Finset.sum_range_succ]

lemma S_two (q : ℕ) : S q 2 = 1 + q + q ^ 2 := by
  simp [S, Finset.sum_range_succ]

lemma S_ge_seven (s b : ℕ) (hs : 2 ≤ s) (hb : 2 ≤ b) : 7 ≤ S s b := by
  have h1 := (S_strictMono s (by omega)).monotone hb
  rw [S_two] at h1
  nlinarith

/-- An odd value with exponent `1` forces `sigma 2 = 3`, which has one preimage. -/
lemma exp_one_case (q s b : ℕ) (hq : q.Prime) (hs : s.Prime) (hb : 1 ≤ b)
    (hodd : Odd (S q 1)) (he : S q 1 = S s b) : s = q ∧ b = 1 := by
  rw [S_one] at hodd he
  have hq2 : q = 2 := by
    rcases hq.eq_two_or_odd' with h | h
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := h
      obtain ⟨j, hj⟩ := hodd
      omega
  subst hq2
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have : b = 1 := by omega
    subst this
    rw [S_one] at he
    exact ⟨by omega, rfl⟩
  · have := S_ge_seven s b hs.two_le hb2
    omega

theorem main : H1 → type_of% @OMA.S_oeis_a300869.main := by
  intro h m hm hodd ⟨x, y, hxy, hx, hy⟩
  obtain ⟨q, a, hq, ha, rfl⟩ := sigma_prime_pow_of_prime x (by rw [hx]; exact hm)
  obtain ⟨s, b, hs, hb, rfl⟩ := sigma_prime_pow_of_prime y (by rw [hy]; exact hm)
  rw [sigma_one_apply_prime_pow hq] at hx
  rw [sigma_one_apply_prime_pow hs] at hy
  change S q a = m at hx
  change S s b = m at hy
  have he : S q a = S s b := hx.trans hy.symm
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · have : a = 1 := by omega
    subst this
    obtain ⟨rfl, rfl⟩ := exp_one_case q s b hq hs hb (by rw [hx]; exact hodd) he
    exact absurd rfl hxy
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have : b = 1 := by omega
    subst this
    obtain ⟨rfl, rfl⟩ := exp_one_case s q a hs hq ha (by rw [hy]; exact hodd) he.symm
    exact absurd rfl hxy
  by_cases hqs : q = s
  · subst hqs
    have hab : a ≠ b := fun hab => hxy (by rw [hab])
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · have := S_strictMono q hq.one_lt.le hlt
      omega
    · have := S_strictMono q hq.one_lt.le hlt
      omega
  · rw [← hx]
    exact h q s a b hq hs hqs ha2 hb2 he (by rw [hx]; exact hm)

end OMA.R_oeis_a300869_R1
