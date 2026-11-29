import OMAStatements.S_oeis_a085044

/-!
# A085044 for a set of natural density one

Write τ for the number of positive divisors. For any even shift n, every
multiple of eight occurs as τ(k+n) − τ(k) for arbitrarily large k. When
n is twice an odd number, every multiple of four occurs. Taking the desired
difference to be τ(n) gives two classes of inputs. A different choice of
2-adic valuations also works for n = 2^e m with m odd and 4 dividing τ(m),
for every e > 0. Odd n have the elementary witness k = n.

## Analytic input and formal scope

H1 is a consequence of the admissible-triple sieve of Goldston, Graham,
Pintz and Yıldırım. Theorem 1 in Goldston, Graham, Panidapu, Pintz,
Schettler and Yıldırım, https://arxiv.org/pdf/2003.03661, states that two
of three admissible linear forms are simultaneously products of two
distinct primes larger than any fixed bound, infinitely often. The
following argument derives the exact version H1 from that published theorem.
Lean checks the subsequent use of H1; H2 is the residual divisor conjecture.

Take offsets 0,h,2h. Write u_i for their specified 2-adic valuations
after translation and d_i for the desired odd-part counts divided by four,
so (d_0,d_1,d_2) = (a,b,c). Start with the residue of the supplied
translation modulo 2^(1+max u_i). Choose distinct odd primes p_i > 3
avoiding 2h, with one exception: if 3 does not divide h, use p_2 = 3.
For each d_i > 1 impose v_{p_i}(t+ih) = d_i−1 by setting
t+ih ≡ p_i^(d_i−1) mod p_i^d_i. Other positions are units at that prime.
If 3 divides h, also impose t ≡ 1 mod 3. These congruences are compatible
by CRT. When 3 does not divide h, c ≥ 2 ensures the p_2 = 3 condition
is imposed. We can thus take t = t_0+Mz on a positive progression.

Divide each t+ih by F_i = 2^u_i p_i^(d_i−1). The quotients are integer
linear forms with positive slopes and distinct roots. At every prime
dividing M they are all units: the exact valuations ensure this at the
assigned positions and the other positions avoid the assigned prime.
At every other prime the slopes are units. Those primes are at least five,
so the at most three roots cannot fill a residue system. This proves
admissibility. Apply the cited theorem with a bound exceeding all primes
used in the construction. At a successful position the odd part is
p_i^(d_i−1) times two different fresh primes and has exactly 4d_i divisors.
The translates grow without bound. This proves H1 on paper.

## Counting the residual set

If 4 does not divide τ(m), at most one odd prime has odd exponent in the
odd integer m, by the divisor product formula. Thus m is a square or a
prime times a square. Absorbing the even part of the exponent of two into
the square shows that possible exceptions are among a², 2a², pa² and 2pa².
There are O(X/log X) such integers through X. For pa² the count is at
most ∑_{a≤√X} π(X/a²). Up to X^(1/4), Chebyshev's bound on π makes this
O((X/log X) ∑ 1/a²). Beyond X^(1/4) the bound π(y) ≤ y gives O(X^(3/4)).
The square families contribute O(√X). Hence the proportion of possible
exceptions tends to zero.

## What would settle the full statement

Dickson's prime-tuples conjecture for at most three admissible linear
forms suffices for every input. The lemmas prime_pair and square_prime_triple
check the divisor identities for the following constructions.

For even nonsquare n put τ(n) = 2b. Take an odd prime r not dividing n
and A = r^b. The forms q and Aq−n are admissible. Their roots coincide
modulo 2, a prime dividing A leaves the second form a unit, and every
other odd prime has at most two forbidden residues. Simultaneous primes
q and k = Aq−n, taken large, give τ(n+k) = 2(b+1) = τ(n)+τ(k).

For n = a² with a even put τ(n) = 2b−1. Choose an odd prime r coprime to
a so that 3 divides ar (use 3 if 3 does not divide a). Take a prime s > 3
coprime to ar, distinct from r. Write R = r^b and S = s^b. Restrict q to
the progression Rq ≡ a mod S, and consider q, P = (Rq−a)/S, Q = Rq+a.
These are distinct linear forms in the progression parameter. At s, q
and Q are units and P has nonzero slope. At r, P and Q are units. At
primes 2 and 3 either the three roots coincide or only q can vanish.
Every other prime has at most three forbidden residues. Dickson would
therefore give three simultaneous large primes. Then k = SPQ satisfies
n+k = (Rq)², τ(k) = 4(b+1), and τ(n+k) = 3(2b+1). Their difference is
2b−1 as required. This last simultaneous primality assertion is open.
-/

namespace OMA.R_oeis_a085044_R3

/-- Prescribe odd-part divisor counts at two positions of a three-term
progression, keeping the three given 2-adic valuations. See the derivation
from the published admissible-triple sieve in the module commentary. -/
def H1 : Prop :=
  ∀ (h u v w i j l a b c B : ℕ), 0 < h → Odd i → Odd j → Odd l →
    2^u*i+h = 2^v*j → 2^v*j+h = 2^w*l → 0 < a → 0 < b → 2 ≤ c →
    ∃ x y z : ℕ, B < 2^u*x ∧ Odd x ∧ Odd y ∧ Odd z ∧
      2^u*x+h = 2^v*y ∧ 2^v*y+h = 2^w*z ∧
      ((x.divisors.card = 4*a ∧ y.divisors.card = 4*b) ∨
       (y.divisors.card = 4*b ∧ z.divisors.card = 4*c) ∨
       (x.divisors.card = 4*a ∧ z.divisors.card = 4*c))

/-- Inputs left after the divisor-count difference constructions. -/
def H2 : Prop :=
  ∀ (e m : ℕ), 0 < e → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^e*m).divisors.card → (e = 1 → ¬ 4 ∣ (2^e*m).divisors.card) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card+k.divisors.card = (2^e*m+k).divisors.card

/-- Divisor count after adjoining an exact power of two to an odd number. -/
lemma dyadic (u : ℕ) {x : ℕ} (hx : Odd x) :
    (2^u*x).divisors.card = (u+1)*x.divisors.card := by
  have co := (Nat.prime_two.coprime_iff_not_dvd.mpr hx.not_two_dvd_nat).pow_left u
  rw [co.card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply (2^u),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]

/-- An adjacent pair gives the required shift after doubling. The outer
pair already differs by that shift. Each branch gives a positive witness
above any prescribed lower bound. -/
private theorem triangle (sieve : H1) (h u v w i j l a b c D B : ℕ)
    (hh : 0 < h) (hi : Odd i) (hj : Odd j) (hl : Odd l)
    (eq1 : 2^u*i+h = 2^v*j) (eq2 : 2^v*j+h = 2^w*l)
    (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c)
    (adj1 : D+(u+2)*(4*a) = (v+2)*(4*b))
    (adj2 : D+(v+2)*(4*b) = (w+2)*(4*c))
    (outer : D+(u+1)*(4*a) = (w+1)*(4*c)) :
    ∃ k : ℕ, B < k ∧ D+k.divisors.card = (2*h+k).divisors.card := by
  obtain ⟨x,y,z,large,hx,hy,hz,h1,h2,hits⟩ :=
    sieve h u v w i j l a b c B hh hi hj hl eq1 eq2 ha hb hc
  rcases hits with ⟨ax,byy⟩ | ⟨byy,cz⟩ | ⟨ax,cz⟩
  · refine ⟨2^(u+1)*x, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have step : 2*h+2^(u+1)*x = 2^(v+1)*y := by
        simp only [pow_succ]; nlinarith only [h1]
      rw [step, dyadic _ hx, dyadic _ hy, ax, byy]
      exact adj1
  · refine ⟨2^(v+1)*y, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have step : 2*h+2^(v+1)*y = 2^(w+1)*z := by
        simp only [pow_succ]; nlinarith only [h2]
      rw [step, dyadic _ hy, dyadic _ hz, byy, cz]
      exact adj2
  · refine ⟨2^u*x, large, ?_⟩
    have step : 2*h+2^u*x = 2^w*z := by omega
    rw [step, dyadic _ hx, dyadic _ hz, ax, cz]
    exact outer

private lemma odd_half (sieve : H1) (h s B : ℕ) (hh : Odd h) :
    ∃ k : ℕ, B < k ∧ 4*s+k.divisors.card = (2*h+k).divisors.card := by
  apply triangle sieve h 0 1 0 h h (3*h) (s+3) (s+2) (2*s+3) (4*s) B
  · obtain ⟨x,hx⟩ := hh; omega
  · exact hh
  · exact hh
  · exact Odd.mul (by decide : Odd 3) hh
  all_goals simp <;> omega

/-- For every positive even shift, every positive multiple of eight occurs
as the difference of divisor counts, arbitrarily far out. -/
theorem even_shift (sieve : H1) (h s B : ℕ) (hh : 0 < h) :
    ∃ k : ℕ, B < k ∧ 8*s+k.divisors.card = (2*h+k).divisors.card := by
  rcases Nat.even_or_odd h with he | ho
  · apply triangle sieve h 0 0 0 1 (1+h) (1+2*h) 2 (2+s) (2+2*s) (8*s) B
    · exact hh
    · decide
    · obtain ⟨r,hr⟩ := he; exact ⟨r, by omega⟩
    · exact ⟨h, by omega⟩
    all_goals simp <;> omega
  · convert odd_half sieve h (2*s) B ho using 1; ring_nf

/-- A second choice of 2-adic valuations works at every exponent e+1
whenever the odd part m has a divisor count divisible by four. -/
theorem odd_part (sieve : H1) (e m B : ℕ) (hm : Odd m) (four : 4 ∣ m.divisors.card) :
    ∃ k : ℕ, B < k ∧ (2^(e+1)*m).divisors.card+k.divisors.card =
      (2^(e+1)*m+k).divisors.card := by
  obtain ⟨s,hs⟩ := four
  have hpos : 0 < m := by obtain ⟨x,hx⟩ := hm; omega
  have sp : 0 < s := by
    have hc := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hpos.ne'⟩⟩
    omega
  let h := 2^e*m
  have hp : 0 < h := Nat.mul_pos (by positivity) hpos
  have twice : 2^(e+1)*m = 2*h := by dsimp [h]; ring
  rw [dyadic _ hm, hs, twice]
  apply triangle sieve h (e+2) e (e+1) m (5*m) (3*m)
    ((e+1)*(e+2)*s) (((e+1)^2+3*(e+1)+1)*s) ((e+2)^2*s) ((e+1+1)*(4*s)) B
  · exact hp
  · exact hm
  · exact Odd.mul (by decide : Odd 5) hm
  · exact Odd.mul (by decide : Odd 3) hm
  · dsimp [h]; ring
  · dsimp [h]; ring
  · positivity
  · positivity
  · calc
      2 ≤ (e+2)^2 := by nlinarith [Nat.zero_le (e*e)]
      _ ≤ (e+2)^2*s := Nat.le_mul_of_pos_right _ sp
  all_goals ring


private lemma card_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- Two simultaneous primes certify an input having even divisor count. -/
theorem prime_pair {n b r q k : ℕ} (count : n.divisors.card = 2*b)
    (hr : r.Prime) (hq : q.Prime) (hk : k.Prime) (distinct : r ≠ q)
    (gap : n+k = r^b*q) :
    1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  refine ⟨hk.pos, ?_⟩
  have co := (Nat.coprime_primes hr hq).mpr distinct
  have pk := card_prime_power hk 1
  have pq := card_prime_power hq 1
  simp only [pow_one] at pk pq
  rw [gap, (co.pow_left b).card_divisors_mul, card_prime_power hr, count, pk, pq]
  omega

/-- For an even square a², the three prime forms described in the module
commentary give k = s^b*p*t and n+k = (r^b*q)^2. -/
theorem square_prime_triple {a b r s p q t : ℕ}
    (count : (a^2).divisors.card+1 = 2*b)
    (hr : r.Prime) (hs : s.Prime) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (rq : r ≠ q) (sp : s ≠ p) (st : s ≠ t) (pt : p ≠ t)
    (lower : s^b*p+a = r^b*q) (upper : t = r^b*q+a) :
    1 ≤ s^b*p*t ∧ (a^2).divisors.card+(s^b*p*t).divisors.card =
      (a^2+s^b*p*t).divisors.card := by
  have eq : a^2+s^b*p*t = (r^b*q)^2 := by rw [upper, ← lower]; ring
  have lhs := ((Nat.coprime_primes hs hp).mpr sp).pow_left b
  have rhs := (((Nat.coprime_primes hs ht).mpr st).pow_left b).mul_left
    ((Nat.coprime_primes hp ht).mpr pt)
  have sq := (((Nat.coprime_primes hr hq).mpr rq).pow_left (b*2)).pow_right 2
  have kp := card_prime_power hp 1
  have kt := card_prime_power ht 1
  simp only [pow_one] at kp kt
  refine ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hs.pos _) hp.pos) ht.pos, ?_⟩
  rw [eq, mul_pow, ← pow_mul, sq.card_divisors_mul, rhs.card_divisors_mul,
    lhs.card_divisors_mul, card_prime_power hr, card_prime_power hq,
    card_prime_power hs, kp, kt]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085044.main := by
  intro sieve residual n hn
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  cases e with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨m, by obtain ⟨x,hx⟩ := hm; omega, ?_⟩
    have h := dyadic 1 hm
    simp only [pow_one] at h
    rw [show m+m=2*m by omega, h]; omega
  | succ e =>
    by_cases four : 4 ∣ m.divisors.card
    · exact odd_part sieve e m 0 hm four
    let h := 2^e*m
    have twice : 2^(e+1)*m = 2*h := by dsimp [h]; ring
    have hpos : 0 < h := by omega
    by_cases eight : 8 ∣ (2^(e+1)*m).divisors.card
    · obtain ⟨s,hs⟩ := eight
      rw [hs, twice]
      exact even_shift sieve h s 0 hpos
    by_cases last : e+1=1 ∧ 4 ∣ (2^(e+1)*m).divisors.card
    · obtain ⟨he,s,hs⟩ := last
      have : e = 0 := by omega
      subst e
      rw [hs]
      exact odd_half sieve m s 0 hm
    exact residual _ m (by omega) hm four eight (by tauto)

end OMA.R_oeis_a085044_R3
