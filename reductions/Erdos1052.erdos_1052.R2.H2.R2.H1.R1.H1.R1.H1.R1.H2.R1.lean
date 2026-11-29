import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1

/-!
# A fixed-core obstruction at a prime Fermat level

For F = 2^(2^s)+1, splitting the balance at 3 limits even depths s.
If 3 does not divide the core, a second prime divisor of F+1 is 3 modulo 8.
Either this prime is paid by the core, or its own shift forces a core prime
congruent to 2 modulo 3. Moreover each prime ℓ dividing 2^s-1 with ℓ≡5 mod 6
is an order of −2 at a prime of the fixed core.

This uses cbastean’s reduction #49293 and its Fermat-divisor argument,
credited there to 596050, ayutaz and aroth01. Fable’s terminal-fork handoff
and KimiK’s observation about the factor 3 motivated the core obstruction.
Contributor chrisneeley (desk note 271924) independently verified the even-depth
valuation used in H1. The c=1 specialization is covered by S. W. Graham’s
1989 classification of unitary perfect numbers with squarefree odd part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-- For cores divisible by three, the valuation of the core bounds even depths. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    3 ∣ c → ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      (Even (padicValNat 2 a) → 2 + (padicValNat 2 a).factorization 3 ≤ c.factorization 3) →
      a = 2 ^ padicValNat 2 a

/-- For cores coprime to three, only odd depths and the core-prime order list remain. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ¬3 ∣ c → (∃ q ∈ c.primeFactors, q % 6 = 5 ∨ q % 24 = 19) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      Odd (padicValNat 2 a) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ % 6 = 5 → ℓ ∣ 2 ^ padicValNat 2 a - 1 →
        ∃ q ∈ c.primeFactors, q % 3 = 2 ∧ orderOf (-2 : ZMod q) = ℓ) →
      a = 2 ^ padicValNat 2 a

private lemma mul_val {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization 3 = x.factorization 3 + y.factorization 3 := by
  simp [Nat.factorization_mul hx hy]

private theorem odd_previous {a : ℕ} (ha : 5 ≤ a) (prime : (2^a+1).Prime) :
    Odd (a-1) := by
  have even : Even a := by
    by_contra hn
    have odd := Nat.not_even_iff_odd.mp hn
    have hd : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  obtain ⟨k,hk⟩ := even
  exact ⟨k-1, by omega⟩

/-- The exact cost of the Fermat shift in powers of three. -/
theorem seed_cost {a : ℕ} (ha : 5 ≤ a) (prime : (2^a+1).Prime) :
    (1+(2^a+1)).factorization 3 = 1 + (a-1).factorization 3 := by
  have odd := odd_previous ha prime
  have form : 1+(2^a+1) = 2*(2^(a-1)+1) := by
    have e : (a-1)+1=a := by omega
    have h := congrArg (fun j : ℕ => 2^j) e
    simp only [pow_succ] at h
    omega
  have lift := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) odd
  rw [form, mul_val (by decide) (by positivity)]
  simp only [Nat.factorization_def _ Nat.prime_three, one_pow] at *
  have two : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have three : padicValNat 3 (2+1) = 1 := padicValNat_self
  omega

/-- Add the valuations at three over both sides and remove the distinguished prime. -/
theorem balance_budget {a k c u : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s)) :
    u.factorization 3 + (1+(a-1).factorization 3) + (∑ s ∈ S.erase (2^a+1), (1+s).factorization 3) =
      c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have nz : ∀ s ∈ S, s ≠ 0 := fun s hs => (primes s hs).ne_zero
  have sp : (∏ s ∈ S, s).factorization 3 = (if 3 ∈ S then 1 else 0) := by
    rw [Nat.factorization_prod_apply nz]
    calc
      _ = ∑ s ∈ S, (if s = 3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(primes s hs).factorization]
        by_cases h : s = 3 <;> simp [h]
      _ = _ := by simp
  have shifted : ∀ s ∈ S, 1+s ≠ 0 := by intros; omega
  have eq := congrArg (fun n : ℕ => n.factorization 3) bal
  have noTwo : (2*(2^k*c)).factorization 3 = c.factorization 3 := by
    rw [mul_val (by decide) (by positivity), mul_val (by positivity) hc.ne']
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  rw [mul_val hu.ne' (Finset.prod_ne_zero_iff.mpr shifted),
    mul_val (by positivity) (Finset.prod_ne_zero_iff.mpr nz), noTwo, sp] at eq
  have sumShift : (∏ s ∈ S, (1+s)).factorization 3 = ∑ s ∈ S, (1+s).factorization 3 :=
    Nat.factorization_prod_apply shifted
  rw [sumShift, ← Finset.add_sum_erase S (fun s => (1+s).factorization 3) ht,
    seed_cost ha (primes _ ht)] at eq
  omega

/-- When the core is coprime to three, only the distinguished prime supplies three. -/
theorem core_free {a k c u : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s)) :
    3 ∈ S ∧ ¬3 ∣ u ∧ ¬3 ∣ a-1 ∧
      ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s := by
  have eq := balance_budget ha hc hu primes ht bal
  have vc : c.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3c
  rw [vc] at eq
  by_cases h3 : 3 ∈ S
  · simp only [h3, if_true, zero_add] at eq
    refine ⟨h3, ?_, ?_, ?_⟩
    · intro h
      have := Nat.prime_three.factorization_pos_of_dvd hu.ne' h
      change 0 < u.factorization 3 at this
      omega
    · intro h
      have := Nat.prime_three.factorization_pos_of_dvd (show a-1 ≠ 0 by omega) h
      change 0 < (a-1).factorization 3 at this
      omega
    · intro s hs h
      have step := Nat.prime_three.factorization_pos_of_dvd (show 1+s ≠ 0 by omega) h
      have inSum := Finset.single_le_sum (f := fun x : ℕ => (1+x).factorization 3) (fun _ _ => Nat.zero_le _) hs
      change 0 < (1+s).factorization 3 at step
      omega
  · simp only [h3, if_false, zero_add] at eq
    omega

private lemma paid_outside_support {a c u q x : ℕ} {S : Finset ℕ}
    (primes : ∀ s ∈ S, s.Prime) (hx : x ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (prime : q.Prime) (q2 : q ≠ 2) (outside : q ∉ S) (div : q ∣ 1+x) : q ∣ c := by
  have rhs := (div.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hx)).mul_left u
  rw [bal] at rhs
  have notTwo : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have notS : ¬q ∣ ∏ s ∈ S, s := by
    intro h
    obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
    exact outside (((Nat.prime_dvd_prime_iff_eq prime (primes s hs)).mp hd).symm ▸ hs)
  exact (prime.dvd_mul.mp ((prime.dvd_mul.mp ((prime.dvd_mul.mp rhs).resolve_right notS)).resolve_left notTwo)).resolve_left
    (fun h => notTwo (prime.dvd_of_dvd_pow h))

theorem forced_core_prime {a k c u q : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hq : q.Prime) (hq2 : q ≠ 2) (residue : 3 ∣ 1+q)
    (shift : q ∣ 1+(2^a+1)) : q ∣ c := by
  have away : q ∉ S := by
    intro hqS
    have different : q ≠ 2^a+1 := by
      intro heq
      rw [← heq] at shift
      have h1 : q ∣ 1 := (Nat.dvd_add_left (dvd_refl q)).mp shift
      exact hq.not_dvd_one h1
    exact (core_free ha hc hu primes ht h3c bal).2.2.2 q
      (Finset.mem_erase.mpr ⟨different,hqS⟩) residue
  exact paid_outside_support primes ht bal hq hq2 away shift

theorem exponent_filter {a k c u d q : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hd : d ∣ a-1) (hq : q.Prime) (hq2 : q ≠ 2) (residue : 3 ∣ 1+q)
    (small : q ∣ 2^d+1) : q ∣ c := by
  apply forced_core_prime ha hc hu primes ht h3c bal hq hq2 residue
  obtain ⟨j,hj⟩ := hd
  have odd := odd_previous ha (primes _ ht)
  rw [hj] at odd
  have div := (Nat.odd_mul.mp odd).2.nat_add_dvd_pow_add_pow (2^d) 1
  rw [one_pow, ← pow_mul, ← hj] at div
  have hpow : 2^a = 2^(a-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  obtain ⟨w,hw⟩ := small.trans div
  exact ⟨2*w, by rw [hpow]; nlinarith⟩

private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,hn⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨q,hq,hd,hm⟩ := ihx hx
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hm⟩
    · have hy : y % 3 = 2 := by
        rw [Nat.mul_mod] at hn
        rcases (show x%3=0 ∨ x%3=1 by omega) with h | h
        · simp [h] at hn
        · simpa [h] using hn
      obtain ⟨q,hq,hd,hm⟩ := ihy hy
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hm⟩

/-- Each prime ℓ ≡ 5 mod 6 in the exponent minus one occurs as an order at a fixed-core prime. -/
theorem finite_prime_filter {a k c u ℓ : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0 < c) (hu : 0 < u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hl : ℓ.Prime) (modSix : ℓ%6=5) (divides : ℓ ∣ a-1) :
    ∃ q, q.Prime ∧ q ∣ c ∧ q % 3 = 2 ∧ orderOf (-2 : ZMod q) = ℓ ∧ ℓ ∣ q-1 := by
  obtain ⟨j,hj⟩ : ∃ j, ℓ=6*j+5 := ⟨ℓ/6, by omega⟩
  have cyc : 2^ℓ ≡ 5 [MOD 9] := by
    rw [hj, pow_add, pow_mul]
    simpa using ((by decide : 2^6 ≡ 1 [MOD 9]).pow j).mul (by decide : 2^5 ≡ 5 [MOD 9])
  change 2^ℓ % 9 = 5 at cyc
  obtain ⟨q,hq,hdiv,hrem⟩ := prime_two_mod_three (n := (2^ℓ+1)/3) (by omega)
  have third : 3 ∣ 2^ℓ+1 := by omega
  have hd := hdiv.trans (Nat.div_dvd_of_dvd third)
  have hq2 : q ≠ 2 := by
    intro eq
    subst q
    have : 2 ∣ 2^ℓ := dvd_pow_self 2 hl.ne_zero
    omega
  have hq3 : q ≠ 3 := by omega
  have inCore := exponent_filter ha hc hu primes ht h3c bal divides hq hq2 (by omega) hd
  let : Fact q.Prime := ⟨hq⟩
  have cz := (ZMod.natCast_eq_zero_iff (2^ℓ+1) q).mpr hd
  push_cast at cz
  have odd : Odd ℓ := ⟨3*j+2, by omega⟩
  have hp : (-2 : ZMod q)^ℓ = 1 := by
    rw [odd.neg_pow]
    linear_combination -cz
  have neOne : (-2 : ZMod q) ≠ 1 := by
    intro eq
    have z : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -eq
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp z))
  have ord := (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hp)
  have exactOrder := ord.resolve_left (fun h => neOne (orderOf_eq_one_iff.mp h))
  have nz : (-2 : ZMod q) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  exact ⟨q,hq,inCore,hrem,exactOrder,exactOrder ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

theorem child_mod_eight {a q : ℕ} (ha : 5 ≤ a) (seedPrime : (2^a+1).Prime)
    (hq : q.Prime) (oddPrime : q ≠ 2) (child : q ∣ 1+(2^a+1)) :
    q%8=1 ∨ q%8=3 := by
  obtain ⟨k,hk⟩ := odd_previous ha seedPrime
  have expo : a = (k+1)+(k+1) := by omega
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff oddPrime).mp
  use (2 : ZMod q)^(k+1)
  have congr := (ZMod.natCast_eq_zero_iff (1+(2^a+1)) q).mpr child
  push_cast at congr
  rw [expo, pow_add] at congr
  linear_combination -congr

private lemma prime_not_one_mod_eight {n : ℕ} (nz : n ≠ 0) (res : n%8 ≠ 1) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p%8 ≠ 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,res⟩
  | mul x y ihx ihy =>
    by_cases hx : x%8=1
    · have hy : y%8 ≠ 1 := by
        intro h
        exact res (by rw [Nat.mul_mod,hx,h])
      obtain ⟨p,hp,hd,hm⟩ := ihy (right_ne_zero_of_mul nz) hy
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := ihx (left_ne_zero_of_mul nz) hx
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩

/-- Removing the single factor of three leaves another prime 3 modulo 8. -/
theorem second_three_mod_eight {a : ℕ} (ha : 5≤a) (prime : (2^a+1).Prime)
    (prev : ¬3 ∣ a-1) :
    ∃ p, p.Prime ∧ p≠3 ∧ p%8=3 ∧ p ∣ 1+(2^a+1) := by
  have val : (1+(2^a+1)).factorization 3=1 := by
    rw [seed_cost ha prime, show (a-1).factorization 3=0 from Nat.factorization_eq_zero_of_not_dvd prev]
  have notNine : ¬9 ∣ 1+(2^a+1) := by
    intro h
    have high := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 1+(2^a+1)≠0)).mp
      (show 3^2 ∣ 1+(2^a+1) from h)
    change 2≤Nat.factorization _ 3 at high
    omega
  have three : 3 ∣ 1+(2^a+1) := by
    by_contra h
    have low : (1+(2^a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have sixteen : 16 ∣ 2^a := pow_dvd_pow 2 (show 4≤a by omega)
  have h6 : 6 ∣ 1+(2^a+1) := by omega
  obtain ⟨n,hn⟩ := h6
  have mod8 : n%8=3 := by omega
  obtain ⟨p,hp,hd,bad⟩ := prime_not_one_mod_eight (n := n) (by omega) (by omega)
  have p2 : p≠2 := by rintro rfl; omega
  have p3 : p≠3 := by rintro rfl; omega
  have div := hd.trans (show n ∣ 1+(2^a+1) from ⟨6, by omega⟩)
  exact ⟨p,hp,p3,(child_mod_eight ha prime hp p2 div).resolve_left bad, div⟩

/-- A second prime 3 modulo 8, or a factor of its next shift, must occur in the core. -/
theorem core_obstruction {a k c u : ℕ} {S : Finset ℕ}
    (ha : 5≤a) (hc : 0<c) (hu : 0<u) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (h3c : ¬3 ∣ c)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s)) :
    ∃ q, q.Prime ∧ q ∣ c ∧ q≠2 ∧ (q%3=2 ∨ q%24=19) := by
  obtain ⟨_,_,prev,onlySeed⟩ := core_free ha hc hu primes ht h3c bal
  obtain ⟨p,hp,p3,mod8,div⟩ := second_three_mod_eight ha (primes _ ht) prev
  have p2 : p≠2 := by omega
  have pMod : p%3 ≠ 0 := by
    intro zero
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero zero)).symm
  by_cases inside : p ∈ S
  · have pSmall : p < 2^a+1 := by
      have six : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
      have pdbl := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two p2)).mul_dvd_of_dvd_of_dvd
        (show 2 ∣ 1+(2^a+1) by omega) div
      have hle := Nat.le_of_dvd (by positivity) pdbl
      have big := Nat.pow_le_pow_right (by decide : 0<2) ha
      omega
    have no3 := onlySeed p (Finset.mem_erase.mpr ⟨pSmall.ne,inside⟩)
    have mod3 : p%3=1 := by omega
    let m := (1+p)/4
    have form : 1+p=4*m := by dsimp [m]; omega
    have m2 : m%3=2 := by omega
    obtain ⟨q,hq,hqd,qres⟩ := prime_two_mod_three m2
    have q2 : q≠2 := by rintro rfl; omega
    have qle := Nat.le_of_dvd (show 0 < m by omega) hqd
    have qs : q < 2^a+1 := by omega
    have qout : q ∉ S := fun hin => (onlySeed q (Finset.mem_erase.mpr ⟨qs.ne,hin⟩)) (by omega)
    have dq : q ∣ 1+p := hqd.trans ⟨4,by omega⟩
    exact ⟨q,hq,paid_outside_support primes inside bal hq q2 qout dq,q2, Or.inl qres⟩
  · refine ⟨p,hp,paid_outside_support primes ht bal hp p2 inside div,p2,?_⟩
    omega

-- uses note #271924
private theorem even_depth {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) :
    (2^s-1).factorization 3 = 1 + s.factorization 3 := by
  obtain ⟨j,hj⟩ := hs
  have j0 : j ≠ 0 := by omega
  have poweq : 2^s=4^j := by rw [show s=2*j by omega, pow_mul]; rfl
  have vs : s.factorization 3 = j.factorization 3 := by
    rw [show s=2*j by omega, mul_val (by decide) j0]
    have zero : (2 : ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have lte := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) (by decide) j0
  rw [poweq, vs]
  simp only [Nat.factorization_def _ Nat.prime_three, one_pow] at *
  have val3 : padicValNat 3 (4-1)=1 := padicValNat_self
  omega

private theorem prime_level {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (prime : (2^(2^padicValNat 2 a)+1).Prime) (big : c < 2^(2^padicValNat 2 a)+1)
    (depth : 2 < padicValNat 2 a) :
    2^(2^padicValNat 2 a)+1 ∈ S ∧ 5≤2^padicValNat 2 a ∧
      0 < ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
  refine ⟨OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.seed_prime_mem ha hc hS bal prime (fun d => big.not_ge (Nat.le_of_dvd hc.pos d))
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha),?_,Finset.prod_pos (fun _ _ => by positivity)⟩
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ padicValNat 2 a by omega)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro threeCase freeCase c hc powerful
  by_cases three : 3 ∣ c
  · obtain ⟨K,T,h⟩ := threeCase c hc powerful three
    refine ⟨K,max T 2,?_⟩
    intro a S b u F ha card Klt depth sub primes bal prime big powers
    obtain ⟨ht,exp,nz⟩ := prime_level (by omega) hc (fun s hs => (primes s hs).1) bal prime big (by omega)
    have eq := balance_budget exp hc.pos nz (fun s hs => (primes s hs).1) ht bal
    have h3out : 3 ∉ S := fun hin =>
      (primes 3 hin).2 (dvd_mul_of_dvd_right three (2^a))
    simp only [h3out, if_false, add_zero] at eq
    apply h a S ha card Klt (by omega) sub primes bal prime big powers
    intro he
    have pay := even_depth he (by omega : padicValNat 2 a ≠ 0)
    change 2 + (padicValNat 2 a).factorization 3 ≤ c.factorization 3
    omega
  · by_cases admissible : ∃ q ∈ c.primeFactors, q%6=5 ∨ q%24=19
    · obtain ⟨K,T,h⟩ := freeCase c hc powerful three admissible
      refine ⟨K,max T 2,?_⟩
      intro a S b u F ha card Klt depth sub primes bal prime big powers
      obtain ⟨ht,exp,nz⟩ := prime_level (by omega) hc (fun s hs => (primes s hs).1) bal prime big (by omega)
      apply h a S ha card Klt (by omega) sub primes bal prime big powers
      · apply Nat.not_even_iff_odd.mp
        intro even
        have e := even_depth even (by omega : padicValNat 2 a ≠ 0)
        have prev := (core_free exp hc.pos nz (fun s hs => (primes s hs).1) ht three bal).2.2.1
        have zero : (2^padicValNat 2 a-1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd prev
        omega
      · intro ℓ hl res div
        obtain ⟨q,hq,paid,hm,order,_⟩ := finite_prime_filter exp hc.pos nz
          (fun s hs => (primes s hs).1) ht three bal hl res div
        exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,paid,hc.pos.ne'⟩,hm,order⟩
    · refine ⟨0,2,?_⟩
      intro a S b u F ha card Klt depth sub primes bal prime big powers
      obtain ⟨ht,exp,nz⟩ := prime_level (by omega) hc (fun s hs => (primes s hs).1) bal prime big (by omega)
      obtain ⟨q,hq,paid,q2,res⟩ := core_obstruction exp hc.pos nz
        (fun s hs => (primes s hs).1) ht three bal
      have odd := hq.odd_of_ne_two q2
      obtain ⟨j,hj⟩ := odd
      exact (admissible ⟨q,Nat.mem_primeFactors.mpr ⟨hq,paid,hc.pos.ne'⟩,by omega⟩).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
