import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Multiplicity

/-!
# Restrictions on pairs of prime factors of the odd exponent of 5

Credit: @bdolan02 for the base-five reduction and the explicit divisor pair.
The balance and the sieve through 283 are @adammcarter's. The prime-square
lifting argument adapts @IBaklanov's base-three exponent-gcd proof, commit
41106b1a2d8a70dcc79bfcb1ec5c91f897e38f03.

If d divides the odd exponent e, then e and 1 + 5^d are coprime. In
particular 14737 and 88423 cannot both divide e. This restricts which
prime residues allowed by the sieve through 283 can occur together. The uniform
bounds on the exponent of 2 for the two residual cases remain open here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
  (esieve odd_divisor_mod_six odd_of_dvd_odd)

/-- A prime dividing both the exponent and the shifted power occurs at least twice. -/
private theorem square_in_shift {p e : ℕ} (hp : p.Prime) (hop : Odd p)
    (pe : p ∣ e) (hit : p ∣ 1 + 5^e) : p^2 ∣ 1 + 5^e := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := pe
  let y := (5 : ℕ)^k
  have hpow : (5 : ℕ)^(p*k) = y^p := by rw [Nat.mul_comm p k, pow_mul]
  rw [hpow, add_comm 1] at hit ⊢
  have hdiv : p ∣ y+1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at hz
    rw [ZMod.pow_card] at hz
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact hz)
  have hn : ¬ p ∣ y := fun hy => hp.not_dvd_one ((Nat.dvd_add_right hy).mp hdiv)
  have hval := padicValNat.pow_add_pow (x := y) (y := 1) hop hdiv hn hop
  rw [one_pow, padicValNat_self] at hval
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [hval]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) hdiv) 1

/-- The exponent is coprime to one plus five raised to each divisor of e. -/
theorem coprime_shift_of_dvd {a e d : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (ho : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    (hd : d ∣ e) : Nat.Coprime e (1+5^d) := by
  have cop : Nat.Coprime e (1+5^e) := by
    refine Nat.coprime_of_dvd fun p hp hpe hit => ?_
    have hp2 : p ≠ 2 := fun hp2 => ho.not_two_dvd_nat (hp2 ▸ hpe)
    have hp5 : p ≠ 5 := by
      rintro rfl
      have h5 : 5 ∣ (5 : ℕ)^e := dvd_pow_self 5 (by rintro rfl; exact ho.not_two_dvd_nat (dvd_zero 2))
      exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left h5).mp hit)
    have hs := square_in_shift hp (hp.odd_of_ne_two hp2) hpe hit
    rw [pow_two] at hs
    exact S_sq hS (hK5 e) balance hp hp2 (by simpa using hp5)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _)
  exact cop.coprime_dvd_right (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp ho)))

/-- Both primes are one modulo six and exceed the range of the earlier divisor sieve. -/
theorem excluded_pair {a e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (ho : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    ¬ (14737 ∣ e ∧ 88423 ∣ e) := by
  rintro ⟨hd, hr⟩
  have hit : 88423 ∣ 1 + (5 : ℕ)^14737 := by decide +kernel
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨88423, by norm_num, hr, hit⟩
    (coprime_shift_of_dvd hS ho balance hd)

/-- Transfer the earlier sieve to the product orientation of the base-five branch.
    Its positivity and coprimality assumptions force all members of S to be odd. -/
theorem base_five_balance {a e : ℕ} {S : Finset ℕ} (ha : 0 < a) (he : 2 ≤ e) (ho : Odd e)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*5^e)
    (balance : (1+2^a)*(1+5^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    283 < e ∧ ∀ d, d ∣ e → d % 6 = 1 ∧ Nat.Coprime e (1+5^d) := by
  have primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨(hS p hp).1, ?_⟩
    rintro rfl
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have eqn : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p) := by
    simpa only [Nat.add_comm 1] using balance
  have hrs := Nat.odd_iff.mp ho
  constructor
  · by_contra! hle
    exact esieve primes eqn e (by omega) hle (by omega) (Nat.mod_eq_of_lt (by omega))
  · intro d hd
    exact ⟨odd_divisor_mod_six primes eqn (odd_of_dvd_odd hd hrs)
      (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd hrs)), coprime_shift_of_dvd primes ho eqn hd⟩

/-- There are no primes congruent to one modulo six strictly between 283 and 307. -/
private theorem first_possible_prime {p : ℕ} (hp : p.Prime) (lo : 283 < p)
    (hm : p % 6 = 1) : 307 ≤ p := by
  by_contra! h
  have cases : p = 289 ∨ p = 295 ∨ p = 301 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num at hp

/-- The exponent is a power of one prime at least 307 and one modulo six. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 307 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = n.factorization 5) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

/-- The exponent has at least two different prime factors. All its divisors
    satisfy the compatibility condition with the shifted powers of five. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    2 ≤ (n.factorization 5).primeFactors.card → 94249 ≤ n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ p, p.Prime → p ∣ n.factorization 5 → 307 ≤ p ∧ p % 6 = 1) →
    (∀ d, d ∣ n.factorization 5 → Nat.Coprime (n.factorization 5) (1+5^d)) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨A, powerBound⟩ ⟨B, mixedBound⟩
  refine ⟨max A B, ?_⟩
  intro n perfect onlyFive oldLower oddExp residues oldSieve evenA indices
  let e := n.factorization 5
  have primes (p : ℕ) (hp : p.Prime) (hd : p ∣ e) : 307 ≤ p ∧ p % 6 = 1 := by
    have res := residues p hd
    have lo : 283 < p := by
      by_contra! h
      have hp2 : p ≠ 2 := fun eq => oddExp.not_two_dvd_nat (eq ▸ hd)
      exact oldSieve p (by have := hp.two_le; omega) h hd
    exact ⟨first_possible_prime hp lo res, res⟩
  by_cases power : IsPrimePow e
  · obtain ⟨p, k, hp, hk, eq⟩ := (isPrimePow_nat_iff e).mp power
    have hd : p ∣ e := eq ▸ dvd_pow_self p hk.ne'
    have good := primes p hp hd
    exact (powerBound n perfect onlyFive ⟨p, k, hp, good.1, good.2, hk, eq⟩ evenA indices).trans
      (le_max_left A B)
  · have he : 2 ≤ e := by dsimp [e]; omega
    have many : 2 ≤ e.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le he).mp power)
    have composite : ¬ e.Prime := fun hp => power hp.isPrimePow
    have least := (primes e.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd e)).1
    have lower : 94249 ≤ e := calc
      94249 = 307^2 := by decide
      _ ≤ e.minFac^2 := Nat.pow_le_pow_left least 2
      _ ≤ e := Nat.minFac_sq_le_self (by omega) composite
    obtain ⟨hS, _, eqn⟩ := setup perfect onlyFive
    exact (mixedBound n perfect onlyFive many lower oddExp primes
      (fun _ hd => coprime_shift_of_dvd hS oddExp eqn hd) evenA indices).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3
