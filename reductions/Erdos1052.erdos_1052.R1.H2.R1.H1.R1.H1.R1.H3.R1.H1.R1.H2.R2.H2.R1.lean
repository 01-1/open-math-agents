import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2

/-!
# Splitting the 5, 17 case by the 2-adic valuation of the exponent of 2

Write `a = padicValNat 2 n`. The balance equation is
`(2^a + 1)(1 + 3^764) ∏ (p + 1) = 2^(a+1) 3^764 ∏ p`, taken over the simple odd primes `p`.
Two prime sources are fixed, independently of `a`.

* `41 ∣ 1 + 3^764`, so `41` is a simple prime and the only source of `41`. Since `7 ∣ 41 + 1`, the
  prime `7` is simple, and `41` is its only source. Hence no simple prime other than `41` is
  `≡ 6 (mod 7)`, and no simple prime is `≡ 40 (mod 41)`.
* In this case `11 ∤ n`, so `11 ∤ 2^a + 1` and no simple prime is `≡ 10 (mod 11)`.

Each odd prime factor of `2^a + 1` is simple. So whenever `a ≡ d (mod 2d)`, i.e. `2^d + 1 ∣ 2^a + 1`,
a single bad prime factor of `2^d + 1` excludes that `d`. This rules out
`d = 5, 6, 7, 16, 17, 41, 107, 113, 129, 137` and `d = 128`. The witnesses are
`11, 13, 43, 65537, 43691, 83, 643, 48817, 1033, 15619`, together with the prime factor
`5704689200685129054721 ≡ 6 (mod 7)` of the Fermat number `2^128 + 1`.

With `d = 32` and `d = 64` from the existing sieve, `v₂(a) ∈ {4, 5, 6, 7}` is impossible.
The step therefore splits into:
* `H1`: `v₂(a) ≤ 3`, keeping the existing sieve and adding the nine new exclusions with `v₂(d) ≤ 3`
  (`d = 5, 6, 7, 17, 41, 107, 113, 129, 137`);
* `H2`: `2^8 ∣ a`.

The primality certificates for `5704689200685129054721` and its helpers are copied from
@adammcarter's merged reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1`, renamed with
an `f7` prefix to avoid name clashes.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2
-- Credit: @PearlPeatovsky

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem f7prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]
    reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem f7prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]
    reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq f7prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem f7prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq f7prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)


/-- `b^d + 1 ∣ b^m + 1` when `m` is an odd multiple of `d`. -/
theorem pow_dvd_of_odd_mul' {b d m : ℕ} (h : m % (2 * d) = d) : b ^ d + 1 ∣ b ^ m + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = d * (2 * t + 1) := ⟨m / (2 * d), by
    have := Nat.div_add_mod m (2 * d)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rwa [one_pow, ← pow_mul] at hd

theorem forty_one_dvd : 41 ∣ 1 + 3 ^ 764 := by
  rw [add_comm]
  exact (show 41 ∣ 3 ^ 4 + 1 by norm_num).trans (pow_dvd_of_odd_mul' (by norm_num))

/-- A bad prime factor of `2^m + 1` contradicts the balance equation when `11` is not simple. -/
theorem bad_factor {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p)
    (h11 : 11 ∉ P) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hdvd : q ∣ 2 ^ m + 1)
    (hbad : q = 11 ∨ q % 11 = 10 ∨ (q % 7 = 6 ∧ q ≠ 41) ∨ q % 41 = 40) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 764 → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1, S2, S3, -, -, -, S7, S8⟩ := facts hP hK E
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hqP : q ∈ P := S2 q hq hq2 (hnz hq3) hdvd
  have h41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num))
    forty_one_dvd
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 h41 (by norm_num)
  rcases hbad with rfl | h | ⟨h, hne⟩ | h
  · exact h11 hqP
  · exact h11 (S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP (by omega))
  · exact hne (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 h41 q hqP (by norm_num)
      (by omega)).symm
  · exact S8 41 (by norm_num) (by norm_num) (hnz (by norm_num)) forty_one_dvd q hqP (by omega)

theorem kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p)
    (h11 : 11 ∉ P) {q d : ℕ} (hq : q.Prime) (hqd : q ∣ 2 ^ d + 1)
    (hbad : q ≠ 2 ∧ q ≠ 3 ∧ (q = 11 ∨ q % 11 = 10 ∨ (q % 7 = 6 ∧ q ≠ 41) ∨ q % 41 = 40))
    (hm : m % (2 * d) = d) : False :=
  bad_factor hP E h11 hq hbad.1 hbad.2.1 (hqd.trans (pow_dvd_of_odd_mul' hm)) hbad.2.2

/-- The balance equation of `n` with the set of simple odd primes, and `11` not among them. -/
theorem balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (h11 : ¬ 11 ∣ n) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 11 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 764 * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3sq := (hiff 3).mpr rfl
  have he2 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h3sq.2.2
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  refine ⟨_, hP, fun h11P => h11 ?_, E⟩
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h11P).1)

/-- The new exclusions `a ≢ d (mod 2d)`. -/
theorem newSieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (h11n : ¬ 11 ∣ n) :
    ∀ d ∈ ({5, 6, 7, 16, 17, 41, 107, 113, 128, 129, 137} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
  obtain ⟨P, hP, h11, E⟩ := balance h hiff he h11n
  intro d hd hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill hP E h11 (q := 11) (d := 5) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 13) (d := 6) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 43) (d := 7) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 65537) (d := 16) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 43691) (d := 17) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 83) (d := 41) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 643) (d := 107) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 48817) (d := 113) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 5704689200685129054721) (d := 128) f7prime_5704689200685129054721
      (Nat.dvd_of_mod_eq_zero (by norm_num)) (by norm_num) hm
  · exact kill hP E h11 (q := 1033) (d := 129) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 15619) (d := 137) (by norm_num) (by norm_num) (by norm_num) hm

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46,
        48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85,
        86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134,
        141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 6, 7, 17, 41, 107, 113, 129, 137} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → ¬ 11 ∣ n → 17 ∣ n → padicValNat 2 n % 16 ≠ 0 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    5 ∣ n → ¬ 11 ∣ n → 17 ∣ n → 256 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hs he sieve h5 h11 h17
  have ext := newSieve h hs he h11
  by_cases h16 : padicValNat 2 n % 16 = 0
  · have a1 := ext 16 (by simp)
    have a2 := sieve 32 (by simp)
    have a3 := sieve 64 (by simp)
    have a4 := ext 128 (by simp)
    have h256 : 256 ∣ padicValNat 2 n := by omega
    have := hB n h hs he h5 h11 h17 h256
    omega
  · have new : ∀ d ∈ ({5, 6, 7, 17, 41, 107, 113, 129, 137} : Finset ℕ),
        padicValNat 2 n % (2 * d) ≠ d := fun d hd => ext d (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      omega)
    have := hA n h hs he sieve new h5 h11 h17 h16
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1
