import OMAReductions.R_oeis_a064708_R1

/-!
A nine-term run around N = 2^a 3^b forces primes in both positions
adjacent to N/2 and N/3 and below N/4 whenever the corresponding
exponents are large. At either edge, use the applicable subset.
For an odd exponent n, lifting at 2 and 3 forces the entire smooth
part of x^n - 1 to divide n*(x-1), which is too small if it is the
entire absolute value. For squares the two halves of x-1 and x+1
are consecutive smooth numbers, bounded by the parent reduction.
The cofactor approach and square observation appear in team note #444900.
-/
namespace OMA.R_oeis_a064708_R1_H1_R2

private lemma growth (t n : ℕ) (ht : 3 ≤ t) (hn : 3 ≤ n) :
    n * (t + 1) + 1 < t ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [sq_nonneg (t - 3 : ℤ), Nat.mul_le_mul ht ht]
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right t (Nat.succ_le_of_lt ih),
      Nat.mul_le_mul hn ht, Nat.mul_le_mul ht ht]

private lemma smooth_dvd_linear (x : ℤ) {n u v : ℕ} (hn : Odd n)
    (hx : 6 ∣ x - 1) (h : (2 : ℤ)^u * 3^v ∣ x^n - 1) :
    (2 : ℤ)^u * 3^v ∣ (x-1) * n := by
  have h2 : (2 : ℤ)^u ∣ x^n - 1 := dvd_trans (dvd_mul_right _ _) h
  have h3 : (3 : ℤ)^v ∣ x^n - 1 := dvd_trans (dvd_mul_left _ _) h
  have e2 := emultiplicity_pow_sub_pow_of_prime (R := ℤ) Int.prime_two
    (y := (1 : ℤ)) (x := x) (by omega) (by omega) (n := n)
    (by exact_mod_cast (show ¬ 2 ∣ n by obtain ⟨k,hk⟩ := hn; omega))
  have e3 := Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide : Odd 3)
    (y := (1 : ℤ)) (x := x) (by omega) (by omega) n
  simp only [one_pow, Nat.cast_ofNat] at e2 e3
  rw [pow_dvd_iff_le_emultiplicity, e2] at h2
  rw [pow_dvd_iff_le_emultiplicity, e3] at h3
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  apply hcop.pow.mul_dvd
  · exact dvd_mul_of_dvd_left (pow_dvd_iff_le_emultiplicity.mpr h2) _
  · rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul (show Prime (3 : ℤ) from Nat.prime_iff_prime_int.mp Nat.prime_three)]
    simpa only [← Int.natCast_emultiplicity 3 n, Nat.cast_ofNat] using h3

/-- The neighbors of a multiple of six that is 3-smooth cannot be nontrivial
odd powers. A negative base represents the neighbor on the smaller side. -/
theorem odd_power_obstruction (x : ℤ) {n u v : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (ht : 3 ≤ x.natAbs) (hx : 6 ∣ x - 1) :
    (x^n - 1).natAbs ≠ 2^u * 3^v := by
  intro he
  have hd : (2 : ℤ)^u * 3^v ∣ x^n - 1 := by
    rw [← Int.natAbs_dvd_natAbs, he]
    simp [Int.natAbs_mul]
  have hd' := smooth_dvd_linear x hn hx hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_mul] at hd'
  have hne : x - 1 ≠ 0 := by
    rintro hz
    have : x = 1 := by omega
    simp [this] at ht
  have hpos : 0 < (x - 1).natAbs * n :=
    Nat.mul_pos (Int.natAbs_pos.mpr hne) (by omega)
  have hle := Nat.le_of_dvd hpos hd'
  have hbig := growth _ _ ht hn3
  have hlow := Int.natAbs_add_le (x^n - 1) 1
  have hsmall := Int.natAbs_sub_le x 1
  simp [Int.natAbs_pow] at hlow hle hsmall
  have := Nat.mul_le_mul_right n hsmall
  rw [Nat.mul_comm n] at hbig
  omega

private lemma odd_pow_mod_six (x : ℤ) {n : ℕ} (hn : Odd n) :
    x^n ≡ x [ZMOD 6] := by
  have cube : x^3 ≡ x [ZMOD 6] := by
    change x^3 % 6 = x % 6
    rw [← ((Int.mod_modEq x 6).pow 3 : (x % 6)^3 % 6 = x^3 % 6)]
    have h₁ := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
    generalize x % 6 = r at *
    interval_cases r <;> decide
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    exact (ih.mul_right _).trans (by simpa [pow_succ, mul_comm, mul_assoc] using cube)

/-- Both signs, stated over natural numbers. -/
theorem not_odd_power_neighbor {u v y n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hy : 3 ≤ y) (hn : Odd n) (hn3 : 3 ≤ n) :
    y^n ≠ 2^u * 3^v + 1 ∧ y^n + 1 ≠ 2^u * 3^v := by
  have h₆ : (6 : ℤ) ∣ 2^u * 3^v := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    exact ⟨2^u * 3^v, by simp only [pow_succ]; ring⟩
  constructor
  · intro e
    have e' : (y : ℤ)^n - 1 = 2^u * 3^v := by
      have : (y : ℤ)^n = 2^u * 3^v + 1 := by exact_mod_cast e
      omega
    have hx := (odd_pow_mod_six (y : ℤ) hn).dvd
    apply odd_power_obstruction (u := u) (v := v) (y : ℤ) hn hn3 (by simpa) (by rw [← e'] at h₆; omega)
    rw [e']; simp [Int.natAbs_mul]
  · intro e
    have e' : (y : ℤ)^n + 1 = 2^u * 3^v := by exact_mod_cast e
    have en : (-(y : ℤ))^n - 1 = -(2^u * 3^v) := by rw [hn.neg_pow]; omega
    have hx := (odd_pow_mod_six (-(y : ℤ)) hn).dvd
    apply odd_power_obstruction (u := u) (v := v) (-(y : ℤ)) hn hn3 (by simpa) (by rw [← e'] at h₆; rw [hn.neg_pow] at hx; omega)
    rw [en]; simp [Int.natAbs_mul]

open OMA.R_oeis_a064708_R1

private lemma square_bound {y u v : ℕ} (hy : Odd y) (e : y^2 = 2^u * 3^v + 1) :
    y ≤ 17 := by
  obtain ⟨t, rfl⟩ := hy
  have h : 4*t*(t+1) = 2^u*3^v := by nlinarith
  obtain ⟨i,j,h₁⟩ := smooth_dvd (a := u) (b := v) (d := t) (by rw [← h]; exact ⟨4*(t+1), by ring⟩)
  obtain ⟨k,l,h₂⟩ := smooth_dvd (a := u) (b := v) (d := t+1) (by rw [← h]; exact dvd_mul_left _ _)
  have hsmall := consec (h₁ ▸ h₂ : 2^i*3^j+1 = 2^k*3^l)
  omega

/-- Beyond the last square exception, a neighbor of a 3-smooth multiple
of six with just one distinct prime factor is itself prime. -/
theorem prime_neighbor {z u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 289 < z)
    (near : z = 2^u*3^v+1 ∨ z+1 = 2^u*3^v) (hc : z.primeFactors.card = 1) :
    z.Prime := by
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpow := pow_of_card_one hp (Nat.minFac_dvd z) (by omega) hc
  let n := z.factorization p
  change z = p^n at hpow
  have htwo : 2 ∣ 2^u * 3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  have hthree : 3 ∣ 2^u * 3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 hv.ne') _
  have hzodd : Odd z := by rw [Nat.odd_iff]; rcases near with h | h <;> omega
  have hn0 : n ≠ 0 := by intro h; simp [h] at hpow; omega
  have hpodd : Odd p := (Nat.odd_pow_iff hn0).mp (hpow ▸ hzodd)
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, ht⟩ := hpodd; omega
  by_cases hn1 : n = 1
  · simpa [hpow, hn1] using hp
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn
  · have hsq : z = (p^m)^2 := by rw [hpow, hm, pow_add, sq]
    rcases near with he | he
    · have small := square_bound (hpodd.pow) (hsq.symm.trans he)
      have := Nat.pow_le_pow_left small 2
      omega
    · have hmod : (p^m)^2 % 3 ≠ 2 := by
        rw [Nat.pow_mod]
        have h := Nat.mod_lt (p^m) (by decide : 0 < 3)
        generalize p^m % 3 = r at *
        interval_cases r <;> decide
      omega
  · have obs := not_odd_power_neighbor hu hv hp3 hn (by obtain ⟨t, ht⟩ := hn; omega)
    rcases near with he | he <;> rw [hpow] at he <;> tauto

private lemma prime_of_run_term {c z u v : ℕ}
    (hc : c = 2 ∨ c = 3 ∨ c = 4) (hu : 0 < u) (hv : 0 < v)
    (hz : 289 < z) (near : z = 2^u*3^v + 1 ∨ z+1 = 2^u*3^v)
    (hcard : (c*z).primeFactors.card = 2) : z.Prime := by
  have ht : 2 ∣ 2^u * 3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  have hh : 3 ∣ 2^u * 3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 hv.ne') _
  have h₂ : Nat.Coprime z 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rcases near with h | h <;> omega)).symm
  have h₃ : Nat.Coprime z 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (by rcases near with h | h <;> omega)).symm
  have hcop : Nat.Coprime z c := by
    rcases hc with rfl | rfl | rfl
    · exact h₂
    · exact h₃
    · exact h₂.mul_right h₂
  apply prime_neighbor hu hv hz near
  exact pp_of_coprime_mul (Nat.mul_comm z c) hcop (by omega) (by omega) hcard

/-- Extract the primes at the two positions c below and c above a center N. -/
private lemma window_pair {a b u v c : ℕ} (hc : c = 2 ∨ c = 3)
    (hu : 0 < u) (hv : 0 < v) (hlarge : 290 < 2^u*3^v)
    (heq : 2^a*3^b = c*(2^u*3^v))
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    (2^u*3^v-1).Prime ∧ (2^u*3^v+1).Prime := by
  have hh : c = 2 ∨ c = 3 ∨ c = 4 := by omega
  have hminus := hw (5-c) (by omega)
  have hplus := hw (5+c) (by omega)
  rw [heq] at hminus hplus
  have h₁ : c*(2^u*3^v-1) = c*(2^u*3^v)-5+(5-c) := by
    rcases hc with rfl | rfl <;> omega
  have h₂ : c*(2^u*3^v+1) = c*(2^u*3^v)-5+(5+c) := by
    rcases hc with rfl | rfl <;> omega
  exact ⟨prime_of_run_term hh hu hv (by omega) (Or.inr (by omega)) (h₁ ▸ hminus),
    prime_of_run_term hh hu hv (by omega) (Or.inl rfl) (h₂ ▸ hplus)⟩

private lemma halves {a b : ℕ} (ha : 13 ≤ a) (hb : 0 < b)
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    let N := 2^a*3^b
    (N/2-1).Prime ∧ (N/2+1).Prime ∧ (N/4-1).Prime := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a-2, by omega⟩
  let t := 2^u*3^b
  have ht : 290 < t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ u by omega)
    have h' := Nat.le_mul_of_pos_right (2^u) (pow_pos (by decide : 0 < 3) b)
    change 290 < 2^u*3^b
    omega
  have hN : 2^(u+2)*3^b = 4*t := by dsimp [t]; ring
  have hhalf : 2^(u+1)*3^b = 2*t := by dsimp [t]; ring
  have hpair := window_pair (c := 2) (u := u+1) (v := b) (Or.inl rfl)
    (by omega) hb (by omega) (by rw [hN,hhalf]; omega) hw
  have hcard := hw 1 (by decide)
  rw [hN] at hcard
  have hcard' : (4*(t-1)).primeFactors.card = 2 := by
    rwa [show 4*(t-1) = 4*t-5+1 by omega]
  have hq := prime_of_run_term (c := 4) (u := u) (v := b) (by decide)
    (by omega) hb (z := t-1) (by omega) (Or.inr (by change t-1+1=t; omega)) hcard'
  rw [hhalf] at hpair
  dsimp only
  rw [hN, show 4*t/2=2*t by omega, show 4*t/4=t by omega]
  exact ⟨hpair.1,hpair.2,hq⟩

private lemma thirds {a b : ℕ} (ha : 0 < a) (hb : 13 ≤ b)
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    let N := 2^a*3^b
    (N/3-1).Prime ∧ (N/3+1).Prime := by
  obtain ⟨v, rfl⟩ : ∃ v, b = v+1 := ⟨b-1, by omega⟩
  have hN : 2^a*3^(v+1) = 3*(2^a*3^v) := by ring
  have hlarge : 290 < 2^a*3^v := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ v by omega)
    have h' := Nat.le_mul_of_pos_left (3^v) (pow_pos (by decide : 0 < 2) a)
    omega
  have hh := window_pair (c := 3) (u := a) (v := v) (Or.inr rfl)
    ha (by omega) hlarge hN hw
  simpa [hN] using hh

/-- With b = 1 the term N-3 also forces a Mersenne prime. -/
private lemma mersenne_edge {a : ℕ} (ha : 13 ≤ a) (hr : a % 12 = 1)
    (hw : ∀ i < 9, (2^a*3^1 - 5 + i).primeFactors.card = 2) :
    (2^a-1).Prime := by
  let z := 2^a-1
  have hlow : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
  have he : z + 1 = 2^a := by dsimp [z]; omega
  have h4 : 4 ∣ 2^a := pow_dvd_pow 2 (show 2 ≤ a by omega)
  have hmod : (2:ℕ)^a % 3 = 2 := by
    obtain ⟨k,hk⟩ : Odd a := Nat.odd_iff.mpr (by omega)
    rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^2)]
    norm_num
  have hcop : z.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hw' := hw 2 (by decide)
  rw [pow_one, show 2^a*3-5+2 = z*3 by omega] at hw'
  have hc := pp_of_coprime_mul (rfl : z*3 = _) hcop (by omega) (by decide) hw'
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpw := pow_of_card_one hp (Nat.minFac_dvd z) (by omega) hc
  let n := z.factorization p
  change z = p^n at hpw
  have hn : n ≠ 0 := by intro e; simp [e] at hpw; omega
  have hpodd : Odd p := (Nat.odd_pow_iff hn).mp (hpw ▸ Nat.odd_iff.mpr (by omega))
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | hodd
  · have hs : z = (p^k)^2 := by rw [hpw,hk,pow_add,sq]
    have hm : (p^k)^2 % 4 ≠ 3 := by
      rw [Nat.pow_mod]
      have h := Nat.mod_lt (p^k) (by decide : 0 < 4)
      generalize p^k % 4 = r at *
      interval_cases r <;> decide
    omega
  · have e : (-(p : ℤ))^n - 1 = -(2:ℤ)^a := by
      rw [hodd.neg_pow]
      have : (p : ℤ)^n + 1 = 2^a := by exact_mod_cast hpw ▸ he
      omega
    have htwo := emultiplicity_pow_sub_pow_of_prime Int.prime_two
      (x := -(p:ℤ)) (y := 1) (by obtain ⟨k,hk⟩ := hpodd; omega)
      (by obtain ⟨k,hk⟩ := hpodd; omega) (n := n)
      (by exact_mod_cast (show ¬ 2 ∣ n by obtain ⟨k,hk⟩ := hodd; omega))
    simp only [one_pow,e,emultiplicity_neg] at htwo
    have hd : (2:ℤ)^a ∣ -(p:ℤ)-1 := by
      rw [pow_dvd_iff_le_emultiplicity, ← htwo, ← pow_dvd_iff_le_emultiplicity]
    have hd' : 2^a ∣ p+1 := by
      rw [← Int.natAbs_dvd_natAbs, show -(p:ℤ)-1 = -((p:ℤ)+1) by ring] at hd
      simpa only [Int.natAbs_neg, Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide, Int.natAbs_natCast, ← Nat.cast_one (R := ℤ), ← Nat.cast_add] using hd
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd'
    have hge := Nat.le_of_dvd (show 0 < z by omega) (Nat.minFac_dvd z)
    change p ≤ z at hge
    have : z = p := by omega
    change z.Prime
    exact this ▸ hp

/-- On the a = 1 edge, two positions must supply twin primes around N/3. -/
def H1 : Prop := ∀ b : ℕ, 13 ≤ b → b % 12 = 1 →
  let N := 2*3^b
  (N/3-1).Prime → (N/3+1).Prime →
  ∃ i ∈ ({0,1,3,4,6,7} : Finset ℕ), (N-5+i).primeFactors.card ≠ 2

/-- On the b = 1 edge, four positions must supply primes, including a Mersenne prime. -/
def H2 : Prop := ∀ a : ℕ, 13 ≤ a → a % 12 = 1 →
  let N := 2^a*3
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (2^a-1).Prime →
  ∃ i ∈ ({0,4,6,8} : Finset ℕ), (N-5+i).primeFactors.card ≠ 2

/-- In the interior, five primes are necessary. Only three odd terms remain. -/
def H3 : Prop := ∀ a b : ℕ, 13 ≤ a → 13 ≤ b → a % 12 = 1 → b % 12 = 1 →
  let N := 2^a*3^b
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (N/3-1).Prime → (N/3+1).Prime →
  (N-5).primeFactors.card ≠ 2 ∨ (N-1).primeFactors.card ≠ 2 ∨ (N+1).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064708_R1.H1 := by
  intro leftEdge rightEdge interior a b ha hb hw
  by_cases ha1 : a = 1
  · subst a
    by_cases hb1 : b = 1
    · subst b
      have := hw 0 (by decide)
      norm_num at this
    have hb' : 13 ≤ b := by omega
    obtain ⟨p,q⟩ := thirds (by decide : 0 < 1) hb' hw
    obtain ⟨i,hi,hbad⟩ := leftEdge b hb' hb p q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hbad (hw i (by omega))
  have ha' : 13 ≤ a := by omega
  by_cases hb1 : b = 1
  · subst b
    obtain ⟨p,q,r⟩ := halves ha' (by decide : 0 < 1) hw
    obtain ⟨i,hi,hbad⟩ := rightEdge a ha' ha p q r (mersenne_edge ha' ha hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hbad (hw i (by omega))
  have hb' : 13 ≤ b := by omega
  obtain ⟨p,q,r⟩ := halves ha' (by omega) hw
  obtain ⟨s,t⟩ := thirds (by omega) hb' hw
  have hN := N_ge (a := a) (b := b) (by omega) (by omega)
  rcases interior a b ha' hb' ha hb p q r s t with h | h | h
  · exact h (hw 0 (by decide))
  · apply h
    simpa only [show 2^a*3^b-5+4 = 2^a*3^b-1 by omega] using hw 4 (by decide)
  · apply h
    simpa only [show 2^a*3^b-5+6 = 2^a*3^b+1 by omega] using hw 6 (by decide)

end OMA.R_oeis_a064708_R1_H1_R2
