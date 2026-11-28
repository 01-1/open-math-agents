import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3
-- Credit: @nocluetoday

/-!
Let r be the largest prime factor of a unitary perfect n in this branch. If r = 2l + 1
with l prime and l > 3, an odd prime source p of r has odd exponent e. The order
of -p modulo r forces l to divide e. The prime factors of (1 + p ^ l)/(1 + p) are all
1 modulo l and at most r, so the quotient is a power r ^ k. Applying the same
order argument at r shows that r does not divide e. Thus the exact multiplicity
of r in 1 + p ^ e is k.

H1 is the negative-base square case of Ljunggren's theorem (see Lemma 2.1 in
N. Terai, Bull. Aust. Math. Soc., doi:10.1017/S0004972713000981). It forces k
odd, and reducing the quotient identity modulo 3 forces p = 2 modulo 3.
Consequently the unique odd-exponent prime of this residue class is the sole
source of r, with odd multiplicity. This makes r itself the unique prime,
contradicting the fact that a prime cannot divide one plus its own power.
H2 is the remaining uniform bound when the largest prime avoids these values.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R3

def H1 : Prop :=
  ∀ p l y : ℕ, p.Prime → 2 < p → l.Prime → 3 < l →
    1 + p ^ l ≠ (p + 1) * y ^ 2

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    (∀ l : ℕ, l.Prime → 3 < l → 2 * l + 1 ∈ n.primeFactors →
      ∃ p ∈ n.primeFactors, 2 * l + 1 < p) →
    padicValNat 2 n ≤ A

theorem odd_exponent {r p e : ℕ} (hr : r.Prime) (hr4 : r % 4 = 3)
    (hd : r ∣ 1 + p ^ e) : e % 2 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  by_contra h
  have he : e = (e / 2) * 2 := by omega
  have hz := (ZMod.natCast_eq_zero_iff (1 + p ^ e) r).mpr hd
  push_cast at hz
  rw [he, pow_mul] at hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by linear_combination hz :
    ((p : ZMod r) ^ (e / 2)) ^ 2 = -1) hr4

theorem no_linear_source {r p P : ℕ} (hr : r.Prime) (hr4 : r % 4 = 3)
    (hodd : p % 2 = 1) (hp : p ≤ P) (hlarge : P + 1 < 2 * r) :
    ¬ r ∣ 1 + p := by
  intro hd
  have hc : Nat.Coprime r 2 := hr.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)
  rw [show 1 + p = 2 * ((1 + p) / 2) by omega] at hd
  have := Nat.le_of_dvd (by omega : 0 < (1 + p) / 2) (hc.dvd_of_dvd_mul_left hd)
  omega

theorem eligible {n P r p : ℕ} (hr : r.Prime) (hr4 : r % 4 = 3)
    (hp : p ∈ n.primeFactors) (hpP : p ≤ P) (hlarge : P + 1 < 2 * r)
    (ha : n.factorization 2 % 2 = 0) (hd : r ∣ 1 + p ^ n.factorization p) :
    p ≠ 2 ∧ n.factorization p % 2 = 1 ∧ 3 ≤ n.factorization p := by
  have hodd := odd_exponent hr hr4 hd
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hpo := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left hp2
  refine ⟨hp2, hodd, ?_⟩
  by_contra! h
  have he : n.factorization p = 1 := by omega
  rw [he, pow_one] at hd
  exact no_linear_source hr hr4 (Nat.odd_iff.mp hpo) hpP hlarge hd


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

theorem order_witness {t p e : ℕ} (ht : t.Prime) (he : Odd e)
    (hdiv : t ∣ 1 + p ^ e) (hlin : ¬ t ∣ p + 1) :
    ∃ m : ℕ, m ≠ 1 ∧ m ∣ e ∧ m ∣ t - 1 := by
  let : Fact t.Prime := ⟨ht⟩
  let x := -(p : ZMod t)
  have hzero := (ZMod.natCast_eq_zero_iff (1 + p ^ e) t).mpr hdiv
  push_cast at hzero
  have hpow : x ^ e = 1 := by
    dsimp [x]
    rw [he.neg_pow]
    linear_combination -hzero
  have hx : x ≠ 0 := by
    intro hz
    have he0 : e ≠ 0 := by have := Nat.odd_iff.mp he; omega
    simp [hz, zero_pow he0] at hpow
  refine ⟨orderOf x, ?_, orderOf_dvd_of_pow_eq_one hpow,
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)⟩
  intro hone
  have hh := orderOf_eq_one_iff.mp hone
  apply hlin
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  dsimp [x] at hh
  linear_combination -hh

theorem quotient_order {p d Q t : ℕ} (hd : d.Prime) (ho : Odd d)
    (hdlin : ¬ d ∣ p + 1) (hQ : 1 + p ^ d = (p + 1) * Q)
    (hm : Q ≡ d [MOD p + 1]) (ht : t.Prime) (htQ : t ∣ Q) :
    d ∣ t - 1 := by
  have hlin : ¬ t ∣ p + 1 := by
    intro h
    have heq := hm.of_dvd h
    change Q % t = d % t at heq
    have htd : t ∣ d := Nat.dvd_of_mod_eq_zero
      (heq.symm.trans (Nat.mod_eq_zero_of_dvd htQ))
    have he := (Nat.prime_dvd_prime_iff_eq ht hd).mp htd
    exact hdlin (he ▸ h)
  have htout : t ∣ 1 + p ^ d := hQ ▸ dvd_mul_of_dvd_right htQ _
  obtain ⟨m, hne, hmd, hmt⟩ := order_witness ht ho htout hlin
  rcases (Nat.dvd_prime hd).mp hmd with hm1 | rfl
  · exact (hne hm1).elim
  · exact hmt

theorem stage_dvd {p d e : ℕ} (hd : d ∣ e) (ho : Odd e) :
    1 + p ^ d ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := hd
  have hk := (Nat.odd_mul.mp ho).2
  have hh := hk.nat_add_dvd_pow_add_pow (p ^ d) 1
  simpa [← pow_mul, add_comm] using hh

theorem safe_mod_three {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hs : r = 2 * l + 1) (hlbig : 3 < l) : l % 3 = 2 ∧ r % 3 = 2 := by
  have hln : l % 3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have hrn : r % 3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  omega

theorem half_no_linear {l r p : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hs : r = 2 * l + 1) (hlbig : 3 < l) (hp : p.Prime) (hp2 : p ≠ 2) (hpr : p ≤ r) :
    ¬ l ∣ p + 1 := by
  intro hd
  have hpodd := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
  have hl2 : Nat.Coprime l 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp h; omega)).symm
  rw [show p + 1 = 2 * ((p + 1) / 2) by omega] at hd
  obtain ⟨k, hk⟩ := hl2.dvd_of_dvd_mul_left hd
  have hk1 : k = 1 := by
    by_contra hh
    by_cases hz : k = 0
    · simp [hz] at hk; omega
    · have hh2 : 2 ≤ k := by omega
      have := Nat.mul_le_mul_left l hh2
      omega
  rw [hk1, mul_one] at hk
  have hmod := (safe_mod_three hl hr hs hlbig).1
  have hp3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hp3
  omega

theorem safe_stage {l r p e : ℕ} (hl : l.Prime) (hr : r.Prime) (hs : r = 2 * l + 1)
    (hlbig : 3 < l) (hp : p.Prime) (hp2 : p ≠ 2) (hpr : p ≤ r) (ho : Odd e)
    (hsupp : ∀ t, t.Prime → t ∣ 1 + p ^ e → t ≤ r) (hd : r ∣ 1 + p ^ e) :
    ∃ k : ℕ, 1 + p ^ l = (p + 1) * r ^ k ∧ l ∣ e ∧ ¬r ∣ e := by
  have hlo := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hr4 : r % 4 = 3 := by omega
  have hpodd := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
  have hrlin : ¬r ∣ p + 1 := by
    rw [add_comm p 1]
    exact no_linear_source hr hr4 hpodd hpr (by omega)
  have hel : l ∣ e := by
    obtain ⟨m, hm1, hme, hmr⟩ := order_witness hr ho hd hrlin
    have hm2 : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h
      obtain ⟨k, hk⟩ := h.trans hme
      have := Nat.odd_iff.mp ho
      omega)).symm
    rw [show r - 1 = 2 * l by omega] at hmr
    rcases (Nat.dvd_prime hl).mp (hm2.dvd_of_dvd_mul_left hmr) with hon | rfl
    · exact (hm1 hon).elim
    · exact hme
  have her : ¬ r ∣ e := by
    intro hre
    obtain ⟨Q, hQ, hm⟩ := exists_quot_mod (z:=p) (hr.eq_two_or_odd'.resolve_left (by omega))
    have hQbig : 1 < Q := by
      have hgt := lt_self_pow₀ hp.one_lt (show 1 < r by omega)
      by_contra! h
      have hh := Nat.mul_le_mul_left (p + 1) h
      rw [mul_one] at hh
      omega
    obtain ⟨t, ht, htQ⟩ := Nat.exists_prime_and_dvd hQbig.ne'
    have hrt := quotient_order hr (hr.eq_two_or_odd'.resolve_left (by omega)) hrlin hQ hm ht htQ
    have htout : t ∣ 1 + p ^ r := hQ ▸ dvd_mul_of_dvd_right htQ _
    have hb := hsupp t ht (htout.trans (stage_dvd hre ho))
    have := Nat.le_of_dvd (by have := ht.two_le; omega : 0 < t-1) hrt
    omega
  obtain ⟨Q, hQ, hm⟩ := exists_quot_mod (z:=p) (Nat.odd_iff.mpr hlo)
  have hQne : Q ≠ 0 := by intro hz; simp [hz] at hQ
  have hQpow := Nat.eq_prime_pow_of_unique_prime_dvd (p:=r) hQne (by
    intro t ht htQ
    have hlt := quotient_order hl (Nat.odd_iff.mpr hlo)
      (half_no_linear hl hr hs hlbig hp hp2 hpr) hQ hm ht htQ
    have htout : t ∣ 1 + p ^ l := hQ ▸ dvd_mul_of_dvd_right htQ _
    have hb := hsupp t ht (htout.trans (stage_dvd hel ho))
    have ht2 : t ≠ 2 := by
      rintro rfl
      norm_num at hlt
      omega
    have hto := Nat.odd_iff.mp (ht.eq_two_or_odd'.resolve_left ht2)
    obtain ⟨j, hj⟩ := hlt
    have hj2 : j ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left l h
      omega
    have htmin := ht.two_le
    interval_cases j <;> simp only [mul_zero, mul_one, mul_two] at hj <;> omega)
  exact ⟨_, hQpow ▸ hQ, hel, her⟩

theorem output_valuation {l r p e k : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hlbig : 3 < l) (he : Odd e) (hle : l ∣ e) (hre : ¬ r ∣ e)
    (hlin : ¬ r ∣ p + 1) (hstage : 1 + p ^ l = (p + 1) * r ^ k) :
    (1 + p ^ e).factorization r = k := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [pow_zero, mul_one] at hstage
    have := lt_self_pow₀ hp.one_lt (show 1 < l by omega)
    omega
  have hrd : r ∣ p ^ l + 1 := by
    rw [add_comm, hstage]
    exact dvd_mul_of_dvd_right (dvd_pow_self r hk) _
  obtain ⟨m, hm⟩ := hle
  have hom : Odd m := (Nat.odd_mul.mp (hm ▸ he)).2
  obtain ⟨W, hW, hWmod⟩ := exists_quot_mod (z := p ^ l) hom
  have hWne : W ≠ 0 := by intro h; simp [h] at hW
  have hrW : ¬ r ∣ W := by
    intro hd
    have hmod : W ≡ m [MOD r] := Nat.ModEq.of_dvd hrd hWmod
    change W % r = m % r at hmod
    apply hre
    rw [hm]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero
      (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hd))) _
  have hrpos := hr.pos
  rw [hm, pow_mul, hW, add_comm (p ^ l) 1, hstage,
    Nat.factorization_mul (by positivity) hWne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (pow_ne_zero _ hr.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hlin, Nat.factorization_pow_self hr,
    Nat.factorization_eq_zero_of_not_dvd hrW]
  omega

theorem residue_of_odd_stage {l r p k : ℕ} (hr3 : r % 3 = 2) (hl : l ≠ 0)
    (hk : Odd k) (hstage : 1 + p ^ l = (p + 1) * r ^ k) : p % 3 = 2 := by
  have hrk : r ^ k ≡ 2 [MOD 3] := by
    obtain ⟨t, rfl⟩ := hk
    have h := (show r ≡ 2 [MOD 3] from hr3).pow (2 * t + 1)
    have h2 : (2:ℕ) ^ (2 * t + 1) ≡ 2 [MOD 3] := by
      rw [pow_succ, pow_mul]
      have h4 := (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow t
      simpa using h4.mul_right 2
    exact h.trans h2
  by_contra hn
  have hcompare := congrArg (fun x : ℕ => x % 3) hstage
  change (1 + p ^ l) % 3 = ((p + 1) * r ^ k) % 3 at hcompare
  rw [Nat.add_mod 1 (p ^ l), Nat.mul_mod (p + 1) (r ^ k), Nat.add_mod p 1] at hcompare
  have hp0 : p % 3 = 0 ∨ p % 3 = 1 := by omega
  rcases hp0 with hp0 | hp1
  · have hpL : p ^ l ≡ 0 [MOD 3] := by
      simpa [zero_pow hl] using (show p ≡ 0 [MOD 3] from hp0).pow l
    change p ^ l % 3 = 0 at hpL
    change r ^ k % 3 = 2 at hrk
    simp [hp0, hpL, hrk] at hcompare
  · have hpL : p ^ l ≡ 1 [MOD 3] := by
      simpa using (show p ≡ 1 [MOD 3] from hp1).pow l
    change p ^ l % 3 = 1 at hpL
    change r ^ k % 3 = 2 at hrk
    simp [hp1, hpL, hrk] at hcompare

theorem no_safe_maximum
    (hnosquare : ∀ p l y : ℕ, p.Prime → 2 < p → l.Prime → 3 < l →
      1 + p ^ l ≠ (p + 1) * y ^ 2)
    {n r l q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrn : r ∈ n.primeFactors) (hmax : ∀ p ∈ n.primeFactors, p ≤ r)
    (hl : l.Prime) (hlbig : 3 < l) (hs : r = 2 * l + 1)
    (ha : n.factorization 2 % 2 = 0)
    (huniq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) : False := by
  have hr := Nat.prime_of_mem_primeFactors hrn
  have hr3 := (safe_mod_three hl hr hs hlbig).2
  have hlo := Nat.odd_iff.mp (hl.eq_two_or_odd'.resolve_left (by omega))
  have hr4 : r % 4 = 3 := by omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have src : ∀ p ∈ n.primeFactors, r ∣ 1 + p ^ n.factorization p →
      p = q ∧ (1 + p ^ n.factorization p).factorization r % 2 = 1 := by
    intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨hp2, he, _⟩ := eligible hr hr4 hp (hmax p hp) (by omega) ha hd
    have hsupp : ∀ t, t.Prime → t ∣ 1 + p ^ n.factorization p → t ≤ r := by
      intro t ht htd
      have hdprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn hp htd
      rcases ht.dvd_mul.mp hdprod with h2 | htn
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
      · exact hmax t (Nat.mem_primeFactors.mpr ⟨ht, htn, hn.2.ne'⟩)
    obtain ⟨k, hstage, hle, hre⟩ := safe_stage hl hr hs hlbig hpp hp2 (hmax p hp)
      (Nat.odd_iff.mpr he) hsupp hd
    have hk : Odd k := by
      apply Nat.odd_iff.mpr
      by_contra hh
      have hke : k = (k/2) * 2 := by omega
      exact hnosquare p l (r ^ (k/2)) hpp (by have := hpp.two_le; omega) hl hlbig
        (by simpa only [← pow_mul, ← hke] using hstage)
    have hp3 := residue_of_odd_stage hr3 (by omega) hk hstage
    have hlin : ¬r ∣ p + 1 := by
      rw [add_comm p 1]
      exact no_linear_source hr hr4
        (Nat.odd_iff.mp (hpp.eq_two_or_odd'.resolve_left hp2)) (hmax p hp) (by omega)
    exact ⟨huniq p hp hp3 he, by
      rw [output_valuation hr hpp hlbig (Nat.odd_iff.mpr he) hle hre hlin hstage]
      exact Nat.odd_iff.mp hk⟩
  have hdprod : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrn) _
  obtain ⟨p, hp, hd⟩ := (hr.prime.dvd_finsetProd_iff _).mp hdprod
  obtain ⟨hpq, heodd⟩ := src p hp hd
  subst q
  have hr2 : ¬r ∣ 2 := by
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hv := congrArg (fun z : ℕ => z.factorization r) hbal
  change (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)).factorization r =
    (2 * n).factorization r at hv
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr2, zero_add] at hv
  rw [Finset.sum_eq_single p] at hv
  · have hro : n.factorization r % 2 = 1 := hv ▸ heodd
    have heq := huniq r hrn hr3 hro
    subst p
    have hre0 : n.factorization r ≠ 0 := by omega
    have hd1 : r ∣ 1 := (Nat.dvd_add_left (dvd_pow_self r hre0)).mp hd
    exact hr.not_dvd_one hd1
  · intro t ht htp
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => htp (src t ht h).1)
  · exact fun h => (h hp).elim

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro hSquare hResidual
  obtain ⟨A, hA⟩ := hResidual
  refine ⟨A, ?_⟩
  intro n hn S hS hcard hfail h3 ha hq
  apply hA n hn S hS hcard hfail h3 ha hq
  obtain ⟨q, _, _, _, _, _, _, huniq⟩ := hq
  intro l hl hlbig hrn
  by_contra! hall
  have ha' : n.factorization 2 % 2 = 0 := by
    rwa [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  exact no_safe_maximum hSquare hn hrn hall hl hlbig rfl ha' huniq

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R3
