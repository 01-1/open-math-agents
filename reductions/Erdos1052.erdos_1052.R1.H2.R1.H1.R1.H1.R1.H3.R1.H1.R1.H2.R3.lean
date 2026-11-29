import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R3
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def core : ℕ := (1 + 3^764) / 82

private theorem core_eq : core * 82 = 1 + 3^764 := by decide +kernel
private theorem core_big : 2 < core := by decide +kernel

private theorem core_dvd : core ∣ 1 + 3^764 := ⟨82, core_eq.symm⟩

private theorem core_excludes {q : ℕ} (hq : q ∣ core) : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 41 := by
  have no2 : ¬ 2 ∣ core := by decide +kernel
  have no3 : ¬ 3 ∣ core := by decide +kernel
  have no41 : ¬ 41 ∣ core := by decide +kernel
  exact ⟨fun eq => no2 (eq ▸ hq), fun eq => no3 (eq ▸ hq), fun eq => no41 (eq ▸ hq)⟩

set_option maxRecDepth 4000 in
theorem exact_order {q : ℕ} (hp : q.Prime) (hq : q ∣ core) :
    orderOf (3 : ZMod q) = 1528 := by
  obtain ⟨h2,h3,h41⟩ := core_excludes hq
  let _ : Fact q.Prime := ⟨hp⟩
  let _ : Fact (2 < q) := ⟨lt_of_le_of_ne hp.two_le h2.symm⟩
  have hn : (3 : ZMod q)^764 = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr (hq.trans core_dvd)
    push_cast at z
    exact eq_neg_of_add_eq_zero_right z
  have ho : (3 : ZMod q)^1528 = 1 := by
    rw [show (1528 : ℕ) = 764 * 2 by decide, pow_mul, hn]
    norm_num
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ho ?_
  intro p hpp hd
  rw [show (1528 : ℕ) = 2^3 * 191 by decide] at hd
  rcases hpp.dvd_mul.mp hd with hl | hr
  · have eq := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hl)
    subst p
    rw [show (1528 : ℕ)/2 = 764 by decide, hn]
    exact ZMod.neg_one_ne_one
  · have eq := (Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 191)).mp hr
    subst p
    rw [show (1528 : ℕ)/191 = 8 by decide]
    intro bad
    have eq4 : (3 : ZMod q)^764 = (3 : ZMod q)^4 := by
      rw [show (764 : ℕ) = 8 * 95 + 4 by decide, pow_add, pow_mul, bad, one_pow, one_mul]
    have cast : ((82:ℕ):ZMod q) = 0 := by
      have sum := congrArg (fun x : ZMod q => 1 + x) (eq4.symm.trans hn)
      rw [show (82 : ℕ) = 1 + 3^4 by decide, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      exact sum.trans (add_neg_cancel _)
    have h82 := (ZMod.natCast_eq_zero_iff _ _).mp cast
    rw [show (82 : ℕ) = 2 * 41 by decide] at h82
    rcases hp.dvd_mul.mp h82 with ht | hf
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)
    · exact h41 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp hf)

private theorem period_dvd {q : ℕ} (hp : q.Prime) (hq : q ∣ core) : 1528 ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have nz : (3 : ZMod q) ≠ 0 := fun ez =>
    (core_excludes hq).2.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp ez))
  rw [← exact_order hp hq]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

/-- A prime divisor of the seed at exponent 4 times an odd index has a successor
outside the primes 2 and z, whenever the prime base z is 3 modulo 4. -/
theorem successor_of_odd_index {z q m : ℕ} (hz : z.Prime) (hz4 : z % 4 = 3)
    (hp : q.Prime) (h2 : q ≠ 2) (oddIndex : Odd m) (hdiv : q ∣ 1 + z^(4*m)) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ z ∧ s ∣ q+1 := by
  have ht : 2 < q := lt_of_le_of_ne hp.two_le h2.symm
  let _ : Fact q.Prime := ⟨hp⟩
  let _ : Fact (2 < q) := ⟨ht⟩
  let _ : Fact z.Prime := ⟨hz⟩
  have hz2 : z ≠ 2 := by omega
  have hzodd : Odd z := Nat.odd_iff.mpr (by omega)
  let w := (z : ZMod q)^m
  have minus : w^4 = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at zero
    rw [show 4*m = m*4 by omega, pow_mul] at zero
    exact eq_neg_of_add_eq_zero_right zero
  have one : w^8 = 1 := by
    rw [show (8:ℕ) = 4*2 by decide, pow_mul, minus]
    norm_num
  have ord : orderOf w = 8 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) one ?_
    intro r hr dr
    rw [show (8:ℕ) = 2^3 by decide] at dr
    have hr2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow dr)
    subst r
    rw [show (8:ℕ)/2 = 4 by decide, minus]
    exact ZMod.neg_one_ne_one
  have nonzero : w ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (8:ℕ) ≠ 0)] at one
    exact zero_ne_one one
  have card : 8 ∣ q - 1 := by
    rw [← ord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)
  obtain ⟨k,hk⟩ := card
  have mod8 : q % 8 = 1 := by omega
  have mod4 : q % 4 = 1 := by omega
  by_contra! smooth
  obtain ⟨a,b,hab⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q+1) (z := z) (by omega)
    (fun s hs hs2 hd => by by_contra hh; exact smooth s hs hs2 hh hd)
  have ha : a = 1 := by
    have lower : a ≠ 0 := by
      intro zero
      rw [zero, pow_zero, one_mul] at hab
      have odd : Odd (z^b) := hzodd.pow
      have := Nat.odd_iff.mp odd
      omega
    by_contra upper
    have d4 : 4 ∣ q+1 := by
      rw [hab]
      exact (show (4:ℕ) = 2^2 by decide) ▸ (pow_dvd_pow 2 (by omega : 2 ≤ a)).mul_right _
    omega
  rw [ha, pow_one] at hab
  have hb : b ≠ 0 := by
    intro zero
    rw [zero, pow_zero, mul_one] at hab
    omega
  have dz : z ∣ q+1 := by
    rw [hab]
    exact (dvd_pow_self z hb).mul_left _
  have even : Even b := by
    by_contra h
    have odd : Odd b := Nat.not_even_iff_odd.mp h
    have modpow : z^b % 4 = 3 := by
      have hzcast : (z : ZMod 4) = ((3:ℕ) : ZMod 4) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hz4
      have hbase : ((3:ℕ) : ZMod 4) = -1 := by decide
      have cast : ((z^b : ℕ) : ZMod 4) = ((3:ℕ) : ZMod 4) := by
        rw [Nat.cast_pow, hzcast, hbase, odd.neg_one_pow]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp cast
    omega
  obtain ⟨l,hl⟩ := even
  have square : (z : ZMod 8)^2 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    rw [Nat.pow_mod]
    have cases : z % 8 = 3 ∨ z % 8 = 7 := by omega
    rcases cases with hcase | hcase <;> rw [hcase] <;> decide
  have modpow : z^b % 8 = 1 := by
    have cast : ((z^b : ℕ) : ZMod 8) = ((1:ℕ) : ZMod 8) := by
      rw [Nat.cast_pow, hl, ← two_mul, pow_mul, square, one_pow]
      simp
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp cast
  have q16 : q % 16 = 1 := by omega
  have half : q / 2 = 8 * (k/2) := by omega
  have recip := legendreSym.quadratic_reciprocity_one_mod_four (p := q) (q := z) mod4 hz2
  obtain ⟨j,hj⟩ := dz
  have hj' : (q:ℤ) + 1 = (z:ℤ) * (j:ℤ) := by exact_mod_cast hj
  have eq : (q:ℤ) = -1 + (z:ℤ)*(j:ℤ) := by omega
  have zsym : legendreSym z (q : ℤ) = -1 := calc
    legendreSym z (q : ℤ) = legendreSym z ((q : ℤ) % (z : ℤ)) := legendreSym.mod z _
    _ = legendreSym z ((-1 : ℤ) % (z : ℤ)) := by rw [eq, Int.add_mul_emod_self_left]
    _ = legendreSym z (-1) := (legendreSym.mod z (-1)).symm
    _ = -1 := (legendreSym.eq_neg_one_iff z).mpr
      (fun h => ZMod.exists_sq_eq_neg_one_iff.mp (by simpa using h) hz4)
  have neg : legendreSym q (z : ℤ) = -1 := recip.symm.trans zsym
  have euler := legendreSym.eq_pow q (z:ℤ)
  rw [neg] at euler
  have hpower : w^(q/2) = 1 := by rw [half, pow_mul, one, one_pow]
  change ((z : ZMod q)^m)^(q/2) = 1 at hpower
  rw [← pow_mul, mul_comm m (q/2), pow_mul] at hpower
  push_cast at euler
  rw [← euler, oddIndex.neg_one_pow] at hpower
  exact ZMod.neg_one_ne_one hpower

set_option maxRecDepth 4000 in
theorem successor_prime {q : ℕ} (hp : q.Prime) (hq : q ∣ core) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ∣ q+1 :=
  successor_of_odd_index (m := 191) Nat.prime_three (by decide) hp (core_excludes hq).1 (by decide)
    (hq.trans core_dvd)

private def modSquare (m x : ℕ) : ℕ := x*x % m

private theorem modSquare_pow {m a b : ℕ} (h : a = b % m) :
    modSquare m a = b^2 % m := by
  rw [modSquare, h, ← Nat.mul_mod, pow_two]

private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e =>
    let x := modPower m f a (e/16)
    modSquare m (modSquare m (modSquare m (modSquare m x))) * a^(e%16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e<16^f → modPower m f a e = a^e%m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f+1, a, e, h => by
    have hlt : e/16<16^f := by rw [pow_succ] at h; omega
    unfold modPower
    dsimp only
    let b := a^(e/16)
    have h16 : modSquare m (modSquare m (modSquare m (modSquare m
        (modPower m f a (e/16))))) = b^16%m := by
      rw [show (b^16 : ℕ) = (((b^2)^2)^2)^2 by ring]
      exact modSquare_pow (modSquare_pow (modSquare_pow (modSquare_pow (modPower_eq m f a (e/16) hlt))))
    rw [h16, Nat.mod_mul_mod]
    dsimp [b]
    rw [← pow_mul, ← pow_add, Nat.mul_comm (e/16) 16, Nat.div_add_mod]

-- Lucas's criterion uses the same modular power routine as the divisor checks.
private theorem composite_of_residue {m f : ℕ} (hm : 2 < m) (size : m-1<16^f)
    (residue : modPower m f 2 (m-1)≠1) : ¬ m.Prime := by
  intro hp
  let _ : Fact m.Prime := ⟨hp⟩
  have nz : (2:ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm)
      ((ZMod.natCast_eq_zero_iff 2 m).mp h)
  have one := ZMod.pow_card_sub_one_eq_one nz
  have cast : (((2:ℕ)^(m-1):ℕ):ZMod m) = ((1:ℕ):ZMod m) := by
    push_cast
    exact one
  apply residue
  rw [modPower_eq _ _ _ _ size]
  simpa only [Nat.mod_eq_of_lt (by omega : 1 < m)] using
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp cast

private theorem many_factors {c : ℕ} (hc : 2 ≤ c) (composite : ¬ c.Prime)
    (free : Squarefree c) : c.primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hc).mp
  intro power
  obtain ⟨q, k, hq, hk, eq⟩ := (isPrimePow_nat_iff c).mp power
  by_cases h : k = 1
  · exact composite (by simpa [← eq, h] using hq)
  · apply Nat.squarefree_iff_prime_squarefree.mp free q hq
    rw [← eq, ← pow_two]
    exact pow_dvd_pow q (by omega)

set_option maxRecDepth 18000 in
private theorem core_composite : ¬ core.Prime := by
  exact composite_of_residue (f := 302) core_big (by decide +kernel) (by decide +kernel)

-- uses note #376371
set_option maxRecDepth 18000 in
private theorem small_root_checks :
    (List.range 655).all (fun k =>
      if k = 0 then true else
        (modPower (1528*k+1) 3 3 764 + 1) % (1528*k+1) != 0) = true := by
  decide +kernel

set_option maxRecDepth 5000 in
/-- The checked small-root sieve leaves both roots above one million. -/
theorem root_large {q : ℕ} (hp : q.Prime) (hq : q ∣ core) : 1000000 < q := by
  obtain ⟨k,hk⟩ := period_dvd hp hq
  have hq2 := hp.two_le
  have hqk : q = 1528*k+1 := by omega
  have hk0 : k ≠ 0 := by omega
  by_contra! small
  have hk655 : k ∈ List.range 655 := List.mem_range.mpr (by omega)
  have check := List.all_eq_true.mp small_root_checks k hk655
  simp only [if_neg hk0, bne_iff_ne] at check
  have hb := modPower_eq (1528*k+1) 3 3 764 (by decide)
  rw [hb, Nat.mod_add_mod, ← hqk, Nat.add_comm] at check
  exact check (Nat.mod_eq_zero_of_dvd (hq.trans core_dvd))

/-- The values form two disjoint successor chains, besides the seed 41 and its successor 7. -/
private def support (n : ℕ) : Prop :=
  ∃ q r s t : ℕ, [7,41,q,r,s,t].Nodup ∧
    (∀ p ∈ [7,41,q,r,s,t], p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n) ∧
    q ∣ core ∧ r ∣ core ∧ 1000000 < q ∧ 1000000 < r ∧ 1528 ∣ q-1 ∧ 1528 ∣ r-1 ∧
    q % (191^2) ≠ 1 ∧ s ∣ q+1 ∧ t ∣ r+1 ∧
    (∀ p : ℕ, p.Prime → p ∣ core → ¬ p ∣ 2^(padicValNat 2 n)+1)

/-- The multiplicative balance gives a squarefree core. Its prime divisors have order
1528 for base 3. If q + 1 were 2 times a power of 3, quadratic reciprocity would
make 3 a nonsquare, while the order calculation would make it a square. -/
theorem forced_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764) : support n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hn3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun e =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr e⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hn3, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3pf (by decide : 3 ≠ 2) hs
  rw [he] at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + 3^764) * ∏ p ∈ P, (p+1) =
    2 ^ (n.factorization 2 + 1) * 3^764 * ∏ p ∈ P, p at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^764 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨close, _, unique, _, _, _, seed, seed_disjoint⟩ := facts hP hK E
  have no3 {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) :=
    fun hm => hc (Finset.mem_singleton.mp hm)
  have free : Squarefree core := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro c hc sq
    have dvd : c ∣ core := (dvd_mul_right c c).trans sq
    obtain ⟨c2,c3,_⟩ := core_excludes dvd
    exact S_sq hP hK E hc c2 (no3 c3) (((sq.trans core_dvd).mul_left _).mul_right _)
  have no_binary (c : ℕ) (hc : c.Prime) (hd : c ∣ core) :
      ¬ c ∣ 2^(padicValNat 2 n)+1 := by
    rw [← Nat.factorization_def n Nat.prime_two]
    intro hb
    obtain ⟨c2,c3,_⟩ := core_excludes hd
    exact S_sq hP hK E hc c2 (no3 c3) ((mul_dvd_mul hb (hd.trans core_dvd)).mul_right _)
  have special : ∃ q ∈ core.primeFactors, q % 191^2 ≠ 1 := by
    by_contra! all
    have eq : core ≡ 1 [MOD (191^2)] := by
      rw [← Nat.prod_primeFactors_of_squarefree free]
      exact Nat.ModEq.prod_one (fun q hq => by
        change q % 191^2 = 1 % 191^2
        rw [Nat.mod_eq_of_lt (by decide : 1 < 191^2), all q hq])
    exact (by decide +kernel : ¬ core ≡ 1 [MOD (191^2)]) eq
  obtain ⟨q, hq, qspecial⟩ := special
  obtain ⟨r, hr, rq⟩ := (many_factors (Nat.le_of_lt core_big) core_composite free).exists_ne q
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨q2,q3,q41⟩ := core_excludes qd
  obtain ⟨r2,r3,r41⟩ := core_excludes rd
  obtain ⟨s,sp,s2,s3,sd⟩ := successor_prime qp qd
  obtain ⟨t,tp,t2,t3,td⟩ := successor_prime rp rd
  have u41 : 41 ∣ 1 + 3^764 := by decide +kernel
  have m41 : 41 ∈ P := seed 41 (by decide) (by decide) (no3 (by decide)) u41
  have u7 : 7 ∣ 41+1 := by decide
  have m7 : 7 ∈ P := close 7 (by decide) (by decide) (no3 (by decide)) 41 m41 u7
  have uq := qd.trans core_dvd
  have ur := rd.trans core_dvd
  have mq : q ∈ P := seed q qp q2 (no3 q3) uq
  have mr : r ∈ P := seed r rp r2 (no3 r3) ur
  have ms : s ∈ P := close s sp s2 (no3 s3) q mq sd
  have mt : t ∈ P := close t tp t2 (no3 t3) r mr td
  have qperiod := period_dvd qp qd
  have rperiod := period_dvd rp rd
  have qbig : 41 < q := by
    have := Nat.le_of_dvd (by have := qp.two_le; omega : 0 < q-1) qperiod
    omega
  have rbig : 41 < r := by
    have := Nat.le_of_dvd (by have := rp.two_le; omega : 0 < r-1) rperiod
    omega
  have dst : s ≠ t := fun eq => rq.symm (unique s sp s2 (no3 s3) q mq r mr sd (eq ▸ td))
  have ds41 : s ≠ 41 := fun eq =>
    seed_disjoint 41 (by decide) (by decide) (no3 (by decide)) u41 q mq (eq ▸ sd)
  have dt41 : t ≠ 41 := fun eq =>
    seed_disjoint 41 (by decide) (by decide) (no3 (by decide)) u41 r mr (eq ▸ td)
  have ds7 : s ≠ 7 := fun eq =>
    q41 (unique 7 (by decide) (by decide) (no3 (by decide)) q mq 41 m41 (eq ▸ sd) u7)
  have dt7 : t ≠ 7 := fun eq =>
    r41 (unique 7 (by decide) (by decide) (no3 (by decide)) r mr 41 m41 (eq ▸ td) u7)
  have dsq : s ≠ q := fun eq => seed_disjoint q qp q2 (no3 q3) uq q mq (eq ▸ sd)
  have dsr : s ≠ r := fun eq => seed_disjoint r rp r2 (no3 r3) ur q mq (eq ▸ sd)
  have dtq : t ≠ q := fun eq => seed_disjoint q qp q2 (no3 q3) uq r mr (eq ▸ td)
  have dtr : t ≠ r := fun eq => seed_disjoint r rp r2 (no3 r3) ur r mr (eq ▸ td)
  refine ⟨q,r,s,t,?_,?_,qd,rd,root_large qp qd,root_large rp rd,qperiod,rperiod,qspecial,sd,td,no_binary⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    push Not
    exact ⟨⟨by decide, by omega, by omega, Ne.symm ds7, Ne.symm dt7⟩,
      ⟨by omega, by omega, Ne.symm ds41, Ne.symm dt41⟩,
      ⟨Ne.symm rq, Ne.symm dsq, Ne.symm dtq⟩, ⟨Ne.symm dsr, Ne.symm dtr⟩, dst, trivial⟩
  · intro p hm
    have mem : p ∈ P := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    obtain ⟨hf,hnot⟩ := Finset.mem_filter.mp mem
    exact ⟨(hP p mem).1, (hP p mem).2, Finset.notMem_singleton.mp hnot,
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hf)⟩

/-- The exponent 577 branch, also covered by the explicit chain in the second reduction. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 577 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

/-- The exponent 764 branch with two disjoint chains forced by the large cofactor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    12 ≤ padicValNat 2 n → support n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max (max A B) 11, ?_⟩
  intro n h hs he sieve
  rcases he with he | he
  · have bound := hA n h hs he sieve
    omega
  · by_cases hm : 12 ≤ padicValNat 2 n
    · have bound := hB n h hs he sieve hm (forced_support h hs he)
      omega
    · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R3
