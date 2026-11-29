import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! With 5 as the sole repeated odd prime and binary exponent 6q, four factors
of 64^q+1 each force an ordinary prime congruent to 1 modulo 12q. Euler's
criterion excludes prime 4q+1 and restricts prime 12q+1. Explicit successor
chains finish the interval 3449 < q ≤ 4000. The two hypotheses retain the
remaining prime cofactors and the composite cofactors of the parent target.

The balance and supplier lemmas are from the ancestor reductions. The
modulo-three parity argument follows the team's sole-five sieve, and the
modulo-eight obstruction uses its Aurifeuillean factorization. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

-- The seed contains exactly one factor of 5 (q is prime and q > 5).
private theorem valuation_five {q : ℕ} (hq : q.Prime) (lo : 5 < q) :
    5 ∣ 2^(6*q)+1 ∧ ¬25 ∣ 2^(6*q)+1 := by
  have oddq := hq.eq_two_or_odd.resolve_left (by omega)
  have n5 : ¬5 ∣ q := fun d => (by omega : 5 ≠ q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp d)
  have e : (2:ℕ)^(6*q) = (2^20)^((6*q)/20) * 2^((6*q)%20) := by
    rw [←pow_mul, ←pow_add, Nat.div_add_mod]
  have rem : (2^(6*q)+1)%25 = (2^((6*q)%20)+1)%25 := by
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have poss : (6*q)%20 = 2 ∨ (6*q)%20 = 6 ∨ (6*q)%20 = 14 ∨ (6*q)%20 = 18 := by omega
  rcases poss with h|h|h|h <;> rw [h] at rem <;> norm_num at rem <;> omega

-- A divisor exceeding 65 cannot be supported on 5 and 13 to the first power.
private theorem fresh_prime {d : ℕ} (hd : 65 < d) (h5 : ¬25 ∣ d) (h13 : ¬169 ∣ d) :
    ∃ r, r.Prime ∧ r ∣ d ∧ r ≠ 5 ∧ r ≠ 13 := by
  by_contra! habs
  have hd65 : d ∣ 65 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd 65 d).2
    intro r k hr hpow
    by_cases hk : k = 0
    · simp [hk]
    have hrd := (dvd_pow_self r hk).trans hpow
    have cases : r = 5 ∨ r = 13 := or_iff_not_imp_left.mpr (habs r hr hrd)
    have hs : k < 2 := by
      by_contra! h
      have d2 := (pow_dvd_pow r h).trans hpow
      rcases cases with rfl | rfl
      · exact h5 d2
      · exact h13 d2
    have : k = 1 := by omega
    rcases cases with rfl | rfl <;> simp [this]
  exact (by omega : ¬d ≤ 65) (Nat.le_of_dvd (by decide) hd65)

-- With q prime, -64 has order q modulo each fresh prime r.
private theorem seed_order {q r : ℕ} (hq : q.Prime) (lo : 5 < q) (hr : r.Prime)
    (d : r ∣ 2^(6*q)+1) (h5 : r ≠ 5) (h13 : r ≠ 13) :
    4*q ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have nz : (2 : ZMod r) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff (2^(6*q)+1) r).2 d
    push_cast at h
    rw [hz, zero_pow (by positivity : 6*q ≠ 0)] at h
    simp at h
  have hneg : (2 : ZMod r)^(6*q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(6*q)+1) r).2 d
  have hpow : (-64 : ZMod r)^q = 1 := by
    have oddq : Odd q := Nat.odd_iff.mpr ho
    rw [oddq.neg_pow, show (64:ZMod r) = 2^6 by norm_num, ←pow_mul, hneg, neg_neg]
  have hne : (-64 : ZMod r) ≠ 1 := by
    intro h
    have hz : ((65:ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    have dd := (ZMod.natCast_eq_zero_iff 65 r).mp hz
    rcases hr.dvd_mul.mp (show r ∣ 5*13 from dd) with e|e
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp e)
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp e)
  have ord : orderOf (-64 : ZMod r) = q := by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · exact (hne (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hqdiv : q ∣ r-1 := by
    rw [←ord]
    apply ZMod.orderOf_dvd_card_sub_one
    intro hz
    rw [hz, zero_pow hq.ne_zero] at hpow
    exact zero_ne_one hpow
  have hs : ((2:ZMod r)^(3*q))^2 = -1 := by
    rw [←pow_mul, show 3*q*2=6*q by omega]; exact hneg
  have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have r2 : r ≠ 2 := by
    intro h; apply nz; exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).2 (by simp [h])
  have := hr.eq_two_or_odd.resolve_left r2
  exact (Nat.Coprime.pow_left 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ q))).mul_dvd_of_dvd_of_dvd (by omega) hqdiv

-- The four polynomial factors come from splitting both 4^q+1 and its
-- complementary factor in 64^q+1. Writing 2^((q-1)/2) as s+1 avoids subtraction.
private theorem four_factors {q : ℕ} (hq : q.Prime) (lo : 3449 < q) :
    ∃ F : Fin 4 → ℕ, (∀ i, 65 < F i) ∧ (∏ i, F i) = 2^(6*q)+1 ∧
      (q%8=5 → F 1 % 15 = 11) ∧ (q%8=7 → F 0 % 15 = 8) := by
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  let k := q/2
  have hqk : q = k*2+1 := by dsimp [k]; omega
  let s := 2^k-1
  have hv : 2^k = s+1 := by
    have : 0 < (2:ℕ)^k := by positivity
    dsimp [s]; omega
  have big : 65 < s := by
    have hk : 7 ≤ k := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    norm_num at this; omega
  have hp : 2^q = 2*(s+1)^2 := by
    calc
      2^q = 2^(k*2+1) := congrArg (fun e : ℕ => 2^e) hqk
      _ = 2*(s+1)^2 := by rw [pow_succ, pow_mul, hv]; ring
  let F : Fin 4 → ℕ := ![2*s^2+2*s+1, 2*s^2+6*s+5,
    4*s^4+12*s^3+14*s^2+6*s+1, 4*s^4+20*s^3+38*s^2+34*s+13]
  have reduce : (2^k)%15 = (2^(k%4))%15 := by
    have e : (2:ℕ)^k = (2^4)^(k/4)*2^(k%4) := by rw [←pow_mul, ←pow_add, Nat.div_add_mod]
    rw [e, Nat.mul_mod, Nat.pow_mod]; norm_num
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [F] <;> omega
  · rw [mul_comm 6 q, pow_mul, hp]
    simp [F, Fin.prod_univ_succ]; ring
  · intro h
    rw [show k%4=2 by omega] at reduce
    norm_num at reduce
    have hs : s%15=3 := by omega
    change (2*s^2+6*s+5)%15=11
    rw [show s=15*(s/15)+3 by omega]
    ring_nf
    omega
  · intro h
    rw [show k%4=3 by omega] at reduce
    norm_num at reduce
    have hs : s%15=7 := by omega
    change (2*s^2+2*s+1)%15=8
    rw [show s=15*(s/15)+7 by omega]
    ring_nf
    omega

-- In the balance, 3 occurs at most once. The factor of 5 uses up the
-- odd parity of the number of seed factors that are 2 modulo 3.
private theorem seed_mod_three {N : ℕ} (mod3 : N % 3 = 2) (oddN : ¬2 ∣ N)
    (five : 5 ∣ N) (no25 : ¬25 ∣ N)
    (square : ∀ p, p.Prime → p ≠ 2 → p ≠ 5 → ¬p*p ∣ N)
    (unique : ∀ p, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ N → 3 ∣ p+1 →
      ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ N → 3 ∣ r+1 → p=r)
    {r : ℕ} (pr : r.Prime) (rd : r ∣ N) (r5 : r ≠ 5) : r % 3 = 1 := by
  have r2 : r ≠ 2 := by rintro rfl; exact oddN rd
  have nr3 : ¬3 ∣ r := fun h => (by omega : ¬3 ∣ N) (h.trans rd)
  by_contra ne
  have hr : r%3=2 := by omega
  have cop : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five pr).mpr (Ne.symm r5)
  obtain ⟨u, hu⟩ := cop.mul_dvd_of_dvd_of_dvd five rd
  have hu3 : u%3=2 := by
    have h := mod3
    rw [hu, Nat.mul_mod, Nat.mul_mod 5 r, hr] at h
    norm_num at h; omega
  obtain ⟨s, ps, sd, hs⟩ := exists_prime_mod3 u hu3
  have sn : s ∣ N := sd.trans (hu ▸ dvd_mul_left u (5*r))
  have s2 : s ≠ 2 := by rintro rfl; exact oddN sn
  have s5 : s ≠ 5 := by
    rintro rfl; obtain ⟨v, hv⟩ := sd; apply no25; exact ⟨r*v, by rw [hu,hv]; ring⟩
  have eq := unique r pr r2 r5 rd (by omega) s ps s2 s5 sn (by omega)
  subst s
  exact square r pr r2 r5 ((mul_dvd_mul (dvd_refl r) sd).trans ⟨5, by rw [hu]; ring⟩)

private theorem prime_half_power {r : ℕ} (hr : r.Prime) (h8 : r % 8 = 5) :
    r ∣ 2^(r/2)+1 := by
  let : Fact r.Prime := ⟨hr⟩
  have r2 : r ≠ 2 := by omega
  have nz : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have nonsq : ¬ IsSquare (2 : ZMod r) := fun h =>
    (by omega : ¬(r%8=1 ∨ r%8=7)) ((ZMod.exists_sq_eq_two_iff r2).mp h)
  have hn := (ZMod.pow_div_two_eq_neg_one_or_one r nz).resolve_left
    (fun h => nonsq ((ZMod.euler_criterion r nz).mpr h))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hn, neg_add_cancel]

/-- Necessary conditions on any prime cofactor in the sole-repeated-five branch. -/
theorem prime_cofactor_constraints {q n : ℕ} (hq : q.Prime) (lo : 3449 < q)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (ha : padicValNat 2 n = 6*q) :
    (q%8=1 ∨ q%8=3) ∧ (¬ (4*q+1).Prime) ∧
    ((12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1) ∧
    ∃ roots : Fin 4 → ℕ, Function.Injective roots ∧
      ∀ i, (roots i).Prime ∧ roots i ∣ 2^(6*q)+1 ∧ roots i ∣ n ∧ 12*q ∣ roots i-1 := by
  let N := 2^(6*q)+1
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he, ha] at balance
  obtain ⟨_, root, only, disjoint, square, _, _, _⟩ := facts ordinary (hK5 4) balance
  have mem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hd : p ∣ N) : p ∈ P :=
    root p hp h2 (by simpa using h5) hd
  have sqfree (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) : ¬p*p ∣ N :=
    square p hp h2 (by simpa using h5)
  have oddN : ¬2 ∣ N := by
    have h : 2 ∣ 2^(6*q) := dvd_pow_self _ (by omega)
    dsimp [N]; omega
  have mod3 : N % 3 = 2 := by
    change (2^(6*q)+1)%3=2
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  obtain ⟨five, no25⟩ := valuation_five hq (by omega)
  have residue {r : ℕ} (hr : r.Prime) (rd : r ∣ N) (r5 : r ≠ 5) : r%3=1 :=
    seed_mod_three mod3 oddN five no25 sqfree (by
      intro p hp p2 p5 pd p3 s hs s2 s5 sd s3
      exact only 3 Nat.prime_three (by decide) (by decide) p (mem hp p2 p5 pd)
        s (mem hs s2 s5 sd) p3 s3) hr rd r5
  have allRoots {r : ℕ} (hr : r.Prime) (rd : r ∣ N) (r5 : r ≠ 5) (r13 : r ≠ 13) :
      r ∣ n ∧ 12*q ∣ r-1 := by
    have r2 : r ≠ 2 := by rintro rfl; exact oddN rd
    have h3 := residue hr rd r5
    have dc := seed_order hq (by omega) hr rd r5 r13
    have hco : Nat.Coprime 3 (4*q) := Nat.Coprime.mul_right (by decide)
      ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    have d12 := hco.mul_dvd_of_dvd_of_dvd (show 3 ∣ r-1 by omega) dc
    refine ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp (mem hr r2 r5 rd)).1).2, ?_⟩
    simpa only [← Nat.mul_assoc] using d12
  have oddq := hq.eq_two_or_odd.resolve_left (by omega)
  have no4 : ¬(4*q+1).Prime := by
    intro pr
    have d := prime_half_power pr (by omega)
    rw [show (4*q+1)/2=2*q by omega] at d
    have sub : 2^(2*q)+1 ∣ N := by
      change _ ∣ 2^(6*q)+1
      rw [show 6*q=2*q*3 by omega, pow_mul 2 (2*q) 3]
      simpa only [one_pow] using (show Odd 3 by decide).nat_add_dvd_pow_add_pow (2^(2*q)) 1
    have large := (allRoots pr (d.trans sub) (by omega) (by omega)).2
    have := Nat.le_of_dvd (show 0 < 4*q+1-1 by omega) large
    omega
  have d13 : 13 ∣ N := by
    have h := (show Odd q from Nat.odd_iff.mpr oddq).nat_add_dvd_pow_add_pow (2^6) 1
    simp only [one_pow, ←pow_mul] at h
    exact (show 13 ∣ 2^6+1 by decide).trans h
  have cond : (12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1 := by
    intro pr
    have d := prime_half_power pr (by omega)
    rw [show (12*q+1)/2=6*q by omega] at d
    have pm := mem pr (by omega) (by omega) d
    have m13 := mem (by decide : Nat.Prime 13) (by decide) (by decide) d13
    constructor
    · intro bad
      have t := only 7 (by decide) (by decide) (by decide) (12*q+1) pm 13 m13
        (show 7 ∣ 12*q+1+1 by omega) (by decide)
      omega
    · intro bad
      exact disjoint 13 (by decide) (by decide) (by decide) d13 (12*q+1) pm (by omega)
  obtain ⟨F, large, product, mod5, mod7⟩ := four_factors hq lo
  have factor (i : Fin 4) : F i ∣ N := by rw [show N=∏ j, F j from product.symm]; exact Finset.dvd_prod_of_mem F (Finset.mem_univ i)
  have forbidden (i : Fin 4) (h : F i % 3 = 2) (h5 : ¬5 ∣ F i) : False := by
    obtain ⟨r, hr, dr, c⟩ := exists_prime_mod3 (F i) h
    have := residue hr (dr.trans (factor i)) (by rintro rfl; exact h5 dr)
    omega
  have allowed : q%8=1 ∨ q%8=3 := by
    by_contra h
    rcases (show q%8=5 ∨ q%8=7 by omega) with t|t
    · have := mod5 t; exact forbidden 1 (by omega) (by omega)
    · have := mod7 t; exact forbidden 0 (by omega) (by omega)
  refine ⟨allowed, no4, cond, ?_⟩
  have pick (i : Fin 4) := fresh_prime (large i) (fun h => no25 (h.trans (factor i)))
    (fun h => sqfree 13 (by decide) (by decide) (by decide) (h.trans (factor i)))
  choose g prime divides ne5 ne13 using pick
  refine ⟨g, ?_, fun i => ⟨prime i, (divides i).trans (factor i), allRoots (prime i) ((divides i).trans (factor i)) (ne5 i) (ne13 i)⟩⟩
  intro i j same
  by_contra hne
  have pair : F i * F j ∣ N := by
    rw [show N=∏ l, F l from product.symm, ← Finset.prod_pair hne]
    exact Finset.prod_dvd_prod_of_subset _ _ F (Finset.subset_univ _)
  have ne2 : g i ≠ 2 := fun h => oddN (h ▸ (divides i).trans (factor i))
  exact sqfree (g i) (prime i) ne2 (ne5 i)
    ((mul_dvd_mul (divides i) (same ▸ divides j)).trans pair)


set_option maxRecDepth 8192 in
private theorem finite_cover {q : ℕ} (lo : 3449 < q) (hi : q ≤ 4000) (hq : q.Prime)
    (allowed : q%8=1 ∨ q%8=3) (no4 : ¬(4*q+1).Prime)
    (cond : (12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1) :
    q ∈ ([3467, 3491, 3539, 3547, 3593, 3617, 3643, 3659, 3673, 3691, 3697, 3761, 3779, 3803, 3833, 3851, 3881, 3889, 3923, 3929, 3931, 3947] : List ℕ) := by
  let candidates := (List.range' 3450 551).filter fun t =>
    ((t%8 == 1) || (t%8 == 3)) && (List.range' 2 62).all fun k => t%k != 0
  have membership : q ∈ candidates := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa using allowed, List.all_eq_true.mpr ?_⟩
    intro k hk
    have bounds := List.mem_range'_1.mp hk
    have nd : ¬k ∣ q := by
      intro d
      rcases (Nat.dvd_prime hq).mp d with h|h <;> omega
    simpa using (show q%k ≠ 0 by omega)
  have table : candidates = [3457, 3467, 3491, 3499, 3529, 3539, 3547, 3571, 3593, 3617, 3643, 3659, 3673, 3691, 3697, 3739, 3761, 3769, 3779, 3793, 3803, 3833, 3851, 3881, 3889, 3907, 3923, 3929, 3931, 3947] := by decide +kernel
  rw [table] at membership
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · exact ((cond (by norm_num)).1 (by decide)).elim
  · decide
  · decide
  · exact ((cond (by norm_num)).1 (by decide)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
/-- All prime indices in the interval immediately following the parent sieve are impossible. -/
theorem bounded_prime_exclusion {q n : ℕ} (hq : q.Prime) (lo : 3449 < q) (hi : q ≤ 4000)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (ha : padicValNat 2 n = 6*q)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) : False := by
  obtain ⟨allowed, no4, cond, _⟩ := prime_cofactor_constraints hq lo hn core he ha
  have membership := finite_cover lo hi hq allowed no4 cond
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he, ha] at balance
  obtain ⟨child, root, unique, disjoint, _, square, _, _⟩ := facts ordinary (hK5 4) balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  have away {p : ℕ} (h : p ≠ 5) : p ∉ ({5} : Finset ℕ) := by simpa using h
  have blocks : (2:ℕ)^(6*q) = (2^128)^((6*q)/128)*2^((6*q)%128) := by
    rw [←pow_mul, ←pow_add, Nat.div_add_mod]
  have start (p : ℕ) (hp : p.Prime) (large : 5 < p)
      (d : p ∣ (2^128)^((6*q)/128)*2^((6*q)%128)+1) : p ∈ P :=
    root p hp (by omega) (away (by omega)) (blocks ▸ d)
  have step (r : ℕ) (hr : r.Prime) (large : 5 < r) {p : ℕ} (pm : p ∈ P) (d : r ∣ p+1) : r ∈ P :=
    child r hr (by omega) (away (by omega)) p pm d
  have member {r : ℕ} (hr : r.Prime) (large : 5 < r) (d : r ∣ n) : r ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hr,d,hn.2.ne'⟩⟩, away (by omega)⟩
  have collision (r : ℕ) (hr : r.Prime) (large : 5 < r) {p u : ℕ} (pm : p ∈ P) (um : u ∈ P)
      (hne : p ≠ u) (d : r ∣ p+1) (e : r ∣ u+1) : False :=
    hne (unique r hr (by omega) (away (by omega)) p pm u um d e)
  have noSquare (r : ℕ) (hr : r.Prime) (r2 : r ≠ 2) (r5 : r ≠ 5) {p : ℕ} (pm : p ∈ P) (d : r*r ∣ p+1) : False :=
    square r hr r2 (away r5) p pm d
  have oddq : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have d13 : 13 ∣ 2^(6*q)+1 := by
    have h := oddq.nat_add_dvd_pow_add_pow (2^6) 1
    simp only [one_pow, ←pow_mul] at h
    exact (show 13 ∣ 2^6+1 by decide).trans h
  have m13 : 13 ∈ P := member (by norm_num) (by decide) (known 13 (by decide))
  have m157 : 157 ∈ P := member (by norm_num) (by decide) (known 157 (by decide))
  have m313 : 313 ∈ P := member (by norm_num) (by decide) (known 313 (by decide))
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 3467
    have h0 := start 27737 (by norm_num) (by decide) (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h0 (by decide)
  · -- q = 3491
    have h0 := start 69821 (by norm_num) (by decide) (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h0 (by decide)
  · -- q = 3539
    have h0 := start 2491457 (by norm_num) (by decide) (by decide)
    have h1 := step 241 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 11 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3547
    have h0 := start 18955169 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3593
    have h0 := start 71861 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3617
    have h0 := start 2336176897 (by norm_num) (by decide) (by decide)
    have h1 := step 106189859 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 7 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3643
    have h0 := start 4153021 (by norm_num) (by decide) (by decide)
    have h1 := step 857 (by norm_num) (by decide) h0 (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h1 (by decide)
  · -- q = 3659
    have h0 := start 18265729 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3673
    have h0 := start 187469921 (by norm_num) (by decide) (by decide)
    have h1 := step 179 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3691
    have h0 := start 103349 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3697
    have h0 := start 621097 (by norm_num) (by decide) (by decide)
    exact collision 79 (by norm_num) (by decide) h0 m157 (by decide) (by decide) (by decide)
  · -- q = 3761
    have h0 := start 91211773 (by norm_num) (by decide) (by decide)
    have h1 := step 45605887 (by norm_num) (by decide) h0 (by decide)
    have h2 := step 44537 (by norm_num) (by decide) h1 (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h2 (by decide)
  · -- q = 3779
    have h0 := start 166502741 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3803
    have h0 := start 93918889 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3833
    have h0 := start 20360897 (by norm_num) (by decide) (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h0 (by decide)
  · -- q = 3851
    have h0 := start 30809 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3881
    have h0 := start 124193 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3889
    have h0 := start 93337 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3923
    have h0 := start 4315301 (by norm_num) (by decide) (by decide)
    exact collision 157 (by norm_num) (by decide) h0 m313 (by decide) (by decide) (by decide)
  · -- q = 3929
    have h0 := start 47149 (by norm_num) (by decide) (by decide)
    have h1 := step 41 (by norm_num) (by decide) h0 (by decide)
    exact collision 7 (by norm_num) (by decide) h1 m13 (by decide) (by decide) (by decide)
  · -- q = 3931
    have h0 := start 298757 (by norm_num) (by decide) (by decide)
    have h1 := step 17 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3947
    have h0 := start 170368309 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)

/-- Prime cofactor after the explicit exclusions and the four-prime condition. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) →
    q.Prime → 4000 < q → padicValNat 2 n = 6*q →
    (q%8=1 ∨ q%8=3) → ¬(4*q+1).Prime →
    ((12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1) →
    (∃ roots : Fin 4 → ℕ, Function.Injective roots ∧
      ∀ i, (roots i).Prime ∧ roots i ∣ 2^(6*q)+1 ∧ roots i ∣ n ∧ 12*q ∣ roots i-1) →
    padicValNat 2 n ≤ A

/-- Composite cofactor with its least prime factor and complementary factor both large. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 12 = 6 → padicValNat 2 n % 36 ≠ 18 → 3606 ≤ padicValNat 2 n →
    (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q=2 ∨ q=3 ∨ 601 ≤ q) →
    ¬15 ∣ padicValNat 2 n → ¬25 ∣ padicValNat 2 n → ¬27 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 3449 → ¬q ∣ padicValNat 2 n) →
    (∃ u v : ℕ, u.Prime ∧ 3449 < u ∧ u ≤ v ∧ padicValNat 2 n = 6*(u*v)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, primeCase⟩ ⟨B, compositeCase⟩
  refine ⟨max A B, ?_⟩
  intro n hn core he h12 h36 lower known small h15 h25 h27 sieve
  let a := padicValNat 2 n
  let t := a/6
  have ha : padicValNat 2 n = 6*t := by dsimp [t,a]; omega
  have ht : 1 < t := by omega
  have large {r : ℕ} (hr : r.Prime) (d : r ∣ t) : 3449 < r := by
    have da : r ∣ padicValNat 2 n := ha ▸ d.trans (dvd_mul_left t 6)
    rcases small r hr da with rfl|rfl|far
    · omega
    · omega
    · by_contra! near
      exact sieve r hr (by omega) near da
  by_cases prime : t.Prime
  · have lo := large prime (dvd_refl t)
    have cutoff : 4000 < t := by
      by_contra! h
      exact bounded_prime_exclusion prime lo h hn core he ha known
    obtain ⟨mod8, no4, cond, roots⟩ := prime_cofactor_constraints prime lo hn core he ha
    exact (primeCase n t hn core he known prime cutoff ha mod8 no4 cond roots).trans (le_max_left A B)
  · let u := t.minFac
    have pu : u.Prime := Nat.minFac_prime (by omega)
    have du : u ∣ t := Nat.minFac_dvd _
    obtain ⟨v, hv⟩ := du
    have v2 : 2 ≤ v := by
      by_contra! h
      rcases (show v=0 ∨ v=1 by omega) with h|h
      · simp [h] at hv; omega
      · have := hv; rw [h, mul_one] at this; exact prime (this ▸ pu)
    have uv : u ≤ v := Nat.minFac_le_of_dvd v2 (hv ▸ dvd_mul_left v u)
    exact (compositeCase n hn core he h12 h36 lower known small h15 h25 h27 sieve
      ⟨u,v,pu,large pu (Nat.minFac_dvd t),uv,ha.trans (congrArg (6*·) hv)⟩).trans (le_max_right A B)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
