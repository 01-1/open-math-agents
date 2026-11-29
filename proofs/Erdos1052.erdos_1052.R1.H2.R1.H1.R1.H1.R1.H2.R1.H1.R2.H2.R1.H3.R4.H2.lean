import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4

/-!
For a unitary perfect number with binary exponent an odd multiple of 128,
the two factors of the seventh Fermat number force repeated odd primes in
disjoint finite sets. The argument uses the unitary divisor sum at each
prime power and does not require a prescribed exponent at 3.
-/

namespace OMA.SeventhFermatLayer

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem binary_power {M : Type*} [Monoid M] (k : ℕ) (x : M) :
    npowBinRec k x = x ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Lucas certificates evaluated by binary powering in the residue ring. -/
private theorem lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1)
    (hfull : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ fs, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) (by simpa only [binary_power] using hfull)
  intro q hq hdiv
  rw [hprod] at hdiv
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqx)
  simpa only [heq, binary_power] using hproper f hf

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_certificate 18533742247 6 [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_certificate 116503103764643 2 [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact prime_18533742247 | norm_num

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_certificate 59649589127497217 3 [(2, 9), (116503103764643, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    first | exact prime_116503103764643 | norm_num

private theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas_certificate 6939437 2 [(2, 2), (7, 1), (139, 1), (1783, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas_certificate 55515497 3 [(2, 3), (6939437, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    first | exact prime_6939437 | norm_num

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas_certificate 733803839347 2 [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact prime_55515497 | norm_num

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas_certificate 5704689200685129054721 21 [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_733803839347 | norm_num

private theorem prime_324942424281449593 : Nat.Prime 324942424281449593 := by
  apply lucas_certificate 324942424281449593 5 [(2, 3), (3, 1), (17, 1), (509, 1), (1677019, 1), (933019, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem prime_407477800048937789623 : Nat.Prime 407477800048937789623 := by
  apply lucas_certificate 407477800048937789623 3 [(2, 1), (3, 1), (11, 1), (19, 1), (324942424281449593, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_324942424281449593 | norm_num

private abbrev component (n p : ℕ) := 1 + p ^ n.factorization p

private theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : component n p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)

private theorem simple_component {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : component n p = p + 1 := by
  have lower := (hp.dvd_iff_one_le_factorization hn).mp hd
  have upper := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  have he : n.factorization p = 1 := by omega
  simp [component, he, Nat.add_comm]

private theorem successor_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n)
    (hodd : d.Coprime 2) (hdiv : d ∣ p + 1) : d ∣ n := by
  apply hodd.dvd_of_dvd_mul_left
  exact hdiv.trans (simple_component hn.2.ne' hp hd hs ▸ component_dvd hn hp hd)

private theorem pair_dvd {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hr : r.Prime) (hpn : p ∣ n) (hrn : r ∣ n) (hne : p ≠ r) :
    component n p * component n r ∣ 2 * n := by
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ (component n) hsub
  rwa [Finset.prod_pair hne, prod_eq_two_mul hn] at h

private theorem fermat_dvd {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) (hodd : d.Coprime 2)
    (hd : d ∣ 2 ^ 128 + 1) : d ∣ n := by
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have hfermat : 2 ^ 128 + 1 ∣ component n 2 := by
    simpa only [component, Nat.factorization_def _ Nat.prime_two, Nat.add_comm 1] using
      two_pow_add_one_dvd_of_odd_mul (d := 128) ha
  exact hodd.dvd_of_dvd_mul_left (hd.trans (hfermat.trans (component_dvd hn Nat.prime_two htwo)))

private abbrev leftPrimes : List ℕ := [59649589127497217, 733, 367, 23, 3]
private abbrev rightPrimes : List ℕ := [5704689200685129054721, 407477800048937789623, 71699, 5]

/-- The smaller Fermat factor and 23 supply independent factors of 3. -/
private theorem left_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) : ∃ p ∈ leftPrimes, p ^ 2 ∣ n := by
  by_contra! hs
  have hp : 59649589127497217 ∣ n := fermat_dvd hn ha (by decide) (by decide)
  have h733 : 733 ∣ n :=
    successor_dvd hn prime_59649589127497217 hp (hs _ (by decide)) (by decide) (by decide)
  have h367 : 367 ∣ n :=
    successor_dvd hn (by norm_num : Nat.Prime 733) h733 (hs _ (by decide)) (by decide) (by decide)
  have h23 : 23 ∣ n :=
    successor_dvd hn (by norm_num : Nat.Prime 367) h367 (hs _ (by decide)) (by decide) (by decide)
  have both := pair_dvd hn prime_59649589127497217 (by decide : Nat.Prime 23) hp h23 (by decide)
  rw [simple_component hn.2.ne' prime_59649589127497217 hp (hs _ (by decide)),
      simple_component hn.2.ne' (by decide) h23 (hs _ (by decide))] at both
  apply hs 3 (by decide)
  exact (show (3 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left
    ((show 3 ^ 2 ∣ (59649589127497217 + 1) * (23 + 1) by decide).trans both)

/-- The larger Fermat factor leads to 71699, whose successor is divisible by 25. -/
private theorem right_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) : ∃ p ∈ rightPrimes, p ^ 2 ∣ n := by
  by_contra! hs
  have hq : 5704689200685129054721 ∣ n := fermat_dvd hn ha (by decide) (by decide)
  have hr : 407477800048937789623 ∣ n :=
    successor_dvd hn prime_5704689200685129054721 hq (hs _ (by decide)) (by decide) (by decide)
  have h71699 : 71699 ∣ n :=
    successor_dvd hn prime_407477800048937789623 hr (hs _ (by decide)) (by decide) (by decide)
  exact hs 5 (by decide)
    (successor_dvd hn (by norm_num : Nat.Prime 71699) h71699 (hs _ (by decide))
      (by decide) (by decide))

/-- Every unitary perfect number whose binary exponent is an odd multiple of
128 has at least two distinct odd prime divisors of multiplicity at least two. -/
theorem two_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) :
    ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ∧ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ∧ p ≠ q := by
  obtain ⟨p, hp, hp2⟩ := left_square hn ha
  obtain ⟨q, hq, hq2⟩ := right_square hn ha
  have left : ∀ t ∈ leftPrimes, Nat.Prime t ∧ t ≠ 2 := by
    intro t ht
    simp only [leftPrimes, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
      first | exact prime_59649589127497217 | norm_num
  have right : ∀ t ∈ rightPrimes, Nat.Prime t ∧ t ≠ 2 := by
    intro t ht
    simp only [rightPrimes, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> constructor <;>
      first | exact prime_5704689200685129054721 | exact prime_407477800048937789623 | norm_num
  have separate : ∀ t ∈ leftPrimes, t ∉ rightPrimes := by decide
  exact ⟨p, q, (left p hp).1, (left p hp).2, hp2, (right q hq).1,
    (right q hq).2, hq2, fun e => separate _ hp (e ▸ hq)⟩

end OMA.SeventhFermatLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4.H2 := by
  refine ⟨0, ?_⟩
  intro n hn repeated _ _ _ _ _ _ _ _ ha
  have h128 : padicValNat 2 n % 256 = 128 := by omega
  obtain ⟨p, q, hp, hpo, hp2, hq, hqo, hq2, hpq⟩ :=
    OMA.SeventhFermatLayer.two_repeated_odd_primes hn h128
  exact (hpq (((repeated p).mp ⟨hp, hpo, hp2⟩).trans
    ((repeated q).mp ⟨hq, hqo, hq2⟩).symm)).elim
