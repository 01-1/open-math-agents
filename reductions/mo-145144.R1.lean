import OMAStatements.S_mo_145144

/-!
# Prime-power cofactors and odd primitive pseudoperfect numbers

A counterexample must fail the divisor-sum bound after removing any full prime power.
The odd case needs at least four distinct primes: abundancy bounds force a three-prime
candidate to have smallest prime 3 with exponent at least 2 and largest prime at most 13.
In that range its number of divisors grows fast enough to give the strict bound.

Credit: @baenregod. The supporting lemmas in OMA.Semiperfect are by @willperacchio,
from desk notes 511536 and 511546 on mo-145144. They establish the practical-number
case and the prime bound used in the cofactor argument.
-/
namespace OMA.Semiperfect

/-- Divisor-subset sums give a strict upper bound whenever they cover all
values up to the sum of the divisors. This applies to practical numbers. -/
theorem sigma_lt_pow_of_divisor_sums {n : ℕ}
    (h : ∀ k ≤ ArithmeticFunction.sigma 1 n, ∃ S ⊆ n.divisors, S.sum id = k) :
    ArithmeticFunction.sigma 1 n < 2 ^ n.divisors.card := by
  let sums := n.divisors.powerset.image (fun S => S.sum id)
  have cover : Finset.range (ArithmeticFunction.sigma 1 n + 1) ⊆ sums := by
    intro k hk
    obtain ⟨S, hS, hsum⟩ := h k (by simpa using hk)
    exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, hsum⟩
  have card_le := (Finset.card_le_card cover).trans (Finset.card_image_le (s := n.divisors.powerset))
  simpa only [Finset.card_range, Finset.card_powerset, Nat.succ_le_iff] using card_le

/-- If every value up to the largest weight occurs, the sums cover the entire interval. -/
theorem complete_divisor_sums (s : Finset ℕ) :
    (∀ k : ℕ, (∃ a ∈ s, k ≤ a) → ∃ u ⊆ s, u.sum id = k) →
    ∀ k ≤ s.sum id, ∃ u ⊆ s, u.sum id = k := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro _ k hk
    have : k = 0 := by simpa using hk
    exact ⟨∅, Finset.Subset.rfl, by simp [this]⟩
  | insert a s hmax ih =>
    intro h k hk
    have ha : a ∉ s := fun hs => (lt_irrefl a) (hmax a hs)
    have hsmall (m : ℕ) (hm : m < a) : ∃ u ⊆ s, u.sum id = m := by
      obtain ⟨u, hu, hsum⟩ := h m ⟨a, Finset.mem_insert_self a s, hm.le⟩
      refine ⟨u, ?_, hsum⟩
      intro b hb
      rcases Finset.mem_insert.mp (hu hb) with rfl | hbs
      · have hab : b ≤ u.sum id := Finset.single_le_sum (fun x _ => Nat.zero_le (id x)) hb
        omega
      · exact hbs
    have hsums := ih fun m ⟨b, hb, hmb⟩ => hsmall m (hmb.trans_lt (hmax b hb))
    have hgap : a ≤ s.sum id + 1 := by
      by_contra! hg
      obtain ⟨u, hu, hsum⟩ := hsmall (s.sum id + 1) hg
      have hle : u.sum id ≤ s.sum id := Finset.sum_le_sum_of_subset hu
      omega
    change k ≤ (insert a s).sum id at hk
    have hins : (insert a s).sum id = a + s.sum id := Finset.sum_insert ha
    rw [hins] at hk
    by_cases hks : k ≤ s.sum id
    · obtain ⟨u, hu, hsum⟩ := hsums k hks
      exact ⟨u, hu.trans (Finset.subset_insert a s), hsum⟩
    · obtain ⟨u, hu, hsum⟩ := hsums (k - a) (by omega)
      refine ⟨insert a u, Finset.insert_subset_insert a hu, ?_⟩
      rw [Finset.sum_insert (fun ham => ha (hu ham)), hsum]
      change a + (k - a) = k
      omega

/-- Every practical number satisfies the proposed upper bound. -/
theorem sigma_lt_pow_of_practical {n : ℕ}
    (h : ∀ k ≤ n, ∃ U ⊆ n.divisors, U.sum id = k) :
    ArithmeticFunction.sigma 1 n < 2 ^ n.divisors.card := by
  apply sigma_lt_pow_of_divisor_sums
  rw [ArithmeticFunction.sigma_one_apply]
  exact complete_divisor_sums n.divisors fun k ⟨a, ha, hk⟩ =>
    h k (hk.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2)
      (Nat.mem_divisors.mp ha).1))

end OMA.Semiperfect

namespace OMA.Semiperfect

open OMA.S_mo_145144

/-- Each divisor must be funded by the proper divisors outside its multiples. -/
theorem le_sum_nonmultiples {n d : ℕ} (hn : PrimitivePseudoperfect n)
    (hd : 1 < d) (hdn : d ∣ n) :
    d ≤ ∑ a ∈ n.properDivisors.filter (fun a => ¬ d ∣ a), a := by
  obtain ⟨⟨hnpos, S, hS, hsum⟩, hprimitive⟩ := hn
  let T := S.filter (fun a => ¬ d ∣ a)
  let D := S.filter (fun a => d ∣ a)
  have hD : d ∣ D.sum id := Finset.dvd_sum fun a ha => (Finset.mem_filter.mp ha).2
  have hsplit : D.sum id + T.sum id = n :=
    (Finset.sum_filter_add_sum_filter_not S (fun a => d ∣ a) id).trans hsum
  have hT : d ∣ T.sum id := by
    rw [show T.sum id = n - D.sum id by omega]
    exact Nat.dvd_sub hdn hD
  by_contra! hsmall
  have hb : T.sum id < d := (Finset.sum_le_sum_of_subset (fun a ha => by
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)).trans_lt hsmall
  have hz : T.sum id = 0 := Nat.eq_zero_of_dvd_of_lt hT hb
  have allDiv : ∀ a ∈ S, d ∣ a := by
    intro a ha
    by_contra hda
    have hat : a ∈ T := Finset.mem_filter.mpr ⟨ha, hda⟩
    have hal : a ≤ T.sum id := Finset.single_le_sum (fun b _ => Nat.zero_le (id b)) hat
    have hap : 0 < a := Nat.pos_of_mem_divisors (Nat.properDivisors_subset_divisors (hS ha))
    omega
  let Q := S.image (fun a => a / d)
  have hnp : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdn) (by omega)
  have hnd : n / d ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hdn, Nat.div_lt_self hnpos hd⟩
  apply hprimitive _ hnd
  refine ⟨hnp, Q, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨han, hal⟩ := Nat.mem_properDivisors.mp (hS ha)
    have had := allDiv a ha
    have hdvd : a / d ∣ n / d := by
      obtain ⟨c, hc⟩ := han
      refine ⟨c, ?_⟩
      rw [hc, Nat.mul_comm a c, Nat.mul_div_assoc c had, Nat.mul_comm]
    refine Nat.mem_properDivisors.mpr ⟨hdvd, ?_⟩
    have haeq := Nat.div_mul_cancel had
    have hneq := Nat.div_mul_cancel hdn
    exact lt_of_mul_lt_mul_right (show a / d * d < n / d * d by simpa only [haeq, hneq]) (Nat.zero_le d)
  · rw [Finset.sum_image]
    · change (∑ a ∈ S, a / d) = n / d
      exact (Nat.sum_div (s := S) (f := id) allDiv).symm.trans (congrArg (fun v => v / d) hsum)
    · intro a ha b hb hab
      apply_fun (fun x => x * d) at hab
      simpa only [Nat.div_mul_cancel (allDiv a ha), Nat.div_mul_cancel (allDiv b hb)] using hab

/-- Removing a prime power leaves a cofactor with divisor sum at least the prime. -/
theorem prime_le_sigma_of_primitive {m p e : ℕ} (hm : 0 < m) (hp : p.Prime) (he : 0 < e)
    (hn : PrimitivePseudoperfect (m * p ^ e)) : p ≤ ArithmeticFunction.sigma 1 m := by
  have hd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) m
  apply (le_sum_nonmultiples hn hp.one_lt hd).trans
  rw [ArithmeticFunction.sigma_one_apply]
  apply Finset.sum_le_sum_of_subset
  intro a ha
  obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
  have han := (Nat.mem_properDivisors.mp ha).1
  have hc := (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right e
  exact Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_right han, hm.ne'⟩

end OMA.Semiperfect

namespace OMA.PrimitiveCofactor
open OMA.S_mo_145144 Finset ArithmeticFunction Nat


lemma g_step (p e : ℕ) : (∑ j ∈ Finset.range ((e+1)+1), p^j) = (∑ j ∈ Finset.range (e+1), p^j) + p^(e+1) := by
  exact Finset.sum_range_succ _ _
lemma g_step_mul (p e : ℕ) : (∑ j ∈ Finset.range ((e+1)+1), p^j) = p*(∑ j ∈ Finset.range (e+1), p^j)+1 := by
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum]
lemma g_pos (p e : ℕ) : 0 < (∑ j ∈ Finset.range (e+1), p^j) := by
  induction e with
  | zero => simp
  | succ e ih => rw [g_step]; omega

lemma g_growth (p e : ℕ) : (∑ j ∈ Finset.range ((e+1)+1), p^j) ≤ (p+1)*(∑ j ∈ Finset.range (e+1), p^j) := by
  rw [g_step_mul, Nat.add_mul, one_mul]
  have := g_pos p e
  omega

lemma g_steps (p b k t : ℕ) (h : p+1 ≤ t) :
    (∑ j ∈ Finset.range ((b+k)+1), p^j) ≤ (∑ j ∈ Finset.range (b+1), p^j) * t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (∑ j ∈ Finset.range ((b+k+1)+1), p^j) ≤ (p+1)*(∑ j ∈ Finset.range ((b+k)+1), p^j) := g_growth _ _
      _ ≤ t*((∑ j ∈ Finset.range (b+1), p^j)*t^k) := Nat.mul_le_mul h ih
      _ = _ := by ring

/-- Removing a full prime-power factor from any counterexample leaves a cofactor
that also violates the strict numerical divisor bound. -/
theorem good_cofactor {m p e : ℕ} (hm : 0 < m) (hp : p.Prime) (he : 0 < e)
    (hc : m.Coprime p) (hn : PrimitivePseudoperfect (m*p^e))
    (h : sigma 1 m < 2^m.divisors.card) :
    sigma 1 (m*p^e) < 2^(m*p^e).divisors.card := by
  have primeBound := OMA.Semiperfect.prime_le_sigma_of_primitive hm hp he hn
  let t := 2^m.divisors.card
  have ht : 0 < t := by dsimp [t]; positivity
  have g := g_steps p 0 e t (by dsimp [t]; omega)
  simp at g
  have card : (m*p^e).divisors.card = m.divisors.card * (e+1) := by
    rw [← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e), sigma_zero_apply_prime_pow hp, sigma_zero_apply]
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e), sigma_one_apply_prime_pow hp,
    card, pow_mul]
  change sigma 1 m * _ < t^(e+1)
  calc
    _ ≤ sigma 1 m * t^e := Nat.mul_le_mul_left _ g
    _ < t*t^e := Nat.mul_lt_mul_of_pos_right h (pow_pos ht _)
    _ = _ := (pow_succ' _ _).symm

lemma abundant {n : ℕ} (h : OMA.S_mo_145144.Pseudoperfect n) : 2*n ≤ sigma 1 n := by
  obtain ⟨_,s,hs,eq⟩ := h
  have le : s.sum id ≤ n.properDivisors.sum id := Finset.sum_le_sum_of_subset hs
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change 2*n ≤ n.properDivisors.sum id+n
  omega

/-- A rational upper bound for each abundancy factor, without division. -/
lemma ratio (p e t : ℕ) (ht : 1 ≤ t) (hp : t ≤ p) :
    (t-1)*(∑ j ∈ Finset.range (e+1), p^j) < t*p^e := by
  induction e with
  | zero => simpa using (show t-1<t by omega)
  | succ e ih =>
    have one : t-1+1=t := by omega
    have le := Nat.mul_le_mul_right (p^e) hp
    rw [g_step,pow_succ']
    nlinarith [congrArg (fun v : ℕ => v*(p*p^e)) one]

lemma ratio_pair {p q a b t u : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hp : t ≤ p) (hq : u ≤ q) :
    ((t-1)*(u-1))*((∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)) < (t*u)*(p^a*q^b) := by
  calc
    _ = ((t-1)*(∑ j ∈ Finset.range (a+1), p^j))*((u-1)*(∑ j ∈ Finset.range (b+1), q^j)) := by ring
    _ < (t*p^a)*(u*q^b) := Nat.mul_lt_mul_of_lt_of_lt (ratio p a t ht hp) (ratio q b u hu hq)
    _ = _ := by ring

lemma ratio_triple {p q r a b c t u v : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hp : t ≤ p) (hq : u ≤ q) (hr : v ≤ r) :
    ((t-1)*(u-1)*(v-1))*((∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)) < (t*u*v)*(p^a*q^b*r^c) := by
  calc
    _ = (((t-1)*(u-1))*((∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)))*((v-1)*(∑ j ∈ Finset.range (c+1), r^j)) := by ring
    _ < ((t*u)*(p^a*q^b))*(v*r^c) :=
      Nat.mul_lt_mul_of_lt_of_lt (ratio_pair ht hu hp hq) (ratio r c v hv hr)
    _ = _ := by ring

lemma odd_triple_numeric {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (oddp : 3 ≤ p) (pq : p<q) (qr : q<r) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (ab : 2*(p^a*q^b*r^c) ≤ (∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)) :
    (∑ j ∈ Finset.range (a+1), p^j)*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j) < 2^((a+1)*(b+1)*(c+1)) := by
  have p3 : p=3 := by
    by_contra ne
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have five : 5 ≤ p := by omega
    have bad := ratio_triple (a:=a) (b:=b) (c:=c) (t:=5) (u:=5) (v:=5)
      (by decide) (by decide) (by decide) five (by omega : 5≤q) (by omega : 5≤r)
    norm_num only at bad
    omega
  subst p
  have q5 : 5 ≤ q := by
    have : q ≠ 4 := by rintro rfl; norm_num at hq
    omega
  have r7 : 7 ≤ r := by
    have : r ≠ 6 := by rintro rfl; norm_num at hr
    omega
  have r15 : r ≤ 15 := by
    by_contra! large
    have : r ≠ 16 := by rintro rfl; norm_num at hr
    have bad := ratio_triple (a:=a) (b:=b) (c:=c) (t:=3) (u:=5) (v:=17)
      (by decide) (by decide) (by decide) (by decide : 3≤3) q5 (by omega : 17≤r)
    norm_num only at bad
    omega
  have a2 : 2 ≤ a := by
    by_contra! h
    have : a = 1 := by omega
    subst a
    have bad := ratio_pair (a:=b) (b:=c) (t:=5) (u:=7) (by decide) (by decide) q5 r7
    have val : (∑ j ∈ Finset.range (1+1), 3^j) = 4 := by decide
    rw [val, pow_one] at ab
    norm_num only at bad
    rw [show 4*(∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)=4*((∑ j ∈ Finset.range (b+1), q^j)*(∑ j ∈ Finset.range (c+1), r^j)) by ring,
      show 3*q^b*r^c=3*(q^b*r^c) by ring] at ab
    omega
  obtain ⟨A,rfl⟩ : ∃ A, a=2+A := ⟨a-2,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ B, b=1+B := ⟨b-1,by omega⟩
  obtain ⟨C,rfl⟩ : ∃ C, c=1+C := ⟨c-1,by omega⟩
  have hA := g_steps 3 2 A 16 (by decide)
  have hB := g_steps q 1 B 16 (by omega)
  have hC := g_steps r 1 C 16 (by omega)
  have base3 : (∑ j ∈ Finset.range (2+1), 3^j) = 13 := by decide
  have base (x : ℕ) : (∑ j ∈ Finset.range (1+1), x^j) = x+1 := by simp [Finset.sum_range_succ,Nat.add_comm]
  rw [base3] at hA
  rw [base] at hB hC
  calc
    _ ≤ (13*16^A)*(16*16^B)*(16*16^C) := Nat.mul_le_mul (Nat.mul_le_mul hA
      (hB.trans (Nat.mul_le_mul_right _ (by omega)))) (hC.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = (13*16*16)*16^(A+B+C) := by rw [pow_add,pow_add]; ring
    _ < (2^12)*16^(A+B+C) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(12+4*(A+B+C)) := by rw [pow_add 2 12, pow_mul 2 4]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

private theorem few_numeric {k : ℕ} (hk : k ≤ 3) (P e : Fin k → ℕ)
    (hp : ∀ i, (P i).Prime) (h3 : ∀ i, 3 ≤ P i) (inc : StrictMono P)
    (he : ∀ i, 0 < e i) (ab : 2*(∏ i, P i ^ e i) ≤ ∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j)) :
    (∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j)) < 2^(∏ i, (e i+1)) := by
  interval_cases k
  · simp
  · have bad := ratio (P 0) (e 0) 3 (by decide) (h3 0)
    simp [Fin.prod_univ_succ] at ab
    norm_num only at bad
    omega
  · have p01 := inc (show (0 : Fin 2) < 1 by decide)
    have qnot : P 1 ≠ 4 := by intro eq; have h := hp 1; rw [eq] at h; norm_num at h
    have q5 : 5 ≤ P 1 := by have := h3 0; omega
    have bad := ratio_pair (a:=e 0) (b:=e 1) (t:=3) (u:=5) (by decide) (by decide) (h3 0) q5
    simp [Fin.prod_univ_succ] at ab
    norm_num only at bad
    omega
  · have hab : 2*(P 0^e 0*P 1^e 1*P 2^e 2) ≤ (∑ j ∈ Finset.range ((e 0)+1), (P 0)^j)*(∑ j ∈ Finset.range ((e 1)+1), (P 1)^j)*(∑ j ∈ Finset.range ((e 2)+1), (P 2)^j) := by
      simpa [Fin.prod_univ_succ, Nat.mul_assoc] using ab
    have res := odd_triple_numeric (hp 0) (hp 1) (hp 2) (h3 0)
      (inc (show (0:Fin 3)<1 by decide)) (inc (show (1:Fin 3)<2 by decide))
      (he 0) (he 1) (he 2) hab
    simpa [Fin.prod_univ_succ,Nat.mul_assoc] using res

/-- An odd pseudoperfect number with at most three distinct prime factors satisfies the conjecture. -/
theorem odd_few {n : ℕ} (hn : OMA.S_mo_145144.Pseudoperfect n) (ho : Odd n)
    (hf : n.primeFactors.card ≤ 3) : sigma 1 n < 2^n.divisors.card := by
  classical
  let s := n.primeFactors
  let P := s.orderEmbOfFin (rfl : s.card=s.card)
  let e (i : Fin s.card) := n.factorization (P i)
  have prod (f : ℕ → ℕ) : (∏ p ∈ s, f p) = ∏ i : Fin s.card, f (P i) := by
    change (∏ p ∈ s, f p) = _
    conv_lhs => rw [← s.map_orderEmbOfFin_univ (rfl : s.card=s.card)]
    simp only [Finset.prod_map]
    rfl
  have pmem (i : Fin s.card) : P i ∈ n.primeFactors := s.orderEmbOfFin_mem rfl i
  have hp i := Nat.prime_of_mem_primeFactors (pmem i)
  have h3 i : 3 ≤ P i := by
    have : ¬ 2 ∣ n := by have h := Nat.odd_iff.mp ho; omega
    have dv := Nat.dvd_of_mem_primeFactors (pmem i)
    have lb := (hp i).two_le
    by_contra! hz
    have eq : P i = 2 := by omega
    exact this (eq ▸ dv)
  have nprod := (Nat.prod_primeFactors_pow_factorization hn.1.ne').trans
    (prod (fun p => p ^ n.factorization p))
  have sig : sigma 1 n = ∏ i, (∑ j ∈ Finset.range ((e i)+1), (P i)^j) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.1.ne']
    simpa [e] using (prod (fun p => ∑ j ∈ Finset.range (n.factorization p+1), p^j))
  have card := (Nat.card_divisors hn.1.ne').trans (prod (fun p => n.factorization p+1))
  have he i : 0 < e i := (hp i).factorization_pos_of_dvd hn.1.ne' (Nat.dvd_of_mem_primeFactors (pmem i))
  rw [sig,card]
  apply few_numeric hf P e hp h3 P.strictMono he
  have ab := abundant hn
  calc
    2*(∏ i, P i ^ e i) = 2*n := congrArg (2*·) nprod.symm
    _ ≤ _ := ab.trans_eq sig

end OMA.PrimitiveCofactor
namespace OMA.R_mo_145144_R1

open OMA.S_mo_145144 ArithmeticFunction


/-- Even residual cases must miss a divisor-subset sum and have no good cofactor. -/
def H1 : Prop := ∀ n : ℕ, PrimitivePseudoperfect n → Even n → (∀ m p e : ℕ, n = m*p^e → p.Prime → 0 < e → m.Coprime p → 2^m.divisors.card ≤ sigma 1 m) →
  (∃ k ≤ n, ∀ U ⊆ n.divisors, U.sum id ≠ k) → sigma 1 n < 2^n.divisors.card

/-- Odd residual cases have at least four distinct prime factors and no good cofactor. -/
def H2 : Prop := ∀ n : ℕ, PrimitivePseudoperfect n → Odd n → 4 ≤ n.primeFactors.card →
  (∀ m p e : ℕ, n = m*p^e → p.Prime → 0 < e → m.Coprime p → 2^m.divisors.card ≤ sigma 1 m) → sigma 1 n < 2^n.divisors.card

theorem main : H1 → H2 → type_of% @OMA.S_mo_145144.main := by
  classical
  intro evenCase oddCase n hn
  by_contra! bad
  have resistant : (∀ m p e : ℕ, n = m*p^e → p.Prime → 0 < e → m.Coprime p → 2^m.divisors.card ≤ sigma 1 m) := by
    intro m p e eq hp he hc
    by_contra! good
    have hm : 0 < m := by
      by_contra! zero
      have : m=0 := by omega
      simp [this] at eq
      exact (by have pos := hn.1.1; omega)
    have bounded := OMA.PrimitiveCofactor.good_cofactor hm hp he hc (eq ▸ hn) good
    rw [← eq] at bounded
    omega
  rcases Nat.even_or_odd n with h | h
  · have gap : ∃ k ≤ n, ∀ U ⊆ n.divisors, U.sum id ≠ k := by
      by_contra! complete
      have b := OMA.Semiperfect.sigma_lt_pow_of_practical complete
      omega
    exact (evenCase n hn h resistant gap).not_ge bad
  · have four : 4 ≤ n.primeFactors.card := by
      by_contra! low
      have b := OMA.PrimitiveCofactor.odd_few hn.1 h (by omega)
      omega
    exact (oddCase n hn h four resistant).not_ge bad

end OMA.R_mo_145144_R1
