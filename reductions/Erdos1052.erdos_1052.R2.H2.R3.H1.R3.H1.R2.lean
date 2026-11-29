import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

/-! For a balanced completion with odd powerful core c, the number N of
maximal seed roots reaching a Mersenne leaf satisfies
N ≤ Ω(2^a+1) ≤ N+Ω(c). Thus the registered problem is equivalent to bounding
prime-factor multiplicity in the seed, without any reachability condition.
For odd a we also prove 2^ω(a) ≤ Ω(c)+1 by evaluating cyclotomic polynomials
at -2 and counting weighted prime factors in the balance. The remaining
three arithmetic cases use only the indicated residue classes.

The graph uniqueness and quadratic-residue arguments are credited to
@npnelson (#46665). The core budget here also charges factors of the seed.
The original graph is from @Rexarrior (#41943). -/

/-! Seed-root uniqueness and quadratic residue lemmas are from @npnelson, PR #46665. The joint core budget additionally accounts for core primes already spent by the seed. -/
namespace LeafArithmetic.Forest

open Finset

/-- The full identity, before assuming that the simple prime divides the seed. -/
theorem source_budget {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (2^a+1).factorization s + K.factorization s + (∑ p ∈ S,(1+p).factorization s) = 1 := by
  have h2 : ¬ s ∣ 2 := fun h => (hpr s hs).2
    (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hbase : ¬ s ∣ 2*(2^a*c) := fun h => ((hpr s hs).1.dvd_mul.mp h).elim h2 (hpr s hs).2
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hsucc : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have one : (∏ p ∈ S,p).factorization s = 1 := by
    rw [Nat.factorization_prod (fun p hp => (hpr p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by rw [(hpr p hp).1.factorization, Finsupp.single_apply])]
    simp [hs]
  have v := congrArg (fun n : ℕ => n.factorization s) bal
  change ((2^a+1)*K*(∏ p ∈ S, (1+p))).factorization s =
    (2*(2^a*c)*(∏ p ∈ S,p)).factorization s at v
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) hK) hsucc,
    Nat.factorization_mul (by positivity : 2*(2^a*c)≠0) hprod,
    Nat.factorization_mul (by positivity : (2^a+1:ℕ)≠0) hK] at v
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hbase, one, zero_add,
    Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] using v

/-- A simple seed prime occurs once in the seed and never in a shift or the core factor. -/
theorem seed_source_exclusive {a c s K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0) (hs : s∈S)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : s ∣ 2^a+1) :
    (2^a+1).factorization s = 1 ∧ ¬ s ∣ K ∧ ∀ p ∈ S, ¬ s ∣ 1+p := by
  have v := source_budget ha hc hK hs hpr bal
  have hp := (hpr s hs).1
  have pos := hp.factorization_pos_of_dvd (by positivity) hd
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have := hp.factorization_pos_of_dvd hK h
    omega
  · intro p hps h
    have low := single_le_sum (f:=fun q : ℕ => (1+q).factorization s) (fun _ _ => Nat.zero_le _) hps
    have pos' := hp.factorization_pos_of_dvd (by omega : 1+p≠0) h
    omega

/-- A simple vertex with a shift predecessor has only one such predecessor. -/
theorem source_parent_unique {s p q : ℕ} {S : Finset ℕ}
    (hB : (∑ t ∈ S,(1+t).factorization s) ≤ 1) (hs : s.Prime)
    (hp : p ∈ S) (hq : q ∈ S) (hdp : s ∣ 1+p) (hdq : s ∣ 1+q) : p=q := by
  by_contra h
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have cost := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization s)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair h] at cost
  have cp := hs.factorization_pos_of_dvd (by omega : 1+p≠0) hdp
  have cq := hs.factorization_pos_of_dvd (by omega : 1+q≠0) hdq
  omega

end LeafArithmetic.Forest

namespace LeafArithmetic.Forest

/-- Paths starting at vertices with no incoming edge have disjoint endpoints
unless they start at the same vertex. No finiteness or acyclicity is needed. -/
theorem root_unique_of_reach {V : Type*} {E : V → V → Prop}
    (pred : ∀ {p q v}, E p v → E q v → p = q) {x y z : V}
    (hx : ∀ p, ¬ E p x) (hy : ∀ p, ¬ E p y)
    (left : Relation.ReflTransGen E x z) (right : Relation.ReflTransGen E y z) : x = y := by
  induction left with
  | refl =>
    rcases right.cases_tail with h | ⟨p, _, edge⟩
    · exact h
    · exact (hx p edge).elim
  | @tail p v _ edge ih =>
    rcases right.cases_tail with rfl | ⟨q, reach, edge'⟩
    · exact (hy p edge).elim
    · obtain rfl := pred edge edge'
      exact ih reach

theorem seed_roots_unique {a : ℕ} {S : Finset ℕ}
    (unique : ∀ s ∈ S, ∀ p ∈ S, ∀ q ∈ S, s ∣ 1+p → s ∣ 1+q → p=q)
    (exclusive : ∀ s ∈ S, s ∣ 2^a+1 → ∀ p ∈ S, ¬ s ∣ 1+p)
    {x y z : ↥S} (hx : x.val ∣ 2^a+1) (hy : y.val ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) x z) (right : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) y z) :
    x = y :=
  root_unique_of_reach
    (fun {p q s} hp hq => Subtype.ext (unique s s.property p p.property q q.property hp hq))
    (fun p => exclusive x x.property hx p p.property)
    (fun p => exclusive y y.property hy p p.property) left right

end LeafArithmetic.Forest

namespace LeafArithmetic.Forest

open Finset

/-- For the unitary balance, the full descendant sets of distinct seed divisors are disjoint. -/
theorem distinct_seed_ancestors {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {x y z : ↥S} (hx : x.val ∣ 2^a+1) (hy : y.val ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) x z) (right : Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) y z) :
    x = y := by
  apply seed_roots_unique (a := a) (S := S) _ _ hx hy left right
  · intro s hs p hp q hq hps hqs
    have h := source_budget ha hc hK hs hpr bal
    exact source_parent_unique (by omega) (hpr s hs).1 hp hq hps hqs
  · exact fun _ hs hseed => (seed_source_exclusive ha hc hK hs hpr bal hseed).2.2

/-- Lift the exact natural-number edge relation of reduction #41943. -/
theorem lift_reach {S : Finset ℕ} {x z : ℕ} (hx : x ∈ S)
    (path : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) x z) :
    ∃ hz : z ∈ S, Relation.ReflTransGen (fun p s : ↥S => s.val ∣ 1+p.val) (⟨x,hx⟩ : ↥S) ⟨z,hz⟩ := by
  induction path with
  | refl => exact ⟨hx, .refl⟩
  | tail _ edge ih =>
    obtain ⟨_, prev⟩ := ih
    exact ⟨edge.1, prev.tail edge.2.2⟩

theorem registered_root_unique {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    {x y z : ℕ} (hxs : x ∈ S) (hys : y ∈ S) (hx : x ∣ 2^a+1) (hy : y ∣ 2^a+1)
    (left : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) x z)
    (right : Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p) y z) :
    x = y := by
  obtain ⟨_, hleft⟩ := lift_reach hxs left
  obtain ⟨_, hright⟩ := lift_reach hys right
  exact congrArg Subtype.val (distinct_seed_ancestors ha hc hK hpr bal hx hy hleft hright)

end LeafArithmetic.Forest

namespace LeafArithmetic.Forest

/-- In a relation with at most one predecessor, a root reaches every ancestor
of each of its descendants. -/
theorem root_reaches_ancestor {V : Type*} {E : V → V → Prop}
    (pred : ∀ {p q v}, E p v → E q v → p=q) {r t z : V}
    (root : ∀ p, ¬E p r) (left : Relation.ReflTransGen E r z)
    (right : Relation.ReflTransGen E t z) : Relation.ReflTransGen E r t := by
  induction left with
  | refl =>
    rcases right.cases_tail with h | ⟨p, _, edge⟩
    · exact h ▸ Relation.ReflTransGen.refl
    · exact (root p edge).elim
  | @tail p v prev edge ih =>
    rcases right.cases_tail with rfl | ⟨q, path, edge'⟩
    · exact prev.tail edge
    · obtain rfl := pred edge edge'
      exact ih path

open Finset
open scoped Classical

/-- In the descending shift graph of #41943, the maximality clause is
automatic for every seed divisor that reaches the specified Mersenne leaf. -/
theorem maximal_filter_eq {a c K : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
      reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r) =
    S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧ reaches r q) := by
  intro reaches
  let E (p q : ℕ) := p ∈ S ∧ q ∈ S ∧ q < p ∧ q ∣ 1+p
  have lift {p q : ℕ} (hp : p∈S) (h : reaches p q) :
      q ∈ S ∧ Relation.ReflTransGen E p q := by
    induction h with
    | refl => exact ⟨hp, .refl⟩
    | tail _ edge ih => exact ⟨edge.1, ih.2.tail ⟨ih.1, edge⟩⟩
  have pred {p q v : ℕ} (ep : E p v) (eq : E q v) : p=q := by
    have h := source_budget ha hc hK ep.2.1 hpr bal
    exact source_parent_unique (by omega) (hpr v ep.2.1).1 ep.1 eq.1 ep.2.2.2 eq.2.2.2
  ext r
  simp only [mem_filter]
  constructor
  · rintro ⟨hr, hd, q, hq, hm, path, _⟩
    exact ⟨hr, hd, q, hq, hm, path⟩
  · rintro ⟨hr, hd, q, hq, hm, path⟩
    refine ⟨hr, hd, q, hq, hm, path, ?_⟩
    intro t ht htq
    have root := (seed_source_exclusive ha hc hK hr hpr bal hd).2.2
    have rt := root_reaches_ancestor (@pred) (fun p e => root p e.1 e.2.2.2)
      (lift hr path).2 (lift ht htq).2
    exact rt.trans_induction_on (fun _ => le_rfl) (fun e => e.2.2.1.le)
      (fun _ _ hxy hyz => hyz.trans hxy)

end LeafArithmetic.Forest

namespace LeafArithmetic.Forest

open Finset
open scoped Classical

/-- If several seed trees hit a specified finite set, their witness vertices
are distinct. -/
theorem root_count_le_hits {a c K : ℕ} {S T : Finset ℕ}
    (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ T, reaches r p)).card ≤ T.card := by
  intro reaches
  let R := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ p ∈ T, reaches r p)
  have witness {r} (hr : r ∈ R) : ∃ p ∈ T, reaches r p := (mem_filter.mp hr).2.2
  let f (r : ℕ) := if hr : r ∈ R then (witness hr).choose else 0
  change R.card ≤ T.card
  apply card_le_card_of_injOn f
  · intro r hr
    change r ∈ R at hr
    change f r ∈ T
    simpa only [f, dif_pos hr] using (witness hr).choose_spec.1
  · intro x hx y hy h
    change x ∈ R at hx
    change y ∈ R at hy
    change f x = f y at h
    simp only [f, dif_pos hx, dif_pos hy] at h
    apply registered_root_unique ha hc hK hpr bal (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 (witness hx).choose_spec.2
    exact h ▸ (witness hy).choose_spec.2

end LeafArithmetic.Forest
namespace LeafArithmetic.Forest
open Finset
theorem joint_core_budget {a c d K : ℕ} {S : Finset ℕ} (odd : Odd c)
    (hpr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hd : d ∈ c.primeFactors) : (2^a+1).factorization d + (∑ p ∈ S, (1+p).factorization d) ≤ c.factorization d := by
  obtain ⟨prime, dvd, hc⟩ := Nat.mem_primeFactors.mp hd
  have hd2 : ¬d ∣ 2 := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := dvd
    omega
  have hprod : (∏ p ∈ S,p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hpr p hp).1.ne_zero
  have hshift : (∏ p ∈ S,(1+p)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by omega
  have simple : (∏ p ∈ S,p).factorization d = 0 := by
    rw [Nat.factorization_prod_apply (g:=fun p : ℕ => p) (fun p hp => (hpr p hp).1.ne_zero)]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime (hpr p hp).1).mp h
    exact (hpr d hp).2 (dvd_mul_of_dvd_right dvd _)
  have div : (2^a+1)*(∏p∈S,(1+p)) ∣ 2*(2^a*c)*(∏p∈S,p) := by
    rw [←bal]
    exact ⟨K,by ring⟩
  have le := (Nat.factorization_le_iff_dvd (mul_ne_zero (by positivity) hshift) (by positivity)).mpr div d
  rw [Nat.factorization_mul (by positivity : 2^a+1≠0) hshift,Finsupp.add_apply] at le
  rw [Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega),
      Nat.factorization_mul (by positivity : 2*(2^a*c) ≠ 0) hprod,
      Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity : 2^a*c ≠ 0),
      Nat.factorization_mul (by positivity : 2^a ≠ 0) hc] at le
  simpa only [Finsupp.add_apply, simple, Nat.factorization_eq_zero_of_not_dvd hd2,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hd2 (prime.dvd_of_dvd_pow h)),
    zero_add, add_zero] using le

theorem clean_child {a c K p q : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : c≠0) (hK : K≠0)
    (hpr : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (bal : (2^a+1)*K*(∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t))
    (hp : p ∈ S) (hq : q.Prime) (h2 : q≠2) (hd : q ∣ 1+p) (hqc : ¬ q ∣ c) :
    q ∈ S ∧ q < p ∧ (1+p).factorization q = 1 := by
  have q2 : ¬ q ∣ 2 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e)
  have qbase : ¬ q ∣ 2*(2^a*c) := by
    simp only [hq.dvd_mul, not_or]
    exact ⟨q2,fun e => q2 (hq.dvd_of_dvd_pow e),hqc⟩
  have rhs : q ∣ 2*(2^a*c)*(∏ t ∈ S,t) := by
    rw [← bal]
    exact dvd_mul_of_dvd_right (hd.trans (dvd_prod_of_mem (fun t : ℕ => 1+t) hp)) _
  obtain ⟨t,ht,hqt⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp rhs).resolve_left qbase)
  have hqS : q ∈ S := (Nat.prime_dvd_prime_iff_eq hq (hpr t ht).1).mp hqt ▸ ht
  have hval := source_budget ha hc hK hqS hpr bal
  have upper := single_le_sum (f:=fun t : ℕ => (1+t).factorization q) (fun _ _ => Nat.zero_le _) hp
  have lower := hq.factorization_pos_of_dvd (by omega : 1+p ≠ 0) hd
  refine ⟨hqS,?_,by omega⟩
  have hodd := (hpr p hp).1.odd_of_ne_two (fun e => (hpr p hp).2
    (e ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c))
  have qodd := hq.odd_of_ne_two h2
  have hle := Nat.le_of_dvd (by omega : 0<1+p) hd
  have ne : p ≠ q := fun e => hq.not_dvd_one (by
    subst p
    exact (Nat.dvd_add_left (dvd_refl q)).mp hd)
  obtain ⟨u,hu⟩ := hodd
  obtain ⟨v,hv⟩ := qodd
  omega


end LeafArithmetic.Forest

namespace LeafArithmetic
theorem seed_not_seven {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1) : p%8 ≠ 7 := by
  intro h7
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (2 : ZMod p)^a = -1 := by linear_combination hz
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp (hn ▸ hs.pow a)
  omega

theorem seed_five_forces_two {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1)
    (h5 : p%8=5) : a%4=2 := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have dz : (2:ZMod p)=0 := by linear_combination h
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast dz)
    have lt := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  have seed : (2 : ZMod p)^a = -1 := by linear_combination z
  have nqr : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p%2=1 by omega,h5]
  have half : (2 : ZMod p)^(p/2) = -1 := by
    have eh := legendreSym.eq_pow p (2 : ℤ)
    rw [nqr] at eh
    exact_mod_cast eh.symm
  have haEven : Even a := by
    by_contra no
    have ho := Nat.not_even_iff_odd.mp no
    have hpe : Even (p/2) := Nat.even_iff.mpr (by omega)
    apply ne
    calc
      1 = ((2 : ZMod p)^a)^(p/2) := by rw [seed,hpe.neg_one_pow]
      _ = ((2 : ZMod p)^(p/2))^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = -1 := by rw [half,ho.neg_one_pow]
  have no4 : ¬4∣a := by
    rintro ⟨k,hk⟩
    have nz : (2 : ZMod p) ≠ 0 := by
      intro he
      have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)
      have := Nat.le_of_dvd (by decide : 0<2) dv
      omega
    have odd : Odd (p/4) := Nat.odd_iff.mpr (by omega)
    have mult : a*(p/4) = (p-1)*k := by
      rw [hk]
      have hp4 : 4*(p/4) = p-1 := by omega
      rw [←hp4]
      ring
    apply ne
    calc
      1 = ((2 : ZMod p)^(p-1))^k := by rw [ZMod.pow_card_sub_one_eq_one nz,one_pow]
      _ = ((2 : ZMod p)^a)^(p/4) := by rw [←pow_mul,←pow_mul,mult]
      _ = -1 := by rw [seed,odd.neg_one_pow]
  obtain ⟨k,hk⟩ := haEven
  omega
end LeafArithmetic

/-! A conserved count of odd prime factors for the Mersenne-leaf problem. -/
namespace LeafArithmetic
open Finset

theorem weight_mul (w : ℕ → Bool) {x y : ℕ} (hx:x≠0) (hy:y≠0) :
    (x*y).primeFactorsList.countP w=x.primeFactorsList.countP w+y.primeFactorsList.countP w := by
  have p := Nat.perm_primeFactorsList_mul hx hy
  simpa [List.countP_eq_length_filter] using (p.filter w).length_eq

theorem weight_prod (w : ℕ → Bool) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀p∈S,f p≠0) :
    (∏p∈S,f p).primeFactorsList.countP w=∑p∈S,(f p).primeFactorsList.countP w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,sum_insert hp,weight_mul w (hf p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun q hq=>hf q (mem_insert_of_mem hq))),
      ih (fun q hq=>hf q (mem_insert_of_mem hq))]

theorem weight_pow (w:ℕ→Bool) {x : ℕ} (hx:x≠0) (e : ℕ) :
    (x^e).primeFactorsList.countP w=e*x.primeFactorsList.countP w := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,weight_mul w (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

theorem factor_not_one {n m : ℕ} (hn:n≠0) (hm:1 < m) (rem:n%m≠1) :
    ∃p,p.Prime ∧ p∣n ∧ p%m≠1 := by
  by_contra! allOne
  apply rem
  have same (l : List ℕ) (each : ∀p∈l,p%m=1) : l.prod%m=1 := by
    induction l with
    | nil => exact Nat.mod_eq_of_lt hm
    | cons p l ih =>
      rw [List.prod_cons,Nat.mul_mod,each p (by simp),ih (fun q hq=>each q (by simp [hq]))]
      simp [Nat.mod_eq_of_lt hm]
  rw [←Nat.prod_primeFactorsList hn]
  exact same _ (fun p hp=>allOne p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

theorem weight_positive (w : ℕ→Bool) {q n : ℕ} (qprime:q.Prime) (hn:n≠0)
    (div:q∣n) (val:w q=true) : 0<n.primeFactorsList.countP w := by
  have mem := (Nat.mem_primeFactorsList_iff_dvd hn qprime).mpr div
  exact List.countP_pos_iff.mpr ⟨q,mem,val⟩

theorem successor_cost (p : ℕ) (hp:p.Prime) (odd:p≠2) :
    let w := fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
    (if w p then 1 else 0) ≤ (p+1).primeFactorsList.countP w + (if p=3 then 1 else 0) := by
  dsimp only
  split_ifs with h h3 h3 <;> try omega
  simp only [decide_eq_true_eq] at h
  rcases h.2 with rfl|mod3|mod8
  · contradiction
  · exact weight_positive _ Nat.prime_three (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
  · by_cases mod3 : p%3=2
    · exact weight_positive _ Nat.prime_three (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
    have nd : ¬3∣p := fun d=>h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm)
    have pmod : p%3=1 := by omega
    let b:=(p+1)/4
    have br:b%3=2 := by dsimp [b]; omega
    obtain ⟨q,qp,qd,qm⟩:=factor_not_one (n:=b) (m:=3) (by omega) (by decide) (by omega)
    have bn : ¬3∣b := by omega
    have sr : q%3=2 := by
      have : ¬3∣q := fun d=>bn (d.trans qd)
      omega
    have no2 : q≠2 := by
      rintro rfl
      dsimp [b] at qd
      omega
    have bp : b∣p+1 := ⟨4,by dsimp [b]; omega⟩
    exact weight_positive _ qp (by omega) (qd.trans bp) (by simp [no2,sr])

theorem seed_weight_bound {a c : ℕ} {S : Finset ℕ} (ha:0<a) (hc:Odd c)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (balance:(∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))
      = (2*(2^a*c))*(∏p∈S,p)) :
    let w := fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
    (2^a+1).primeFactorsList.countP w ≤ c.primeFactorsList.countP w + 1 := by
  classical
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  change (2^a+1).primeFactorsList.countP w ≤ _
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have hU : U≠0 := prod_ne_zero_iff.mpr (fun _ _=>by omega)
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at balance
  change ((2^a+1)*U)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p) at balance
  have e:=congrArg (fun n:ℕ=>n.primeFactorsList.countP w) balance
  change (((2^a+1)*U)*(∏p∈S,(1+p))).primeFactorsList.countP w =
    (2*(2^a*c)*(∏p∈S,p)).primeFactorsList.countP w at e
  have up (p) (_ : p∈S) : 1+p≠0 := by omega
  have pn (p) (h:p∈S) := (pr p h).1.ne_zero
  have hn := hc.pos.ne'
  have two : (2:ℕ).primeFactorsList.countP w=0 := by simp [w,Nat.primeFactorsList_prime Nat.prime_two]
  rw [weight_mul w (Nat.mul_ne_zero (by positivity) hU) (prod_ne_zero_iff.mpr up),
      weight_mul w (by positivity) hU, weight_prod w S _ up,
      weight_mul w (by positivity) (prod_ne_zero_iff.mpr pn),weight_mul w (by decide) (by positivity),
      weight_mul w (by positivity) hn,weight_pow w (by decide) a,two,weight_prod w S _ pn] at e
  have sum : (∑p∈S,p.primeFactorsList.countP w) ≤
      (∑p∈S,(1+p).primeFactorsList.countP w)+1 := by
    have one : (∑p∈S,p.primeFactorsList.countP w) ≤
        ∑p∈S,((1+p).primeFactorsList.countP w + (if p=3 then 1 else 0)) := by
      apply sum_le_sum
      intro p hp
      have no : p≠2 := by
        rintro rfl
        exact (pr 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
      simpa [w,Nat.primeFactorsList_prime (pr p hp).1,add_comm p 1] using successor_cost p (pr p hp).1 no
    rw [Finset.sum_add_distrib] at one
    simp at one
    split_ifs at one <;> omega
  change (2^a+1).primeFactorsList.countP w ≤ c.primeFactorsList.countP w+1
  omega
end LeafArithmetic

/-! Compare the registered root count to the full seed, including prime multiplicities. -/
namespace LeafArithmetic
open Finset Forest
open scoped Classical

theorem seed_count_sandwich {a c K : ℕ} {S : Finset ℕ} (ha:0<a) (hc:Odd c) (hk:K≠0)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal:(2^a+1)*K*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) :
    let F:=2^a+1
    let reaches:=Relation.ReflTransGen (fun p q : ℕ => q∈S ∧ q<p ∧ q∣1+p)
    let N:=S.filter (fun r=>r∣F ∧ ∃q∈S,ordCompl[2] (1+q)=1 ∧ reaches r q ∧ ∀t∈S,reaches t q → t≤r)
    N.card≤F.primeFactorsList.length ∧ F.primeFactorsList.length≤N.card+c.primeFactorsList.length := by
  intro F reaches N
  let R:=S.filter (fun p=>p∣F)
  let T:=S.filter (fun p=>∃d∈c.primeFactors,d∣1+p)
  let H:=S.filter (fun r=>r∣F ∧ ∃p∈T,reaches r p)
  have c0:=hc.pos.ne'
  have f0:F≠0 := by dsimp [F]; positivity
  have roots : R⊆F.primeFactors := by
    intro r hr
    obtain ⟨hs,hd⟩:=mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨(pr r hs).1,hd,f0⟩
  have sub : N⊆R := fun r hr=>mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩
  refine ⟨(card_le_card (sub.trans roots)).trans (List.toFinset_card_le _),?_⟩
  have eqN:=maximal_filter_eq ha c0 hk pr bal
  change N= S.filter (fun r=>r∣F ∧ ∃q∈S,ordCompl[2] (1+q)=1 ∧ reaches r q) at eqN
  have eitherLeaf (p : ℕ) (hp:p∈S) :
      (∃q∈S,ordCompl[2] (1+q)=1 ∧ reaches p q) ∨ (∃q∈T,reaches p q) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases terminal : ordCompl[2] (1+p)=1
      · exact Or.inl ⟨p,hp,terminal,.refl⟩
      obtain ⟨d,prime,dv⟩:=Nat.exists_prime_and_dvd terminal
      have no2 : d≠2 := by
        rintro rfl
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p≠0) dv
      have dp:=dv.trans (Nat.ordCompl_dvd _ _)
      by_cases dc:d∣c
      · exact Or.inr ⟨p,mem_filter.mpr ⟨hp,d,Nat.mem_primeFactors.mpr ⟨prime,dc,c0⟩,dp⟩,.refl⟩
      obtain ⟨ds,lt,_⟩:=clean_child ha c0 hk pr bal hp prime no2 dp dc
      have edge:reaches p d := Relation.ReflTransGen.single ⟨ds,lt,dp⟩
      rcases ih d lt ds with ⟨q,qs,qm,path⟩|⟨q,qt,path⟩
      · exact Or.inl ⟨q,qs,qm,edge.trans path⟩
      · exact Or.inr ⟨q,qt,edge.trans path⟩
  have cover:R⊆N∪H := by
    intro r hr
    obtain ⟨rs,seed⟩:=mem_filter.mp hr
    rcases eitherLeaf r rs with mer|core
    · exact mem_union_left _ (eqN ▸ mem_filter.mpr ⟨rs,seed,mer⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨rs,seed,core⟩)
  have rootsBound:= (card_le_card cover).trans (card_union_le _ _)
  have hits : H.card≤T.card:=root_count_le_hits (T:=T) ha c0 hk pr bal
  have paid : T.card≤∑d∈c.primeFactors,∑p∈S,(1+p).factorization d := by
    calc
      T.card=∑_p∈T,1 := by simp
      _ ≤ ∑p∈T,∑d∈c.primeFactors,(1+p).factorization d := by
        apply sum_le_sum
        intro p hp
        obtain ⟨d,hd,dd⟩:=(mem_filter.mp hp).2
        exact ((Nat.prime_of_mem_primeFactors hd).factorization_pos_of_dvd (by omega : 1+p≠0) dd).trans_le
          (single_le_sum (f:=fun d=>(1+p).factorization d) (fun _ _=>Nat.zero_le _) hd)
      _ ≤ ∑p∈S,∑d∈c.primeFactors,(1+p).factorization d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
      _ = _ := sum_comm
  have budget:= sum_le_sum (s:=c.primeFactors) (fun d hd=>joint_core_budget hc pr bal hd)
  rw [sum_add_distrib] at budget
  have length (n:ℕ) : n.primeFactorsList.length=∑p∈n.primeFactors,n.factorization p := by
    rw [←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
    rfl
  rw [←length] at budget
  have cov:F.primeFactors⊆c.primeFactors∪R := by
    intro p hp
    obtain ⟨pp,pd,_⟩:=Nat.mem_primeFactors.mp hp
    by_cases pc:p∣c
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pp,pc,c0⟩)
    have not2:¬p∣2 := by
      intro dv
      obtain rfl :=(Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv
      have e : Even ((2:ℕ)^a) := Even.pow_of_ne_zero (by decide) ha.ne'
      dsimp [F] at pd
      obtain ⟨u,hu⟩:=e
      omega
    have no : ¬p∣2*(2^a*c) := fun dvd=>(pp.dvd_mul.mp dvd).elim not2 (fun d=>(pp.dvd_mul.mp d).elim (fun z=>not2 (pp.dvd_of_dvd_pow z)) pc)
    have rhs:p∣2*(2^a*c)*(∏q∈S,q) := by
      rw [←bal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd _) _
    obtain ⟨q,qs,pq⟩:=(pp.prime.dvd_finsetProd_iff _).mp ((pp.dvd_mul.mp rhs).resolve_left no)
    obtain rfl:=(Nat.prime_dvd_prime_iff_eq pp (pr q qs).1).mp pq
    exact mem_union_right _ (mem_filter.mpr ⟨qs,pd⟩)
  have disj:Disjoint c.primeFactors R := by
    apply disjoint_left.mpr
    intro p pc ps
    exact (pr p (mem_filter.mp ps).1).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors pc) _)
  have masses : (∑p∈R,F.factorization p)=R.card := by
    calc (∑p∈R,F.factorization p) = ∑_p∈R,1 := by
           apply sum_congr rfl
           intro p hp
           exact (seed_source_exclusive ha c0 hk (mem_filter.mp hp).1 pr bal (mem_filter.mp hp).2).1
         _ = _ := by simp
  have full := sum_le_sum_of_subset_of_nonneg (f:=fun p=>F.factorization p) cov (fun _ _ _=>Nat.zero_le _)
  rw [sum_union disj,masses,←length] at full
  change (∑d∈c.primeFactors,F.factorization d)+(∑d∈c.primeFactors,∑p∈S,(1+p).factorization d) ≤ c.primeFactorsList.length at budget
  omega
end LeafArithmetic

/-! Odd exponents supply one factor congruent to three modulo four per squarefree divisor. -/
namespace LeafArithmetic
open Finset Polynomial

theorem squarefree_count {n : ℕ} (hn:n≠0) :
    (n.divisors.filter Squarefree).card=2^n.primeFactors.card := by
  have cnt:=Nat.sum_divisors_filter_squarefree hn (f:=fun _=>(1:ℕ))
  rw [Nat.factors_eq n,List.toFinset_coe] at cnt
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_id,Nat.toFinset_factors] using cnt

theorem abs_product (S:Finset ℕ) (f:ℕ→ℤ) :
    (∏i∈S,f i).natAbs=∏i∈S,(f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi,Int.natAbs_mul,ih]

theorem cyclo_seed {d:ℕ} (odd:Odd d) :
    (∏i∈d.divisors,((cyclotomic i ℤ).eval (-2)).natAbs)=2^d+1 := by
  have ev:=congrArg (Polynomial.eval (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one odd.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at ev
  rw [←abs_product,ev,odd.neg_pow]
  have pos : -(2:ℤ)^d-1 = -((2:ℤ)^d+1) := by ring
  rw [pos,Int.natAbs_neg]
  exact_mod_cast (Int.natAbs_natCast (2^d+1))

theorem cyclo_squarefree_mod {d:ℕ} (odd:Odd d) (sq:Squarefree d) :
    ((cyclotomic d ℤ).eval (-2)).natAbs%4=3 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d; norm_num [cyclotomic_one]
    let B := fun i:ℕ=>((cyclotomic i ℤ).eval (-2)).natAbs
    let P:=d.divisors.erase d
    have mem : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,odd.pos.ne'⟩
    have count:=squarefree_count odd.pos.ne'
    rw [Nat.divisors_filter_squarefree_of_squarefree sq] at count
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
    have pn:=Finset.card_pos.mpr (⟨p,Nat.mem_primeFactors.mpr ⟨hp,pd,odd.pos.ne'⟩⟩ : d.primeFactors.Nonempty)
    have even : Even d.divisors.card := by
      rw [count]
      exact Even.pow_of_ne_zero (by decide : Even 2) pn.ne'
    have cp := card_erase_of_mem mem
    have oddP : Odd P.card := by
      change Odd (d.divisors.erase d).card
      rw [Nat.odd_iff]
      have en:=Nat.even_iff.mp even
      have pos:=card_pos.mpr (⟨d,mem⟩ : d.divisors.Nonempty)
      omega
    have vals (i) (hi:i∈P) : (B i:ZMod 4) = -1 := by
      have e:=mem_erase.mp hi
      have idv:=Nat.dvd_of_mem_divisors e.2
      have ord : Odd i := odd.of_dvd_nat idv
      have h:=ih i (lt_of_le_of_ne (Nat.le_of_dvd odd.pos idv) e.1) ord (sq.squarefree_of_dvd idv)
      apply ZMod.val_injective
      change B i%4=3
      exact h
    have prodV : ((∏i∈P,B i : ℕ):ZMod 4) = -1 := by
      push_cast
      rw [prod_congr rfl vals,prod_const,oddP.neg_one_pow]
    have eq : (∏i∈P,B i)*B d=2^d+1 := (prod_erase_mul _ _ mem).trans (cyclo_seed odd)
    have big : 2≤d := by have:=odd.pos; omega
    have dv : 4∣(2:ℕ)^d := pow_dvd_pow 2 big
    have zz : ((2^d:ℕ):ZMod 4)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
    have z := congrArg (fun n:ℕ=>(n:ZMod 4)) eq
    change (( (∏i∈P,B i)*B d : ℕ):ZMod 4)=((2^d+1:ℕ):ZMod 4) at z
    rw [Nat.cast_mul,Nat.cast_add,prodV,zz] at z
    have result : (B d:ZMod 4) = -1 := by linear_combination -z
    exact congrArg ZMod.val result
end LeafArithmetic

/-! Exponential bound on the number of squarefree divisors of an admissible odd exponent. -/
namespace LeafArithmetic
open Finset Polynomial

theorem odd_exponent_bound {a c : ℕ} {S : Finset ℕ} (odd:Odd a) (hc:Odd c)
    (pr:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (balance:(∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))
      = (2*(2^a*c))*(∏p∈S,p)) :
    2^a.primeFactors.card≤c.primeFactorsList.length+1 := by
  classical
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  let B:=fun d:ℕ=>((cyclotomic d ℤ).eval (-2)).natAbs
  have fac : (∏d∈a.divisors,B d)=2^a+1 := cyclo_seed odd
  have nonzero : ∀d∈a.divisors,B d≠0 := prod_ne_zero_iff.mp (fac ▸ (by positivity : 2^a+1≠0))
  have one (d) (hd:d∈a.divisors) (sq:Squarefree d) : 1≤(B d).primeFactorsList.countP w := by
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    have mod4:B d%4=3:=cyclo_squarefree_mod od sq
    obtain ⟨p,pp,pd,ne⟩:=factor_not_one (n:=B d) (m:=4) (nonzero d hd) (by decide) (by omega)
    have no2:p≠2 := by rintro rfl; omega
    have seed:p∣2^a+1 := fac ▸ pd.trans (dvd_prod_of_mem B hd)
    have ne7:=seed_not_seven pp seed
    have op:=pp.mod_two_eq_one_iff_ne_two.mpr no2
    have p8:p%8=3 := by omega
    exact weight_positive w pp (nonzero d hd) pd (by simp [w,p8,no2])
  have budget := seed_weight_bound odd.pos hc pr balance
  change (2^a+1).primeFactorsList.countP w≤c.primeFactorsList.countP w+1 at budget
  rw [←fac,weight_prod w a.divisors B nonzero] at budget
  calc 2^a.primeFactors.card = (a.divisors.filter Squarefree).card := (squarefree_count odd.pos.ne').symm
       _ = ∑_d∈a.divisors.filter Squarefree,1 := by simp
       _ ≤ ∑d∈a.divisors.filter Squarefree,(B d).primeFactorsList.countP w :=
         sum_le_sum fun d hd=>one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
       _ ≤ ∑d∈a.divisors,(B d).primeFactorsList.countP w :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
       _ ≤ c.primeFactorsList.countP w+1 := budget
       _ ≤ c.primeFactorsList.length+1 := by
         apply Nat.succ_le_succ
         exact List.countP_le_length

theorem seed_residues {a:ℕ} {p:ℕ} (pp:p.Prime) (seed:p∣2^a+1) (no2:p≠2)
    (free:¬(p≠2 ∧ (p=3 ∨ p%3=2 ∨ p%8=3))) :
    p%24=1 ∨ (p%24=13 ∧ a%4=2) := by
  have n3 : ¬3∣p := fun d=>free ⟨no2,Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm⟩
  have ne7:=seed_not_seven pp seed
  have odd:=pp.mod_two_eq_one_iff_ne_two.mpr no2
  by_cases five : p%8=5
  · exact Or.inr ⟨by omega,seed_five_forces_two pp seed five⟩
  · exact Or.inl (by omega)

theorem list_residue_bound (a : ℕ) (ha:0<a) :
    let L:=(2^a+1).primeFactorsList
    let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
    L.length ≤ L.countP w + L.countP (fun q=>decide (q%24=1)) +
      (if a%4=2 then L.countP (fun q=>decide (q%24=13)) else 0) := by
  intro L w
  have each (p) (hp:p∈L) : w p=true ∨ p%24=1 ∨ (p%24=13 ∧ a%4=2) := by
    by_cases paid : w p=true
    · exact Or.inl paid
    have pd:=Nat.dvd_of_mem_primeFactorsList hp
    have pp:=Nat.prime_of_mem_primeFactorsList hp
    have no:p≠2 := by
      rintro rfl
      have ⟨u,hu⟩:=Even.pow_of_ne_zero (by decide : Even 2) ha.ne'
      change 2∣2^a+1 at pd
      omega
    exact Or.inr (seed_residues pp pd no (by simpa [w] using paid))
  clear_value L
  induction L with
  | nil => simp
  | cons p L ih =>
    have rest:=ih (fun q hq=>each q (by simp [hq]))
    have cls:=each p (by simp)
    simp only [List.length_cons,List.countP_cons] at *
    split_ifs at * <;> simp_all <;> omega
end LeafArithmetic

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-- Odd exponents with a bounded number of squarefree divisors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a → 2^a.primeFactors.card ≤ c.primeFactorsList.length+1 →
      (2^a+1).primeFactorsList.countP (fun q=>decide (q%24=1)) ≤ K

/-- Even exponents, seed primes congruent to one modulo 24. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Even a →
      (2^a+1).primeFactorsList.countP (fun q=>decide (q%24=1)) ≤ K

/-- Seed primes congruent to thirteen modulo 24, which require a congruent to two modulo four. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a%4=2 →
      (2^a+1).primeFactorsList.countP (fun q=>decide (q%24=13)) ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1 := by
  intro h1 h2 h3 c odd powerful
  obtain ⟨B,bB⟩:=h1 c odd powerful
  obtain ⟨C,bC⟩:=h2 c odd powerful
  obtain ⟨D,bD⟩:=h3 c odd powerful
  refine ⟨c.primeFactorsList.length+1+max B C+D,?_⟩
  intro a S b u high card range pr bal
  let L:=(2^a+1).primeFactorsList
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  have positive : 0<a := by omega
  have first : L.countP (fun q=>decide (q%24=1)) ≤ max B C := by
    rcases Nat.even_or_odd a with even|oa
    · exact (bC a S high card range pr bal even).trans (le_max_right _ _)
    · exact (bB a S high card range pr bal oa (LeafArithmetic.odd_exponent_bound oa odd pr bal)).trans (le_max_left _ _)
  have second : (if a%4=2 then L.countP (fun q=>decide (q%24=13)) else 0) ≤ D := by
    split_ifs with h
    · exact bD a S high card range pr bal h
    · exact Nat.zero_le _
  have weight:=LeafArithmetic.seed_weight_bound positive odd pr bal
  change L.countP w ≤ c.primeFactorsList.countP w+1 at weight
  have cap : c.primeFactorsList.countP w≤c.primeFactorsList.length:=List.countP_le_length
  have all:=LeafArithmetic.list_residue_bound a positive
  change L.length≤L.countP w+L.countP (fun q=>decide (q%24=1))+
    (if a%4=2 then L.countP (fun q=>decide (q%24=13)) else 0) at all
  have bounds : L.length≤c.primeFactorsList.length+1+max B C+D := by omega
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have hU:U≠0:=Finset.prod_ne_zero_iff.mpr (fun _ _=>by omega)
  have eqU:=OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times positive odd
  change u=(2^a+1)*U at eqU
  rw [eqU] at bal
  exact (LeafArithmetic.seed_count_sandwich positive odd hU pr bal).1.trans bounds

/-- The three graph-free bounds really are necessary: the excess prime
multiplicity of the seed above the number of registered roots is at most
the number of prime factors of the fixed core, counted with multiplicity. -/
theorem bounds_necessary (full : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1) : H1 ∧ H2 ∧ H3 := by
  have get (c : ℕ) (odd:Odd c) (powerful:∀p∈c.primeFactors,2≤c.factorization p) :
      ∃B : ℕ,∀a : ℕ,∀S : Finset ℕ,
        let b:=2^a*c
        let u:=∏p∈b.primeFactors,(1+p^b.factorization p)
        5≤a → 4≤S.card → S⊆Finset.Icc 3 u → (∀p∈S,p.Prime ∧ ¬p∣b) →
        u*(∏p∈S,(1+p))=2*b*(∏p∈S,p) → (2^a+1).primeFactorsList.length≤B := by
    obtain ⟨K,hK⟩:=full c odd powerful
    refine ⟨K+c.primeFactorsList.length,?_⟩
    intro a S b u high card range pr bal
    have root:=hK a S high card range pr bal
    let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
    have hU:U≠0:=Finset.prod_ne_zero_iff.mpr (fun _ _=>by omega)
    have eqU:=OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times (by omega : 0<a) odd
    change u=(2^a+1)*U at eqU
    rw [eqU] at bal
    exact (LeafArithmetic.seed_count_sandwich (by omega : 0<a) odd hU pr bal).2.trans (Nat.add_le_add_right root _)
  refine ⟨?_,?_,?_⟩ <;> intro c odd powerful <;> obtain ⟨B,b⟩:=get c odd powerful <;>
    refine ⟨B,?_⟩
  · intro a S v u ha hs hi pr bal _ _
    exact List.countP_le_length.trans (b a S ha hs hi pr bal)
  · intro a S v u ha hs hi pr bal _
    exact List.countP_le_length.trans (b a S ha hs hi pr bal)
  · intro a S v u ha hs hi pr bal _
    exact List.countP_le_length.trans (b a S ha hs hi pr bal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2
