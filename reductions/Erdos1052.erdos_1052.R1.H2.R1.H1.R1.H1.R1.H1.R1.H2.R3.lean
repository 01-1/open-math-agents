import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @drdedge

/-! The balanced support forced by 13, 1291 and 10663 cannot be completed
when the exponent of 2 is at least 30. The known factors 547, 137 and 23
come from 3^7+1. Cancelling the full thirteen-prime set leaves the odd
factor 3*13*1291*10663, which is squarefree. Each of these four primes
therefore supplies at most one terminal. A finite check bounds the terminal
weights, and the Graham tail bound handles the remaining Mersenne terminals.

The exact near equality is recorded in Left to Solve note #206797. Note
#210314 gives a lower bound on the first extra prime. This proof derives
the bounds it needs directly and uses the path lemmas from the ancestor. -/

namespace NearSupportCheck
open Finset

/-- The shape of a first new uncharged prime below 2^24 leaves eleven
numerical candidates. Each has an explicit proper prime divisor. -/
theorem first_new {q k u : ℕ}
    (hp : q.Prime) (big : 1130000 ≤ q) (res : q%3 = 1)
    (hu : u ∈ (({13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i)))
    (eq : q+1 = 2^k*u) : 2^24 ≤ q := by
  by_contra! small
  have pos : 0<u := by
    by_contra! h
    have e : u = 0 := by omega
    simp [e] at eq
  have kb : k<25 := by
    by_contra! h
    have pow := Nat.pow_le_pow_right (by decide : 0<2) h
    have t : 2^k ≤ 2^k*u := Nat.le_mul_of_pos_right _ pos
    norm_num at pow small
    omega
  let allowed := (({13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i))
  let candidates : Finset ℕ := {2097151,8388607,1703935,6815743,2643967,10575871,1364863,5459455,2148223,8592895,4435807}
  have enumeration : ∀ j : Fin 25, ∀ x ∈ allowed,
      let y := 2^(j:ℕ)*x-1
      1130000 ≤ y → y<2^24 → y%3 = 1 → y ∈ candidates := by decide +kernel
  have compos : ∀ y ∈ candidates, ¬Nat.Prime y := by
    intro y hy
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have eq' : 2^k*u-1 = q := by omega
  have enumerated := enumeration ⟨k,kb⟩ u hu
  dsimp only at enumerated
  rw [eq'] at enumerated
  exact compos q (enumerated big small res) hp

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

lemma strip_profile {a : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^7*∏ p ∈ P,p)
    (sub : ({5,7,11,13,17,19,23,31,43,137,547,1291,10663}:Finset ℕ) ⊆ P) :
    let Q := P \ {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
    (2^a+1)*1073741824*(∏ p ∈ Q, (p+1)) = 2^(a+1)*536871387*∏ p ∈ Q,p := by
  intro Q
  let I : Finset ℕ := {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
  have e := balance
  rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at e
  change (2^a+1)*(1+3^7)*((∏ p ∈ Q, (p+1))*(∏p ∈ I, (p+1))) = 2^(a+1)*3^7*((∏p ∈ Q,p)*(∏p ∈ I,p)) at e
  have t : (∏p ∈ I, (p+1)) = 102213723978557722460160 := by decide +kernel
  have u : (∏p ∈ I,p) = 51130275705355694642795 := by decide +kernel
  rw [t,u] at e
  apply Nat.eq_of_mul_eq_mul_left (n:=208284359485920795) (by decide)
  linear_combination e

lemma outer_floor {a : ℕ} {Q : Finset ℕ} (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏ p ∈ Q, (p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p)
    {q : ℕ} (hq : q ∈ Q) : 1130000 ≤ q := by
  have pos : 0 < ∏ p ∈ Q.erase q,p := Finset.prod_pos (fun i hi => (pr i (Finset.mem_of_mem_erase hi)).1.pos)
  have le : ∏ p ∈ Q.erase q,p ≤ ∏ p ∈ Q.erase q, (p+1) :=
    Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  rw [← Finset.mul_prod_erase Q (fun p : ℕ => p+1) hq,←Finset.mul_prod_erase Q (fun p : ℕ => p) hq,pow_succ] at E
  have v : (2^a * (1073741824*(q+1))) * (∏p ∈ Q.erase q,p) ≤ 
      (2^a * (2*536871387*q)) * (∏p ∈ Q.erase q,p) := by
    calc
      _ ≤ ((2^a+1)*1073741824*(q+1)) * (∏p ∈ Q.erase q, (p+1)) :=
        Nat.mul_le_mul (by nlinarith) le
      _ = _ := by linear_combination E
  have t := Nat.le_of_mul_le_mul_right v pos
  have u := Nat.le_of_mul_le_mul_left t (by positivity)
  omega

/-- The residual odd kernel is squarefree and is disjoint from the simple primes. -/
lemma endpoint_unique {a : ℕ} {Q : Finset ℕ} (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏ p ∈ Q, (p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p)
    {c : ℕ} (hc : c ∈ ({3,13,1291,10663}:Finset ℕ)) :
    (¬ c*c ∣ ∏p ∈ Q, (p+1)) ∧ 
    (∀q ∈ Q,∀r ∈ Q,c ∣ q+1 → c ∣ r+1 → q = r) := by
  have cp : c.Prime := by
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> norm_num
  have bounds : c ≠ 2 ∧ c<1130000 := by
    simp only [mem_insert,mem_singleton] at hc; omega
  have co : c.Coprime ((2^(a+1))*(∏p ∈ Q,p)) :=
    (((Nat.coprime_primes cp Nat.prime_two).mpr bounds.1).pow_right _).mul_right
      (Nat.coprime_prod_right_iff.mpr (fun p hp => (Nat.coprime_primes cp (pr p hp).1).mpr
        (by have t := outer_floor pr E hp; clear * - bounds t; omega)))
  have no : ¬ c*c ∣ 536871387 := by
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  have sq : ¬ c*c ∣ ∏p ∈ Q, (p+1) := by
    intro d
    have all := d.trans (dvd_mul_left (∏ p ∈ Q, (p+1)) ((2^a+1)*1073741824))
    rw [E,mul_right_comm (2^(a+1))] at all
    exact no ((co.mul_left co).dvd_of_dvd_mul_left all)
  refine ⟨sq,?_⟩
  intro q hq r hr dq dr
  by_contra ne
  have sub : ({q,r}:Finset ℕ) ⊆ Q := by simp [insert_subset_iff,hq,hr]
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x+1) sub
  rw [prod_pair ne] at both
  exact sq ((mul_dvd_mul dq dr).trans both)

end NearSupportCheck

namespace NearSupportCheck
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

-- If the odd part uses 3, this finite search bounds the whole path weight.
lemma charged_floor {q k u : ℕ} (hp : q.Prime) (floor : 1130000 ≤ q)
    (hu : u ∈ (({3,13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i)))
    (eq : q+1 = 2^k*u) : 4094591 ≤ q := by
  by_contra! small
  have pos : 0<u := by
    by_contra! h
    have e : u = 0 := by omega
    simp [e] at eq
  have kb : k<22 := by
    by_contra! h
    have pow := Nat.pow_le_pow_right (by decide : 0<2) h
    have t := Nat.le_mul_of_pos_right (2^k) pos
    norm_num at pow
    omega
  let A := (({3,13,1291,10663}:Finset ℕ).powerset.image (fun t => ∏ i ∈ t,i))
  let C : Finset ℕ := {1277951,1321983,1364863,1572863,1611167,1663427,1703935,1982975,2047295,2097151,2148223,2217903,2555903,2643967,2729727,3145727,3222335,3326855,3407871,3965951}
  have sieve : ∀ j : Fin 22, ∀ x ∈ A, let y := 2^(j:ℕ)*x-1
      1130000 ≤ y → y<4094591 → y ∈ C := by decide +kernel
  have composite : ∀ p ∈ C, ¬Nat.Prime p := by
    intro p h
    simp only [C,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have e := sieve ⟨k,kb⟩ u hu
  dsimp only at e
  rw [show 2^k*u-1 = q by omega] at e
  exact composite q (e floor small) hp

lemma leaf_arithmetic {a : ℕ} {Q : Finset ℕ} (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏p ∈ Q,(p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p)
    {q : ℕ} (hq : q ∈ Q)
    (leaf : ∀c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3,13,1291,10663}:Finset ℕ)) :
    (4094591 ≤ q) ∧ (¬3 ∣ q+1 → 2^24 ≤ q ∧ 
      ((∃k : ℕ,q+1 = 2^k) ∨ ∃c ∈ ({13,1291,10663}:Finset ℕ),c ∣ q+1)) := by
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show q+1 ≠ 0 by omega)
  have du : u ∣ q+1 := eq ▸ dvd_mul_left _ _
  have excl : ¬2 ∣ u := odd.not_two_dvd_nat
  have inc : u.primeFactors ⊆ ({3,13,1291,10663}:Finset ℕ) := by
    intro c hc
    obtain ⟨cp,dc,_⟩ := Nat.mem_primeFactors.mp hc
    exact leaf c cp (fun e => excl (e ▸ dc)) (dc.trans du)
  have sq : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro c cp dd
    have d : c ∣ u := (dvd_mul_right _ _).trans dd
    have cu := Nat.mem_primeFactors.mpr ⟨cp,d,fun z => excl (by rw [z]; exact dvd_zero _)⟩
    exact (endpoint_unique pr E (inc cu)).1 ((dd.trans du).trans (Finset.dvd_prod_of_mem (fun p => p+1) hq))
  have shape {B : Finset ℕ} (ss : u.primeFactors ⊆ B) :
      u ∈ B.powerset.image (fun t => ∏ i ∈ t,i) :=
    mem_image.mpr ⟨_,mem_powerset.mpr ss,Nat.prod_primeFactors_of_squarefree sq⟩
  have f := outer_floor pr E hq
  refine ⟨charged_floor (pr q hq).1 f (shape inc) eq,?_⟩
  intro h3
  have inc' : u.primeFactors ⊆ ({13,1291,10663}:Finset ℕ) := by
    intro c hc
    rcases mem_insert.mp (inc hc) with e|h
    · exact (h3 (e ▸ (Nat.dvd_of_mem_primeFactors hc).trans du)).elim
    · exact h
  have q3 : q ≠ 3 := by omega
  have nd : ¬3 ∣ q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp d).symm
  refine ⟨first_new (pr q hq).1 f (by clear * - h3 nd; omega) (shape inc') eq,?_⟩
  by_cases hu : u = 1
  · exact Or.inl ⟨k,by simpa [hu] using eq⟩
  · have hc := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hu,Nat.minFac_dvd u,fun z => excl (by rw [z]; exact dvd_zero _)⟩
    exact Or.inr ⟨_,inc' hc,(Nat.minFac_dvd u).trans du⟩

lemma high_mersenne {q k : ℕ} (hp : q.Prime) (eq : q+1 = 2^k) (floor : 2^24 ≤ q) : 536870911 ≤ q := by
  have large : 25 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ 24 by omega)
    omega
  have kp : k.Prime := (Nat.prime_of_pow_sub_one_prime (by omega : k ≠ 1)
    (show (2^k-1).Prime by rwa [←eq, Nat.add_sub_cancel])).2
  have more : 29 ≤ k := by by_contra! h; interval_cases k <;> norm_num at kp
  have := Nat.pow_le_pow_right (by decide : 0<2) more
  norm_num at this
  omega

end NearSupportCheck

namespace NearSupportCheck
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- No completion of the residual balance can occur once the dyadic exponent
is at least 30. The three odd endpoints and the single available factor of
three bound all finite-chain contributions. -/
theorem no_residual {a : ℕ} {Q : Finset ℕ} (ha : 30 ≤ a)
    (pr : ∀p ∈ Q,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*1073741824*(∏p ∈ Q,(p+1)) = 2^(a+1)*536871387*∏p ∈ Q,p) : False := by
  classical
  let N : Finset ℕ := {3,13,1291,10663}
  let F : Finset ℕ := {13,1291,10663}
  let w := fun p : ℕ => ((p:ℚ)+1)/(p-1)
  have hk : ∀c : ℕ, c.Prime → c ∣ 536871387 → c ∈ N := by
    intro c hp d
    rw [show 536871387 = 3*(13*(1291*10663)) by decide] at d
    simp only [N,mem_insert,mem_singleton]
    rcases hp.dvd_mul.mp d with h | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
    rcases hp.dvd_mul.mp d with h | d
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    rcases hp.dvd_mul.mp d with h | h
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
  obtain ⟨L,sub,leaf,lower⟩ := master_gen pr hk (by decide) E w
    (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun p _ c _ _ _ ne => (ne rfl).elim)
  have geom (p) (hp : p ∈ L) := leaf_arithmetic pr E (sub hp) (leaf p hp)
  have non (p) (hp : p ∈ L) : 0 ≤ w p := B_nonneg (pr p (sub hp)).1.one_le
  let S := L.filter (fun p => 3 ∣ p+1)
  let T := L.filter (fun p => ¬3 ∣ p+1)
  let M := T.filter (fun p => ∃ k : ℕ,p+1 = 2^k)
  let B := T.filter (fun p => ¬ ∃ k : ℕ,p+1 = 2^k)
  have memS {p} (hp:p ∈ S) := (mem_filter.mp hp : p ∈ L ∧ 3 ∣ p+1)
  have memT {p} (hp:p ∈ T) := (mem_filter.mp hp : p ∈ L ∧ ¬3 ∣ p+1)
  have memM {p} (hp:p ∈ M) := (mem_filter.mp hp : p ∈ T ∧ ∃ k : ℕ,p+1 = 2^k)
  have memB {p} (hp:p ∈ B) := (mem_filter.mp hp : p ∈ T ∧ ¬∃ k : ℕ,p+1 = 2^k)
  have sizeS : S.card ≤ 1 := Finset.card_le_one.mpr (fun q hq r hr =>
    (endpoint_unique pr E (c:=3) (by decide)).2 q (sub (memS hq).1) r (sub (memS hr).1) (memS hq).2 (memS hr).2)
  have sBound : ∏p ∈ S,w p ≤ (4094592:ℚ)/4094590 := by
    have t := prod_le_pow_of_card (β:=w) (by norm_num : (1:ℚ) ≤ 4094592/4094590)
      (S:=S) (fun p hp => ⟨non p (memS hp).1,
        by simpa [w] using ((B_anti (by decide : 2 ≤ 4094591) (geom p (memS hp).1).1).trans (by norm_num : _ ≤ (4094592:ℚ)/4094590))⟩) sizeS
    simpa using t
  have suppliers (p) (hp:p ∈ B) : ∃c ∈ F,c ∣ p+1 := by
    obtain ⟨ht,nm⟩ := memB hp
    exact ((geom p (memT ht).1).2 (memT ht).2).2.resolve_left nm
  let child (p : ℕ) := if h : p ∈ B then (suppliers p h).choose else 0
  have ds (p) (h:p ∈ B) : child p ∈ F ∧ child p ∣ p+1 := by simpa [child,h] using (suppliers p h).choose_spec
  have sizeB : B.card ≤ 3 := by
    have inj := Finset.card_le_card_of_injOn (s:=B) (t:=F) child (fun q hq => (ds q hq).1) (by
      intro q hq r hr eq
      have fact : child q ∈ ({3,13,1291,10663}:Finset ℕ) := mem_insert_of_mem (ds q hq).1
      exact (endpoint_unique pr E fact).2 q (sub (memT (memB hq).1).1) r (sub (memT (memB hr).1).1)
        (ds q hq).2 (eq ▸ (ds r hr).2))
    exact inj.trans (by decide)
  have bBound : ∏p ∈ B,w p ≤ ((16777217:ℚ)/16777215)^3 := by
    apply prod_le_pow_of_card (by norm_num) _ sizeB
    intro p hp
    have t := memT (memB hp).1
    exact ⟨non p t.1,(B_anti (by decide : 2 ≤ 2^24) ((geom p t.1).2 t.2).1).trans (by norm_num)⟩
  have mBound : ∏p ∈ M,w p ≤ (536870912:ℚ)/536870908 := by
    refine (tail_bound M.card M 536870911 rfl (by decide) ?_ ?_).trans (by norm_num)
    · intro q hq
      obtain ⟨ht,k,eq⟩ := memM hq
      have t := memT ht
      exact high_mersenne (pr q (sub t.1)).1 eq ((geom q t.1).2 t.2).1
    · intro p hp q hq lt
      obtain ⟨i,hi⟩ := (memM hp).2
      obtain ⟨j,hj⟩ := (memM hq).2
      have e : i<j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have t := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega)
      rw [pow_succ,←hi,←hj] at t
      omega
  have split1 : (∏p ∈ S,w p)*(∏p ∈ T,w p)=∏p ∈ L,w p := prod_filter_mul_prod_filter_not .. 
  have split2 : (∏p ∈ M,w p)*(∏p ∈ B,w p)=∏p ∈ T,w p := prod_filter_mul_prod_filter_not .. 
  have sm0 : (0:ℚ) ≤ ∏p ∈ M,w p := prod_nonneg fun p hp => non p (memT (memM hp).1).1
  have sb0 : (0:ℚ) ≤ ∏p ∈ B,w p := prod_nonneg fun p hp => non p (memT (memB hp).1).1
  have pw := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
  have delt := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^30) pw
  rw [←split1,←split2] at lower
  have bound := mul_le_mul sBound (mul_le_mul mBound bBound sb0 (by norm_num)) (mul_nonneg sm0 sb0) (by norm_num)
  have combined := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right delt (1:ℚ))
      (show 0 ≤ (1073741824:ℚ)/536871387 by norm_num)) bound
      (mul_nonneg (prod_nonneg (fun p hp => non p (memS hp).1)) (mul_nonneg sm0 sb0)) (by norm_num)
  have impossible := lower.trans combined
  norm_num at impossible

end NearSupportCheck

namespace NearSupportCheck
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem incompatible_endpoints {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (seven : n.factorization 3 = 7) (large : 30 ≤ padicValNat 2 n)
    (h13 : 13 ∣ n) (h1291 : 1291 ∣ n) (h10663 : 10663 ∣ n) : False := by
  have nn : n ≠ 0 := perfect.2.ne'
  have simple : ∀r ∈ n.primeFactors,r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2 ≤ n.factorization r := fun g => r3 ((kernel r).mp ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at E
  change (2^n.factorization 2+1)*(1+3^7)*(∏p ∈ P,(p+1)) = 2^(n.factorization 2+1)*3^7*∏p ∈ P,p at E
  have F := facts hp (prime_dvd_three_pow (e:=7)) E
  have direct {q : ℕ} (pq:q.Prime) (d:q ∣ n) (n2:q ≠ 2) (n3:q ≠ 3) : q ∈ P := by
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pq,d,nn⟩⟩,by simpa using n3⟩
  have down {p q : ℕ} (pP:p ∈ P) (pq:q.Prime) (n2:q ≠ 2) (n3:q ≠ 3) (d:q ∣ p+1) : q ∈ P :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p13 := direct (by norm_num) h13 (by decide) (by decide)
  have p1291 := direct (by norm_num) h1291 (by decide) (by decide)
  have p10663 := direct (by norm_num) h10663 (by decide) (by decide)
  have p547 : 547 ∈ P := F.2.2.2.2.2.2.1 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := down (q:=137) p547 (by norm_num) (by decide) (by decide) (by decide)
  have p23 := down (q:=23) p137 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p1291 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p1291 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  have p31 := down (q:=31) p10663 (by norm_num) (by decide) (by decide) (by decide)
  have p43 := down (q:=43) p10663 (by norm_num) (by decide) (by decide) (by decide)
  have p11 := down (q:=11) p43 (by norm_num) (by decide) (by decide) (by decide)
  have p7 := down (q:=7) p13 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
  have sub : I ⊆ P := by simp [I,insert_subset_iff,p5,p7,p11,p13,p17,p19,p23,p31,p43,p137,p547,p1291,p10663]
  rw [←Nat.factorization_def n Nat.prime_two] at large
  exact no_residual large (fun p h => hp p (Finset.mem_sdiff.mp h).1) (strip_profile E sub)

end NearSupportCheck

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 
    n.factorization 3 = 7 → 
    262 ≤ padicValNat 2 n → 
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → 
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → 
    (padicValNat 2 n % 2 = 1 → 
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) → 
    (¬1291 ∣ n) → 
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 
    n.factorization 3 = 7 → 
    262 ≤ padicValNat 2 n → 
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → 
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → 
    (padicValNat 2 n % 2 = 1 → 
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) → 
    1291 ∣ n → (¬10663 ∣ n) → 
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 
    n.factorization 3 = 7 → 
    262 ≤ padicValNat 2 n → 
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → 
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → 
    (padicValNat 2 n % 2 = 1 → 
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) → 
    1291 ∣ n → 10663 ∣ n → (¬13 ∣ n) → 
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n perf ker seven hi sieve ferm odd
  by_cases p : 1291 ∣ n
  · by_cases q : 10663 ∣ n
    · have no13 : ¬13 ∣ n := fun d => NearSupportCheck.incompatible_endpoints perf ker seven (le_trans (by decide : 30 ≤ 262) hi) d p q
      exact (hC n perf ker seven hi sieve ferm odd p q no13).trans ((le_max_right B C).trans (le_max_right A _))
    · exact (hB n perf ker seven hi sieve ferm odd p q).trans ((le_max_left B C).trans (le_max_right A _))
  · exact (hA n perf ker seven hi sieve ferm odd p).trans (le_max_left A _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3
