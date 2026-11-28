import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! In the 65537 branch with 19423 present, separate exactly two repeated odd
primes from three or more. With two, let y be the prime besides 65537. For
a terminal prime p, the quotients (p+1)/(2y) and their doubles are disjoint
because p is 1 modulo 3. A smooth-number reciprocal bound then sharpens the
range of y. If y is at least 350000, excluding the first eleven dyadic
shifts leaves too little mass to attain the unitary divisor ratio. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace Partner
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)

theorem sourceCharge (T A : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y≠2)
    (apr : ∀r∈A,r.Prime) (big : ∀r∈A,7933≤r) (card : A.card≤55)
    (res : ∀p∈T,p%3=1) (odd : ∀p∈T,p%2=1) (hit : ∀p∈T,y∣p+1)
    (allowed : ∀p∈T,∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A)) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ (34/25)*(1/(y:ℚ)) ∧
    (y%3=2 → (∑p∈T,2/((p:ℚ)+1)) ≤ (52/75)*(1/(y:ℚ))) ∧
    ((∀p∈T,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) →
      (∑p∈T,2/((p:ℚ)+1))≤(1049/38400)*(1/(y:ℚ))) := by
  classical
  let u (p : ℕ) := (p+1)/(2*y)
  have eq (p : ℕ) (hp : p∈T) : (2*y)*u p=p+1 := by
    apply Nat.mul_div_cancel'
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => y2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp d).symm)
    exact cp.mul_dvd_of_dvd_of_dvd (by have := odd p hp; omega) (hit p hp)
  have inj : Set.InjOn u T := by
    intro p hp q hq e
    have h := congrArg (fun t => (2*y)*t) e
    simpa only [eq p hp,eq q hq,Nat.add_right_cancel_iff] using h
  have pr {r : ℕ} (hr : r∈insert 2 (insert 223 A)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · norm_num
    exact apr r h
  have smooth (v : ℕ) (hv : v∈T.image u) : v≠0 ∧
      ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have e := eq p hp
    refine ⟨?_,fun r rp d => allowed p hp r rp (e ▸ dvd_mul_of_dvd_right d _)⟩
    intro h
    rw [h,mul_zero] at e
    omega
  let U := T.image u
  let V := U.image (2*·)
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro t hu hv
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq,eq'⟩ := Finset.mem_image.mp hw
    have h : p+1=2*(q+1) := by
      rw [←eq p hp,←eq q hq,ep,←e,←eq']
      ring
    have rp := res p hp
    have rq := res q hq
    omega
  have uv (v : ℕ) (h : v∈U∪V) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    rcases Finset.mem_union.mp h with h|h
    · exact smooth v h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    have sw := smooth w hw
    refine ⟨Nat.mul_ne_zero (by decide) sw.1,?_⟩
    intro r hp d
    rcases hp.dvd_mul.mp d with d|d
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
    · exact sw.2 r hp d
  have total : (∑w∈U∪V,1/(w:ℚ)) = (3/2)*(∑w∈U,1/(w:ℚ)) := by
    have vinj : Set.InjOn (fun w : ℕ => 2*w) U := by
      intro a ha b hb e
      change 2*a=2*b at e
      omega
    have vs : (∑w∈V,1/(w:ℚ)) = (1/2)*(∑w∈U,1/(w:ℚ)) := by
      dsimp only [V]
      rw [Finset.sum_image vinj,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      push_cast
      ring
    rw [Finset.sum_union disj,vs]
    ring
  have bound := (smooth_recip (insert 2 (insert 223 A)) (fun _ h=>pr h) (U∪V) uv).trans (ordinaryEuler A big card)
  rw [total] at bound
  have bound2 (hy : y%3=2) : (∑w∈U,1/(w:ℚ))≤52/75 := by
    have omitted : 1∉U∪V := by
      intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
        have f := eq p hp
        rw [e,mul_one] at f
        have rp := res p hp
        omega
      · obtain ⟨w,_,h⟩ := Finset.mem_image.mp h
        omega
    have extra (x : ℕ) (h : x∈insert 1 (U∪V)) :
        x≠0 ∧ ∀r : ℕ,r.Prime → r∣x → r∈insert 2 (insert 223 A) := by
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
      exact uv x h
    have e := (smooth_recip (insert 2 (insert 223 A)) (fun _ h => pr h) _ extra).trans (ordinaryEuler A big card)
    rw [Finset.sum_insert omitted,total] at e
    norm_num only [Nat.cast_one,div_one] at e
    linarith
  have bound3 (missing : ∀p∈T,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) : (∑w∈U,1/(w:ℚ))≤1049/38400 := by
    let M : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024,2048]
    let ds : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024]
    let C := ds.toFinset
    have disjC : Disjoint C (U∪V) := by
      apply Finset.disjoint_left.mpr
      intro v hc hv
      have hd : v∈ds := List.mem_toFinset.mp hc
      rcases Finset.mem_union.mp hv with h|h
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
        have inM := (show ∀d∈ds,2*d∈M by decide) v hd
        apply missing p hp _ inM
        rw [←eq p hp,e]
        ring
      · obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
        obtain ⟨p,hp,d⟩ := Finset.mem_image.mp hw
        apply missing p hp _ ((show ∀d∈ds,d∈M by decide) v hd)
        rw [←eq p hp,d,←e]
        ring
    have cv (v : ℕ) (h : v∈C) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
      have power := (show ∀d∈ds, ∃k∈List.range 11,d=2^k by decide) v (List.mem_toFinset.mp h)
      obtain ⟨k,_,rfl⟩ := power
      refine ⟨pow_ne_zero _ (by decide),?_⟩
      intro t ht d
      exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow d)))
    have allData (v : ℕ) (hv : v∈C∪(U∪V)) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
      rcases Finset.mem_union.mp hv with h|h
      · exact cv v h
      · exact uv v h
    have bound := (smooth_recip (insert 2 (insert 223 A)) (fun _ h=>pr h) _ allData).trans (ordinaryEuler A big card)
    have value : (∑v∈C,1/(v:ℚ))=2047/1024 := by
      change (∑v∈({1,2,4,8,16,32,64,128,256,512,1024}:Finset ℕ),1/(v:ℚ))=_
      norm_num [Finset.sum_insert]
    rw [Finset.sum_union disjC,value,total] at bound
    linarith only [bound]
  have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=1/(y:ℚ)*(1/(u p:ℚ)) := by
    have eql : 2*(y:ℚ)*(u p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
    rw [←eql]; ring
  have equal : (∑p∈T,2/((p:ℚ)+1))=(∑w∈U,1/(w:ℚ))*(1/(y:ℚ)) := by
    rw [mul_comm]
    change _=(1/(y:ℚ))*(∑v∈T.image u,1/(v:ℚ))
    rw [Finset.sum_image inj,Finset.mul_sum]
    exact Finset.sum_congr rfl term
  rw [equal]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith only [bound]) (by positivity)
  · exact ⟨fun h => mul_le_mul_of_nonneg_right (bound2 h) (by positivity),
      fun h => mul_le_mul_of_nonneg_right (bound3 h) (by positivity)⟩

theorem sourceForestTail (P F A : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (_yz : y≠65537)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (y2 : y≠2) (apr : ∀r∈A,r.Prime) (abig : ∀r∈A,7933≤r) (acard : A.card≤55)
    (leafLarge : ∀p∈P,(∀r∈P, ¬r∣p+1) → ¬y∣p+1 → B<p)
    (leafAllowed : ∀p∈P,(∀r∈P, ¬r∣p+1) → ∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (res : ∀p∈P,p%3=1) {c : ℚ} (cs : ((34/25≤c ∨ (y%3=2 ∧ 52/75≤c)) ∨ ((∀p∈P,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) ∧ 1049/38400≤c)))
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573) + c*(1/(y:ℚ)) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let D := L.filter (fun p => y∣p+1)
  let U := L \ D
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU : U⊆L := Finset.sdiff_subset
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈U) : B<p := by
    obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hp
    exact leafLarge p (sL hpL) (noChild hpL) (fun dv => nD (Finset.mem_filter.mpr ⟨hpL,dv⟩))
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans (sU.trans sL)) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast high (sK hp)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sU (sH hp))
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=65537 ∨ r=1048573 := by
    obtain ⟨hpU,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp (sU hpU)
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · subst r
      obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hpU
      exact (nD (Finset.mem_filter.mpr ⟨hpL,d⟩)).elim
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpU,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 65537)
    (by norm_num : Nat.Prime 1048573) (by decide)
    (fun p hp => high (sH hp))
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (65537:ℚ)-1=65536 by norm_num,show (1048573:ℚ)-1=1048572 by norm_num] at charge
  have hitParts := sourceCharge D A yp y2 apr abig acard
    (fun p hp => res p (sL (sD hp)))
    (fun p hp => (data p (sL (sD hp))).1.eq_two_or_odd.resolve_left (data p (sL (sD hp))).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p hp => leafAllowed p (sL (sD hp)) (noChild (sD hp)))
  have hitCharge : (∑p∈D,2/((p:ℚ)+1))≤c*(1/(y:ℚ)) := by
    rcases cs with (h|⟨mod,le⟩)|⟨absent,le⟩
    · exact hitParts.1.trans (mul_le_mul_of_nonneg_right h (by positivity))
    · exact (hitParts.2.1 mod).trans (mul_le_mul_of_nonneg_right le (by positivity))
    · exact (hitParts.2.2 (fun p hp => absent p (sL (sD hp)))).trans (mul_le_mul_of_nonneg_right le (by positivity))
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈U,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    have rest : (∑p∈U,2/((p:ℚ)+1)) + (∑p∈D,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sD
    rw [←rest,←split]
    linarith only [charge,kcharge,hitCharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2
        (data p (sI hp)).1 (data p (sI hp)).2 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

set_option maxHeartbeats 800000 in
theorem sourceWindowConstraints {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (hz : 2≤n.factorization 65537) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 40422<y) (yz : y≠65537)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (length : opts.length≤51)
    (gap : ∀p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: opts) →
      (∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈opts)
    {c : ℚ} (cs : ((34/25≤c ∨ (y%3=2 ∧ 52/75≤c)) ∨ ((∀p∈n.primeFactors,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) ∧ 1049/38400≤c)))
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+c*(1/(y:ℚ))≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F)
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤19423 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,n2,nz,ny,_⟩ := pdata h
      exact ⟨mem,n2,nz,ny⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : p∈P∪F := by
    by_cases knownF : p∈F
    · exact Finset.mem_union_right _ knownF
    exact pMem (Finset.mem_filter.mpr ⟨hp,p2,pz,py,knownF⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  let slots : List ℕ := [223,7933,19423]
  have spent : ∀r∈core,r∉slots → ∃t∈core,r∣t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim
  have openSlot {p r : ℕ} (hp : p∈P) (hr : r∈C) (d : r∣p+1) : r∈slots := by
    by_contra bad
    obtain ⟨t,ht,dr⟩ := spent r (List.mem_toFinset.mp hr) bad
    have htC : t∈C := List.mem_toFinset.mpr ht
    obtain ⟨rm,r2,rz,ry⟩ := ordinary (cMem hr)
    have pr := (Nat.mem_primeFactors.mp rm).1
    have eq := pairOddCollision hn (pdata hp).1 (cdata htC).1 (by simp [expo (pMem hp)])
      (by simp [expo (cMem htC)]) (cp pr r2) (simple r pr r2 rz ry) d dr
    exact (pdata hp).2.2.2.2 (eq ▸ Finset.mem_union_left _ htC)
  have divCover (p : ℕ) (hp : p∈P) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
      r=65537 ∨ r=y ∨ r∈P∪F := by
    by_cases z : r=65537
    · exact Or.inl z
    by_cases e : r=y
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) pr r2 dv) r2 z e))
  have leafOpts {p : ℕ} (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      {r : ℕ} (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r=65537 ∨ r=y ∨ r∈slots++opts := by
    rcases divCover p hp r pr r2 dv with z|e|h
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    rcases Finset.mem_union.mp h with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Or.inr (List.mem_append_left opts (openSlot hp h dv)))
    · exact Or.inr (Or.inr (List.mem_append_right slots (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  let names : List ℕ := [7933,19423,65537,y]++opts
  let A := names.toFinset.filter (·∈n.primeFactors)
  have ap (r : ℕ) (hr : r∈A) := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).2).1
  have abig (r : ℕ) (hr : r∈A) : 7933≤r := by
    rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1) with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · have := (opt r h).1; omega
  have acard : A.card≤55 := by
    have le : A.card≤names.length := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) names.toFinset)).trans names.toFinset_card_le
    have len : names.length=4+opts.length := by simp [names]; omega
    clear * - le len length
    omega
  have lowerP {p : ℕ} (hp : p∈P) : 49468≤p := by
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    by_contra! low
    exact pf (Finset.mem_union_left _ (List.mem_toFinset.mpr (gap p pr p2 dv (simple p pr p2 pz py) low)))
  have resP {p : ℕ} (hp : p∈P) : p%3=1 := by
    have lo := lowerP hp
    have pr := (Nat.mem_primeFactors.mp (pdata hp).1).1
    have np : ¬3∣p := by intro d; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega
    have ns : ¬3∣p+1 := fun d => (show (3:ℕ)∉slots by decide) (openSlot hp (show 3∈C by decide) d)
    omega
  have sufficient (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1) (miss : ¬y∣p+1) : B<p := by
    by_contra! bound
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo := lowerP hp
    have residue := resP hp
    have inL := window p pr (by omega) bound residue (by
      intro r rpr r2 d
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl rz))
      · exact (miss (ry ▸ d)).elim
      rcases List.mem_append.mp rs with h|h
      · exact List.mem_append_left (65537::opts) h
      · exact List.mem_append_right slots (List.mem_cons_of_mem _ h)) (by
      intro q hq q2 qz ds
      by_cases qy : q=y
      · subst q; exact miss ((dvd_pow_self y (by decide : 2≠0)).trans ds)
      exact simple q hq q2 qz qy (component_divisor hn pr dv ((cp hq q2).pow_left 2)
        (by simpa only [expo (pMem hp),pow_one] using ds)))
    exact pf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,pm⟩))
  have allowed (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      (r : ℕ) (rpr : r.Prime) (d : r∣p+1) : r∈insert 2 (insert 223 A) := by
    by_cases r2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl r2)
    by_cases rc : r=223
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rc))
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    have inNames : r∈names := by
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_left opts (by simp [rz])
      · exact List.mem_append_left opts (by simp [ry])
      rcases List.mem_append.mp rs with rs|rs
      · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at rs
        rcases rs with bad|h|h
        · exact (rc bad).elim
        · exact List.mem_append_left opts (by simp [h])
        · exact List.mem_append_left opts (by simp [h])
      · exact List.mem_append_right _ rs
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inNames,succDiv (pdata hp).1 (by simp [expo (pMem hp)]) rpr r2 d⟩
  have tail := sourceForestTail P F A yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1⟩) fcard
    divCover
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) (by omega) ap abig acard sufficient allowed (fun _ h => resP h) (by
      rcases cs with rate|⟨absent,le⟩
      · exact Or.inl rate
      · exact Or.inr ⟨fun p hp => absent p (pdata hp).1,le⟩) budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf (by norm_num : Nat.Prime 65537) (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert 65537 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=65537
      · exact Or.inr (Or.inl z)
      by_cases u : p=y
      · exact Or.inr (Or.inr (Or.inl u))
      exact Or.inr (Or.inr (Or.inr (cover hp t z u)))
    · rintro (rfl|rfl|rfl|h)
      · exact tmem
      · exact zmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have noZ : 65537∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert 65537 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := Finset.disjoint_left.mpr (fun _ hp => (pdata hp).2.2.2.2)
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noZ,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=68719476736/34360432957 from coreRatioValue] at bal
  have exactG : f 2*f 65537*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one 65537)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound (by norm_num : Nat.Prime 65537) hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one 65537)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f 65537*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f 65537*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f 65537*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

set_option maxHeartbeats 1000000 in
theorem partnerByResidue {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hz : 65537∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (pair : S.card=2) (hy : y∈S) (yz : y≠65537) : y<17000000 ∧ (y%3=2 → y<8500000) := by
  suffices ex : 8500000≤y →
      (∃c : ℚ,(34/25≤c ∨ (y%3=2 ∧ 52/75≤c)) ∧ c*(1/(y:ℚ))≤816/10000000000) → False by
    constructor
    · by_contra! large
      refine ex (by omega) ⟨34/25,Or.inl le_rfl,?_⟩
      have lower : (17000000:ℚ)≤y := by exact_mod_cast large
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<17000000) lower
      linarith only [h]
    · intro mod
      by_contra! large
      refine ex large ⟨52/75,Or.inr ⟨mod,le_rfl⟩,?_⟩
      have lower : (8500000:ℚ)≤y := by exact_mod_cast large
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8500000) lower
      linarith only [h]
  intro large ⟨c,cs,hit⟩
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,e⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨yz,hy⟩
  rw [e,Finset.mem_singleton] at hyE
  subst u
  have mass := otherRepeatedMass hn hS hz known ha gap
  rw [e,Finset.sum_singleton] at mass
  have ypos : (0:ℚ)<y := by exact_mod_cast yp.pos
  have lt := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000000000) ypos).mp mass
  have ycap : y<1000000000 := by exact_mod_cast (by linarith : (y:ℚ)<1000000000)
  have excluded := noListedPartner hn hS hz known ha gap pair hy yz
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := fun h => excluded ((show ∀p∈opts,p<1000000000 → p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) by decide) y h ycap)
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have er := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,sq⟩⟩
    rw [e,Finset.mem_singleton] at er
    exact ry er
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have za := (hS 65537).mp hz
  have ez := (za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have ey := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have yl : (8500000:ℚ)≤y := by exact_mod_cast large
  have i2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<(8500000:ℚ)^2) (pow_le_pow_left₀ (by norm_num) yl 2)
  have budget : 2*((10+opts.length:ℕ):ℚ)/64000000001+12/64000000001+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+c*(1/(y:ℚ))≤84/1000000000 := by
    rw [show opts.length=43 by decide]
    norm_num at hit ⊢
    linarith only [hit]
  have floorCheck : (10000201301987:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-84/1000000000) := by
    norm_num at i2 ⊢
    linarith only [i2]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := sourceWindowConstraints opts hn en2 ez yp ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 (Or.inl cs) (b:=84/1000000000)
    (by simpa only [Nat.cast_ofNat,show (64000000000:ℚ)+1=64000000001 by norm_num] using budget) (by norm_num) floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

set_option maxHeartbeats 1000000 in
theorem forcedDyadicPrime {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (hz : 65537∈S)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (pair : S.card=2) (hy : y∈S) (yz : y≠65537) (large : 350000≤y) :
    ∃p∈n.primeFactors, ∃m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1=m*y := by
  by_contra! missing
  obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
  have cnt : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
  obtain ⟨u,e⟩ := Finset.card_eq_one.mp cnt
  have hyE := Finset.mem_erase.mpr ⟨yz,hy⟩
  rw [e,Finset.mem_singleton] at hyE
  subst u
  have mass := otherRepeatedMass hn hS hz known ha gap
  rw [e,Finset.sum_singleton] at mass
  have ypos : (0:ℚ)<y := by exact_mod_cast yp.pos
  have lt := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000000000) ypos).mp mass
  have ycap : y<1000000000 := by exact_mod_cast (by linarith : (y:ℚ)<1000000000)
  have excluded := noListedPartner hn hS hz known ha gap pair hy yz
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := fun h => excluded ((show ∀p∈opts,p<1000000000 → p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) by decide) y h ycap)
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have er := Finset.mem_erase.mpr ⟨rz,(hS r).mpr ⟨pr,r2,sq⟩⟩
    rw [e,Finset.mem_singleton] at er
    exact ry er
  have nn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have za := (hS 65537).mp hz
  have ez := (za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have ey := (yp.pow_dvd_iff_le_factorization nn).mp ysq
  have en2 : 48≤n.factorization 2 := by simpa [Nat.factorization_def _ Nat.prime_two] using ha
  have narrow (q : ℕ) (pr : q.Prime) (n2 : q≠2) (d : q∣n) (sq : ¬q^2∣n) (ub : q<49468) :
      q∈([3,5,7,19,31,223,607,3967,7933,19423]: List ℕ) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using (gap q pr d sq ub).resolve_left n2
  have yl : (350000:ℚ)≤y := by exact_mod_cast large
  have i1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<350000) yl
  have i2 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<(350000:ℚ)^2) (pow_le_pow_left₀ (by norm_num) yl 2)
  have budget : 2*((10+opts.length:ℕ):ℚ)/64000000001+12/64000000001+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+(1049/38400)*(1/(y:ℚ))≤84/1000000000 := by
    rw [show opts.length=43 by decide]
    norm_num at i1 ⊢
    linarith
  have floorCheck : (10000201301987:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-84/1000000000) := by
    norm_num at i2 ⊢
    linarith only [i2]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := sourceWindowConstraints opts hn en2 ez yp ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 (Or.inr ⟨missing,le_rfl⟩) (b:=84/1000000000)
    (by simpa only [Nat.cast_ofNat,show (64000000000:ℚ)+1=64000000001 by norm_num] using budget) (by norm_num) floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

end Partner

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    ∀ y ∈ S, y ≠ 65537 → S = {65537,y} →
    40423 ≤ y → y < 17000000 → (y % 3 = 2 → y < 8500000) →
    Even (n.factorization y) → y ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000 ≤ y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ), p+1=m*y) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    3 ≤ S.card → S.card ≤ 121 →
    (1:ℚ)/1000000000 < (∑ p ∈ S.erase 65537, 1/(p:ℚ)) →
    (∃ p ∈ S, p ≠ 65537 ∧ 40423 ≤ p ∧ p < 1000000000*(S.card-1) ∧ p < 120000000000) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget card upper mass witness prior
  specialize hA n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget
  specialize hB n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget
  by_cases pair : S.card=2
  · obtain ⟨y,hy,yz,ylo,_,_⟩ := witness
    have hz := (hS 65537).mpr ⟨by norm_num,by decide,Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2≤16) hpow⟩
    have count : (S.erase 65537).card=1 := by rw [Finset.card_erase_of_mem hz,pair]
    obtain ⟨u,eq⟩ := Finset.card_eq_one.mp count
    have member := Finset.mem_erase.mpr ⟨yz,hy⟩
    rw [eq,Finset.mem_singleton] at member
    subst u
    have exactSet : S={65537,y} := by rw [←Finset.insert_erase hz,eq]
    have known : ∀t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),t∣n := by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    obtain ⟨ub,mod⟩ := Partner.partnerByResidue hn hS hz known h48 hgap pair hy yz
    have proved := prior pair y hy
    refine (hA y hy yz exactSet ylo ub mod proved.1 proved.2.2 ?_).trans (le_max_left _ _)
    intro large
    obtain ⟨p,hp,m,hm,eq⟩ := Partner.forcedDyadicPrime hn hS hz known h48 hgap pair hy yz large
    refine ⟨p,hp,m,?_,eq⟩
    rcases List.mem_cons.mp hm with hm|hm
    · subst m
      rw [one_mul] at eq
      have po := (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd
      have yd := (hS y).mp hy
      have yo := yd.1.eq_two_or_odd.resolve_left yd.2.1
      clear * - po yo eq large
      omega
    · exact hm
  · have atLeast : 3≤S.card := by clear * - card pair; omega
    exact (hB atLeast upper mass witness).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
