import FormalConjectures.ErdosProblems.«1142»
import Mathlib
/-! An exact finite-sieve criterion for Erdős 1142.

At prime cutoff B, inspect every required positive shift n−2^k. Reject it
when it has a prime divisor at most B distinct from the shift itself.
Candidates have at least six ones in binary. A period-36 argument proves
this necessary for every sufficiently large solution. The final equivalence
identifies exactly the remaining boundedness assertion. The theorem below proves the
CRT hypothesis H1: arbitrarily large odd multiples of every chosen odd prime
can simultaneously end in six binary ones. In particular no fixed prime
cutoff can suffice to exclude all candidates.

The remaining condition H2 is boundedness, for each lower search bound, of
the least surviving candidate as B increases. A cutoff equal to the alleged
upper search bound decides primality of every tested shift. -/
namespace OMA.R_Erdos1142_erdos_1142_R2
open Erdos1142 Finset

/-- Any finite collection of odd prime obstructions can be avoided arbitrarily
far out, with the last six binary digits all equal to one. -/
def H1 : Prop := ∀ L B : ℕ, ∃ n ≥ L, n ≡ 63 [MOD 64] ∧
  ∀ p : ℕ, p.Prime → p≠2 → p≤B → p ∣ n

/-- For each starting point the least surviving candidate stays bounded as
the prime-divisor cutoff grows. The candidate tests all required shifts;
a prime divisor equal to the entire difference is expressly permitted. -/
def H2 : Prop := ∀ L : ℕ, ∃ U : ℕ, ∀ B : ℕ,
  sInf {n : ℕ | L≤n ∧ 6≤n.bitIndices.length ∧
    ∀ k p : ℕ, 0<k → 2^k<n → p.Prime → p≤B → p ∣ n-2^k → n-2^k=p} ≤ U

theorem finite_sieve_unbounded : H1 := by
  intro L B
  let I := (range (B+1)).filter fun p : ℕ => p.Prime ∧ p≠2
  let Q := ∏ p ∈ I, p
  have qpos : 0<Q := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have co2 : Nat.Coprime 2 Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have ph := (mem_filter.mp hp).2
    exact (Nat.coprime_primes Nat.prime_two ph.1).mpr (Ne.symm ph.2)
  have co : Nat.Coprime 64 Q := by
    change Nat.Coprime (2^6) Q
    exact co2.pow_left _
  obtain ⟨r,hr,hq⟩ := Nat.chineseRemainder co 63 0
  let z := 64*Q*L+r
  have zl : L≤z := by
    dsimp [z]
    have one : 1≤64*Q := by omega
    have le := Nat.mul_le_mul_right L one
    omega
  have z64 : z ≡ r [MOD 64] := by
    symm
    apply (Nat.modEq_iff_dvd' (show r≤z by dsimp [z]; omega)).mpr
    dsimp [z]
    simpa only [Nat.add_sub_cancel] using dvd_mul_of_dvd_left (dvd_mul_right 64 Q) L
  have zQ : Q ∣ z := by
    have rd := Nat.modEq_zero_iff_dvd.mp hq
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left Q 64) L) rd
  refine ⟨z,zl,z64.trans hr,?_⟩
  intro p pp p2 pB
  exact (dvd_prod_of_mem id (show p∈I from mem_filter.mpr ⟨mem_range.mpr (by omega),pp,p2⟩)).trans zQ

private theorem many_digits {n : ℕ} (h : n ≡ 63 [MOD 64]) : 6≤n.bitIndices.length := by
  have rem : n%64=63 := h
  have nn : n=64*(n/64)+63 := by omega
  let a := n/64
  have eq : n=2*(2*(2*(2*(2*(2*a+1)+1)+1)+1)+1)+1 := by
    calc n=64*a+63 := nn
         _ = _ := by ring
  rw [eq]
  simp only [Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
  omega

private theorem many_digits_ne_one {n k : ℕ} (six : 6≤n.bitIndices.length) (hk : 0<k)
    (ht : 2^k<n) : n-2^k≠1 := by
  intro no
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have eq : n=2*2^i+1 := by rw [pow_succ,Nat.mul_comm] at ht no; omega
  rw [eq,Nat.bitIndices_two_mul_add_one,Nat.bitIndices_two_pow] at six
  simp at six

theorem main : H1 → H2 → type_of% @Erdos1142.erdos_1142 := by
  intro h₁ h₂
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro K
  let L := max (K+1) 3
  obtain ⟨U,hU⟩ := h₂ L
  let A := {n : ℕ | L≤n ∧ 6≤n.bitIndices.length ∧
    ∀ k p : ℕ, 0<k → 2^k<n → p.Prime → p≤U → p ∣ n-2^k → n-2^k=p}
  have ne : A.Nonempty := by
    obtain ⟨n,hn,mod,primes⟩ := h₁ L U
    refine ⟨n,hn,many_digits mod,?_⟩
    intro k p hk ht hp pU dvd
    have congr : 2^k ≡ n [MOD p] := (Nat.modEq_iff_dvd' ht.le).mpr dvd
    have odd : n ≡ 63 [MOD 2] := mod.of_dvd (by decide)
    have peq : p=2 := by
      by_contra p2
      have pn := primes p hp p2 pU
      have dp := Nat.modEq_zero_iff_dvd.mp (congr.trans (Nat.modEq_zero_iff_dvd.mpr pn))
      exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dp))
    subst p
    have ev : 2^k ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    exact False.elim ((by decide : ¬0≡63 [MOD 2]) (ev.symm.trans (congr.trans odd)))
  let z := sInf A
  have hz : z∈A := Nat.sInf_mem ne
  have upper : z≤U := hU U
  obtain ⟨zl,six,pass⟩ := hz
  have high : K<z := (lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)).trans_le zl
  have z3 : 3≤z := (le_max_right _ _).trans zl
  refine ⟨z,⟨by omega,?_⟩,high⟩
  intro k hk ht
  let w := z-2^k
  have wp : 0<w := Nat.sub_pos_of_lt ht
  have wn : w≠1 := many_digits_ne_one six hk ht
  have prime := Nat.minFac_prime wn
  have le : w.minFac≤U := (Nat.le_of_dvd wp (Nat.minFac_dvd _)).trans ((Nat.sub_le _ _).trans upper)
  have eq := pass k w.minFac hk ht prime le (Nat.minFac_dvd w)
  change w=w.minFac at eq
  change w.Prime
  rw [eq]
  exact prime


private theorem residue {n p e : ℕ} (h : Erdos1142Prop n) (hp : 1 < p)
    (he : 0 < e) (hl : 2^e+p<n) : ¬ n ≡ 2^e [MOD p] := by
  intro cong
  have prime := h.2 e he (by omega)
  have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq cong)
  rcases prime.eq_one_or_self_of_dvd p dvd with h|h <;> omega

/-- Every power of two, even a future power, is excluded modulo any prime
whose entire exponent period can already be tested strictly below n. -/
theorem avoids_power {n p : ℕ} (h : Erdos1142Prop n) (hp : p.Prime)
    (size : 2^(p-1)+p<n) (k : ℕ) (hk : 0 < k) : ¬ n ≡ 2^k [MOD p] := by
  intro cong
  by_cases two : p=2
  · subst p
    have even : 2^k ≡ 0 [MOD 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    exact residue h (p:=2) (e:=1) (by decide) (by decide) (by simpa using size)
      (cong.trans (even.trans (by decide : 0 ≡ 2^1 [MOD 2])))
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm two)
  let r := k % (p-1)
  have ht : 2^k ≡ 2^r [MOD p] := by
    change 2^k%p = 2^r%p
    simpa only [r,Nat.totient_prime hp] using
      (Nat.pow_totient_mod (x:=2) (k:=k) hp.one_lt cp)
  have pos := hp.one_lt
  have small : r < p-1 := Nat.mod_lt _ (by omega)
  by_cases hz : r=0
  · have e : 2^r ≡ 2^(p-1) [MOD p] := by
      simpa only [hz,pow_zero] using (Nat.ModEq.pow_card_sub_one_eq_one hp cp).symm
    exact residue h hp.one_lt (by omega) size (cong.trans (ht.trans e))
  · have le : (2:ℕ)^r ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide) small.le
    exact residue h hp.one_lt (by omega : 0<r) (by omega) (cong.trans ht)

private theorem forced_eleven {n : ℕ} (h : Erdos1142Prop n) (size : 1035<n) : 11 ∣ n := by
  by_contra hn
  have nonzero : n%11 ≠ 0 := fun z => hn (Nat.dvd_of_mod_eq_zero z)
  have cover : ∀ a : Fin 11, a.val ≠ 0 → ∃ e : Fin 11, 0<e.val ∧ a.val=2^e.val%11 := by decide
  obtain ⟨e,he,mod⟩ := cover ⟨n%11,Nat.mod_lt _ (by decide)⟩ nonzero
  exact avoids_power h (by decide : Nat.Prime 11) (by norm_num; omega) e he mod

/-- No Mersenne number 2^k−1 with k≥11 has the Erdős 1142 property. -/
theorem not_mersenne {n k : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (hn : n+1=2^k) : False := by
  have low : (2:ℕ)^11 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have div := forced_eleven h (by norm_num at low; omega)
  have mod : 2^k%11=1 := by rw [←hn,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
  have period : 2^k%11=2^(k%10)%11 := by
    simpa only [show Nat.totient 11=10 from by decide] using
      (Nat.pow_totient_mod (x:=2) (k:=k) (n:=11) (by decide) (by decide))
  have order : ∀ j : Fin 10, 2^j.val%11=1 → j.val=0 := by decide
  have ten : 10 ∣ k := Nat.dvd_of_mod_eq_zero
    (order ⟨k%10,Nat.mod_lt _ (by decide)⟩ (period.symm.trans mod))
  obtain ⟨t,kt⟩ := (show 5 ∣ k from (by decide : 5 ∣ 10).trans ten)
  have tp : 1 ≤ t := by omega
  let x := 2^t
  have xlow : 2≤x := by simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) tp
  let y := x-2
  have xy : x=y+2 := by dsimp [y]; omega
  let a := y^2+3*y+3
  let b := y^3+6*y^2+11*y+5
  have fa : 1<a := by dsimp [a]; omega
  have fb : 1<b := by dsimp [b]; omega
  have fac : a*b+x^4+1=x^5 := by rw [xy]; dsimp [a,b]; ring
  have fifth : n+1=x^5 := by rw [hn,kt]; dsimp [x]; rw [←pow_mul, Nat.mul_comm t 5]
  have fourth : 2^(4*t)=x^4 := by dsimp [x]; rw [←pow_mul,Nat.mul_comm t 4]
  have ab : a<a*b := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left fb (by omega : 0<a)
  have pr := h.2 (4*t) (by omega) (by omega)
  rw [show n-2^(4*t)=a*b from by omega] at pr
  rcases pr.eq_one_or_self_of_dvd a (dvd_mul_right a b) with eq|eq <;> omega

private theorem dyadic_scale (k : ℕ) (hk : 11 ≤ k) : k^2+k+2 < (2:ℕ)^(k-1) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : (2:ℕ)^k=2^(k-1)*2 := by
      calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
           _ = _ := pow_succ _ _
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.mul_le_mul_left k hk]

/-- In the full quadratic neighborhood of 2^k, either sign of the offset
must be an odd prime exceeding k. This is uniform in the dyadic exponent. -/
theorem quadratic_offset {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (bound : d≤k^2)
    (loc : n+d=2^k ∨ 2^k+d=n) : d.Prime ∧ k<d := by
  have power : (2:ℕ)^k=2^(k-1)*2 := by
    calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
         _ = _ := pow_succ _ _
  have hl := dyadic_scale k hk
  have far : 2^(k-1)+k<n := by rcases loc with eq|eq <;> omega
  have excluded (q : ℕ) (hq : q.Prime) (qk : q≤k) (qd : q ∣ d) : False := by
    have ple : (2:ℕ)^(q-1) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    apply avoids_power h hq (by omega) k (by omega)
    rcases loc with minus|plus
    · have m : n ≡ n+d [MOD q] := Nat.left_modEq_add_iff.mpr qd
      rwa [minus] at m
    · rw [←plus]
      exact (Nat.left_modEq_add_iff.mpr qd).symm
  have dz : d≠0 := by intro zd; exact excluded 2 Nat.prime_two (by omega) (by simp [zd])
  have dneone : d≠1 := by
    rintro rfl
    rcases loc with minus|plus
    · exact not_mersenne h hk minus
    · have pr := h.2 k (by omega) (by omega)
      rw [show n-2^k=1 from by omega] at pr
      exact Nat.not_prime_one pr
  have mp := Nat.minFac_prime dneone
  have rough : k < d.minFac := lt_of_not_ge (fun le => excluded d.minFac mp le (Nat.minFac_dvd _))
  have kd : k<d := rough.trans_le (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _))
  refine ⟨?_,kd⟩
  by_contra comp
  have square := Nat.minFac_sq_le_self (by omega : 0<d) comp
  have strict := Nat.pow_lt_pow_left rough (by decide : 2≠0)
  omega

theorem no_dyadic_band {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (small : d≤k)
    (loc : n+d=2^k ∨ 2^k+d=n) : False := by
  have bound : d≤k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  exact (Nat.not_lt.mpr small) (quadratic_offset h hk bound loc).2

private theorem double_square_below_half_power (k : ℕ) (hk : 11≤k) : 2*k^2 < (2:ℕ)^(k-1) := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have eu : (2:ℕ)^k=2^(k-1)*2 := by
      calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
           _ = _ := pow_succ _ _
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.mul_le_mul_left k hk]

/-- Every positive multiplicative period of 2 modulo the offset is at least k. -/
theorem offset_order {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (bound : d≤k^2)
    (loc : n+d=2^k ∨ 2^k+d=n) : k ≤ orderOf (2 : ZMod d) := by
  obtain ⟨prime,kd⟩ := quadratic_offset h hk bound loc
  let : Fact d.Prime := ⟨prime⟩
  have nz : (2 : ZMod d) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let t := orderOf (2 : ZMod d)
  have dt : t ∣ d-1 := ZMod.orderOf_dvd_card_sub_one nz
  have pos : 0<t := Nat.pos_of_dvd_of_pos dt (by omega)
  by_contra! short
  have ek : k=(k-t)+t := by omega
  have pe : (2:ℕ)^k ≡ 2^(k-t) [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    calc (2:ZMod d)^k = 2^((k-t)+t) := congrArg (fun j : ℕ => (2 : ZMod d)^j) ek
         _ = _ := by rw [pow_add, show (2:ZMod d)^t=1 from pow_orderOf_eq_one _,mul_one]
  have c : n ≡ 2^k [MOD d] := by
    rcases loc with minus|plus
    · have step : n ≡ n+d [MOD d] := Nat.left_modEq_add_iff.mpr (dvd_refl _)
      rwa [minus] at step
    · rw [←plus]; exact (Nat.left_modEq_add_iff.mpr (dvd_refl d)).symm
  have pp : (2:ℕ)^k=2^(k-1)*2 := by
    calc 2^k = 2^((k-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
         _ = _ := pow_succ _ _
  have upper : (2:ℕ)^(k-t)≤2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have big := double_square_below_half_power k hk
  have far : 2^(k-t)+d<n := by rcases loc with eq|eq <;> omega
  exact residue h prime.one_lt (by omega : 0<k-t) far (c.trans pe)

/-- At distance at most 2k the offset must be a prime with primitive root 2,
necessarily congruent to 3 or 5 modulo 8. Both signs are covered. -/
theorem primitive_offset {n k d : ℕ} (h : Erdos1142Prop n) (hk : 11≤k) (small : d≤2*k)
    (loc : n+d=2^k ∨ 2^k+d=n) : d.Prime ∧ k<d ∧ orderOf (2 : ZMod d)=d-1 ∧
      (d%8=3 ∨ d%8=5) := by
  have bound : d≤k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  obtain ⟨prime,kd⟩ := quadratic_offset h hk bound loc
  let : Fact d.Prime := ⟨prime⟩
  have nz : (2 : ZMod d) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let t := orderOf (2 : ZMod d)
  have lower : k≤t := offset_order h hk bound loc
  obtain ⟨v,hv⟩ : t ∣ d-1 := ZMod.orderOf_dvd_card_sub_one nz
  have v1 : v=1 := by
    by_contra hvv
    rcases Nat.eq_zero_or_pos v with rfl|vp
    · simp at hv; omega
    · have product := Nat.mul_le_mul_left t (show 2≤v by omega)
      omega
  have full : t=d-1 := by simpa [v1] using hv.symm
  refine ⟨prime,kd,full,?_⟩
  by_contra! other
  have square : IsSquare (2 : ZMod d) := FiniteField.isSquare_two_iff.mpr (by simpa only [ZMod.card] using other)
  obtain ⟨a,ha⟩ := square
  have an : a≠0 := by intro az; simp [az] at ha; exact nz ha
  have odd := (prime.mod_two_eq_one_iff_ne_two).mpr (show d≠2 by omega)
  have de : 2*((d-1)/2)=d-1 := by omega
  have half : (2 : ZMod d)^((d-1)/2)=1 := by
    rw [ha,←pow_two,←pow_mul,de]
    exact ZMod.pow_card_sub_one_eq_one an
  have dvd : t ∣ (d-1)/2 := orderOf_dvd_of_pow_eq_one half
  have last := Nat.le_of_dvd (show 0<(d-1)/2 by omega) dvd
  omega


set_option maxHeartbeats 2400000 in
theorem at_least_six_binary_ones {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n) :
    6 ≤ n.bitIndices.length := by
  let M : ℕ := 73815
  let choices : List ℕ := 0 :: (List.range 36).map (fun i => 2^i % M)
  let shiftUnion (mask : ℕ) (xs : List ℕ) : ℕ :=
    xs.foldr (fun a v => (mask <<< a) ||| v) 0
  let reachable : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 2 (fun _ mask => shiftUnion mask choices)

  have shiftUnion_sound {mask i a : ℕ} {xs : List ℕ}
      (bit : mask.testBit i=true) (mem : a∈xs) :
      (shiftUnion mask xs).testBit (i+a)=true := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      change (((mask <<< x) ||| shiftUnion mask xs).testBit (i+a))=true
      rw [Nat.testBit_or,Bool.or_eq_true]
      rcases List.mem_cons.mp mem with eq|hm
      · subst x
        exact Or.inl (by simp [Nat.testBit_shiftLeft,bit])
      · exact Or.inr (ih hm)

  have power_mem (k : ℕ) : 2^k%M ∈ choices := by
    have period : 2^36 ≡ 1 [MOD M] := by decide
    have fact : 2^k = 2^(k%36)*(2^36)^(k/36) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    have cong : 2^k ≡ 2^(k%36) [MOD M] := by
      rw [fact]
      simpa only [one_pow,mul_one] using (period.pow (k/36)).mul_left (2^(k%36))
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨k%36,List.mem_range.mpr (Nat.mod_lt _ (by decide)),cong.symm⟩

  let reducedSum (xs : List ℕ) := 1+(xs.map (fun j => 2^j%M)).sum

  have reach_list (xs : List ℕ) : (reachable xs.length).testBit (reducedSum xs)=true := by
    induction xs with
    | nil => decide
    | cons a xs ih =>
      have h := shiftUnion_sound ih (power_mem a)
      simpa [reducedSum,reachable,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

  have reach_mono {n j k : ℕ} (e : (reachable j).testBit n=true) (le : j≤k) :
      (reachable k).testBit n=true := by
    induction k,le using Nat.le_induction with
    | base => exact e
    | succ k _ ih =>
      change (shiftUnion (reachable k) choices).testBit n = true
      simpa only [Nat.add_zero] using shiftUnion_sound ih (show 0∈choices from List.mem_cons_self)

  have sum_cong (xs : List ℕ) :
      (xs.map (fun j => 2^j)).sum ≡ (xs.map (fun j => 2^j%M)).sum [MOD M] := by
    induction xs with
    | nil => rfl
    | cons j xs ih => simpa only [List.map_cons,List.sum_cons] using ((Nat.mod_modEq (2^j) M).symm.add ih)

  have sum_bound (xs : List ℕ) : (xs.map (fun j => 2^j%M)).sum ≤ xs.length*M := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have less := Nat.mod_lt (2^j) (by decide : 0<M)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega

  /- This is the project Mientka–Weitzenkamp certificate's elementary residue lemma. -/
  have residue {n p e : ℕ} (h : Erdos1142Prop n) (hp : 1<p)
      (he : 0<e) (size : 2^e+p<n) : ¬n ≡ 2^e [MOD p] := by
    intro cong
    have prime := h.2 e he (by omega)
    have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq cong)
    rcases prime.eq_one_or_self_of_dvd p dvd with eq|eq <;> omega

  have forced {n p : ℕ} (h : Erdos1142Prop n) (hp : 1<p) (size : 2^36+37<n)
      (small : p≤37) (cover : (List.range p).all (fun r => r==0 ||
        (List.range 36).any (fun j => r==2^(j+1)%p))=true) : p ∣ n := by
    by_contra no
    have nz : n%p≠0 := fun hz => no (Nat.dvd_of_mod_eq_zero hz)
    have hr := List.all_eq_true.mp cover (n%p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    simp only [beq_iff_eq.not.mpr nz, Bool.false_or] at hr
    obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp hr
    have jl := List.mem_range.mp hj
    have bnd : (2:ℕ)^(j+1)≤2^36 := Nat.pow_le_pow_right (by decide) (by omega)
    exact residue h hp (by omega : 0<j+1) (by omega) (beq_iff_eq.mp eq)

  have certificate :
      (List.range 30).all (fun j => let u := 10545*j
        u%7==1 || u%7==2 || u%7==4 || !(reachable 4).testBit u)=true := by decide +kernel

  have odd_expansion {n : ℕ} (h : Erdos1142Prop n) (size : 2^36+37<n) :
      n.bitIndices = 0 :: ((n/2).bitIndices.map (·+1)) := by
    have hn := residue h (p:=2) (e:=1) (by decide) (by decide) ((by decide : 2^1+2<2^36+37).trans size)
    change n%2≠0 at hn
    have odd : n=2*(n/2)+1 := by clear * - hn; omega
    exact (congrArg Nat.bitIndices odd).trans (Nat.bitIndices_two_mul_add_one _)

  have small_index {j s : ℕ} (sm : s ≤ 1+4*73815) (sj : s=10545*j) : j<30 := by omega

  by_contra! short
  have d3 := forced h (p:=3) (by decide) size (by decide) (by decide +kernel)
  have d5 := forced h (p:=5) (by decide) size (by decide) (by decide +kernel)
  have d19 := forced h (p:=19) (by decide) size (by decide) (by decide +kernel)
  have d37 := forced h (p:=37) (by decide) size (by decide) (by decide +kernel)
  have dn : 10545 ∣ n := (by decide : Nat.Coprime 285 37).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 15 19).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd d3 d5) d19) d37
  let xs := (n/2).bitIndices.map (·+1)
  have digits : n.bitIndices=0::xs := odd_expansion h size
  have small : xs.length≤4 := by
    have lens : n.bitIndices.length = xs.length+1 := congrArg List.length digits
    clear * - lens short
    omega
  have actual := Nat.sum_map_two_pow_bitIndices n
  rw [digits] at actual
  simp only [List.map_cons,List.sum_cons,pow_zero] at actual
  let s := reducedSum xs
  have cong : n ≡ s [MOD M] := by
    calc n = 1+(xs.map (fun j => 2^j)).sum := actual.symm
         _ ≡ s [MOD M] := (sum_cong xs).add_left 1
  have ds : 10545 ∣ s := Nat.modEq_zero_iff_dvd.mp
    ((cong.of_dvd (by decide : 10545 ∣ M)).symm.trans (Nat.modEq_zero_iff_dvd.mpr dn))
  obtain ⟨j,sj⟩ := ds
  have bnd := sum_bound xs
  have sm : s ≤ 1+4*73815 := by
    change 1+(xs.map (fun j => 2^j%M)).sum ≤ _
    change (xs.map (fun j => 2^j%M)).sum ≤ xs.length*73815 at bnd
    exact Nat.add_le_add_left (bnd.trans (Nat.mul_le_mul_right 73815 small)) 1
  have hj : j<30 := small_index sm sj
  have hit : (reachable 4).testBit (10545*j)=true := by rw [←sj]; exact reach_mono (reach_list xs) small
  have ok := List.all_eq_true.mp certificate j (List.mem_range.mpr hj)
  have c7 : n%7=(10545*j)%7 := (cong.of_dvd (by decide : 7∣M)).trans (congrArg (fun x : ℕ => x%7) sj)
  have avoid (e : Fin 4) (pos : 0<e.val) : (10545*j)%7≠2^e.val%7 := by
    intro eq
    have le : (2:ℕ)^e.val≤2^3 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ e.isLt)
    exact residue h (p:=7) (by decide) pos ((Nat.add_le_add_right le 7).trans_lt ((by decide : 2^3+7<2^36+37).trans size)) (c7.trans eq)
  have a1 := avoid ⟨3,by decide⟩ (by decide)
  have a2 := avoid ⟨1,by decide⟩ (by decide)
  have a4 := avoid ⟨2,by decide⟩ (by decide)
  change (10545*j)%7≠1 at a1
  change (10545*j)%7≠2 at a2
  change (10545*j)%7≠4 at a4
  simp [hit,a1,a2,a4] at ok


/-- Every infinite solution set supplies a uniform bound on the least
survivor of each truncated prime sieve. Together with main and the CRT
construction this identifies the precise remaining assertion. -/
theorem boundedness_necessary (inf : Infinite {n : ℕ | Erdos1142Prop n}) : H2 := by
  intro L
  have more := Set.infinite_iff_exists_gt.mp (Set.infinite_coe_iff.mp inf)
  obtain ⟨n,hn,gt⟩ := more (max L (2^36+37))
  have nL : L≤n := ((le_max_left _ _).trans_lt gt).le
  have size : 2^36+37<n := (le_max_right _ _).trans_lt gt
  have digits := at_least_six_binary_ones hn size
  refine ⟨n,fun B => Nat.sInf_le ⟨nL,digits,?_⟩⟩
  intro k p hk ht pp _ dvd
  have pr := hn.2 k hk ht
  exact ((Nat.prime_dvd_prime_iff_eq pp pr).mp dvd).symm

/-- Boundedness of the least finite-sieve survivor is equivalent to the
infinitude in Erdős 1142. The CRT side has been discharged unconditionally. -/
theorem boundedness_iff : H2 ↔ Infinite {n : ℕ | Erdos1142Prop n} :=
  ⟨main finite_sieve_unbounded, boundedness_necessary⟩

end OMA.R_Erdos1142_erdos_1142_R2
