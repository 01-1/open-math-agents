import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# The 17 branch of the stripped exponent-five balance

Reinserting the large seed prime gives an initial odd denominator of
3·11·13·17·19 and binary coefficient 262144. The single ternary factor is
reserved for the large seed. Finite arithmetic at every remaining node
is checked by the kernel. The data list proper divisors of all composites
needed in each local check and rational prices for possible terminal primes.

The terminal-price inequalities and successor induction adapt @drdedge's
merged exponent-seven finite-cut proof. The initial balance here is from
@billylubanski's reduction #48025. The search, arithmetic certificate and
restoration of the distinguished seed are specific to this exponent-five branch.
-/

namespace SeventeenFrontier
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem seed_leaves {a K K' s : ℕ} {N P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((K':ℚ)/K)*(∏q ∈ L, (if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))) := by
  classical
  have noFeed := (facts hP hK E).2.2.2.1 s (hP s hs).1 (hP s hs).2 hsN hseed
  refine master_gen hP hK hK0 E (fun q : ℕ => if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) ?_ ?_
  · intro q hq
    have hb := one_add_le_B (hP q hq).1.two_le
    by_cases he : q=s
    · simpa [he] using (show 1+1/(q:ℚ) ≤ 1+1/(q:ℚ) ∧
          1+1/(q:ℚ) ≤ ((q:ℚ)+1)/((q:ℚ)-1) from ⟨le_rfl,hb⟩)
    · simpa [he] using (show 1+1/(q:ℚ) ≤ ((q:ℚ)+1)/((q:ℚ)-1) ∧
          ((q:ℚ)+1)/((q:ℚ)-1) ≤ ((q:ℚ)+1)/((q:ℚ)-1) from ⟨hb,le_rfl⟩)
  · intro q hq d hd hdq _ hne
    by_cases he : d=s
    · subst d
      exact (noFeed q hq hdq).elim
    · exact (hne (by simp [he])).elim

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

/-- At any prefix, the remaining forest must supply at least this additive deficit. -/
theorem forest_gap {a K K' s : ℕ} {N P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ q : ℕ, q.Prime → q ∣ K → q ∈ N) (hK0 : 0 < K)
    (E : (2^a+1)*K'*(∏ q ∈ P, (q+1)) = 2^(a+1)*K*(∏ q ∈ P,q))
    (hs : s ∈ P) (hsN : s ∉ N) (hseed : s ∣ 2^a+1)
    (ha100 : 100 ≤ a) (hx1 : ((K':ℚ)/K)/2 ≤ 1) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q+1 → d ∈ N) ∧
      1-((K':ℚ)/K)/2-1/(2:ℚ)^100 ≤
        ∑q∈L,(if q=s then 1/(q:ℚ) else 2/((q:ℚ)-1)) := by
  obtain ⟨L,hLP,hshape,lower⟩ := seed_leaves hP hK hK0 E hs hsN hseed
  refine ⟨L,hLP,hshape,?_⟩
  let x : ℚ := ((K':ℚ)/K)/2
  let d : ℚ := 1/(2:ℚ)^a
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hw (q) (hq:q∈L) : 1 ≤ (if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1)) := by
    have pos : 0 ≤ 1/(q:ℚ) := by positivity
    have v : (1:ℚ) ≤ 1+1/(q:ℚ) := by linarith
    by_cases e:q=s
    · simpa [e] using v
    · simpa [e] using v.trans (one_add_le_B (hP q (hLP hq)).1.two_le)
  have hn : 1 ≤ ((1+d)*x)*(∏q∈L,(if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))) := by
    dsimp [d,x]
    linarith only [lower]
  have gap := gap_of_prod hw (mul_nonneg (by linarith : 0≤1+d) hx0) hn
  have hd : d ≤ 1/(2:ℚ)^100 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha100)
  have err := (mul_le_of_le_one_right hd0 hx1).trans hd
  have g : 1 - x - 1/(2:ℚ)^100 ≤ ∑q∈L,((if q=s then 1+1/(q:ℚ) else ((q:ℚ)+1)/((q:ℚ)-1))-1) := by
    change d*x ≤ _ at err
    linarith only [gap,err]
  convert g using 1
  apply Finset.sum_congr rfl
  intro q hq
  by_cases e:q=s
  · simp [e]
  · simp only [if_neg e]
    have qt : (2:ℚ)≤q := by exact_mod_cast (hP q (hLP hq)).1.two_le
    have nz : (q:ℚ)-1≠0 := by linarith
    field_simp [nz] <;> ring

theorem step_shape {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end SeventeenFrontier

namespace SeventeenFrontier
open Finset


/-- Across an arbitrary selection of ordinary terminals, the seed uses one
    copy of 3 before any of the selected odd parts can be charged. -/
theorem budget {a c D s : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P.erase s) (term : ∀y∈T,∀q∈P,¬q∣y+1) :
    (∏y∈T,((y+1)/2^((y+1).factorization 2))) ∣ 3^c*(∏f∈X,f) := by
  classical
  let v := ∏y∈T,((y+1)/2^((y+1).factorization 2))
  have divshift (y : ℕ) : ((y+1)/2^((y+1).factorization 2)) ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P.erase s,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd (fun q : ℕ => (q+1)/2^((q+1).factorization 2)) (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d : 3*v ∣ ∏q∈P,(q+1) := by
    rw [←Finset.mul_prod_erase P (fun q => q+1) hs]
    exact Nat.mul_dvd_mul use3 h
  have d' := d.trans (dvd_mul_left (∏q∈P,(q+1)) ((2^a+1)*D))
  rw [E] at d'
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq : q∈P) : (3*v).Coprime q := by
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_primes Nat.prime_three (pr q hq).1).mpr
        (by have := (pr q hq).2; omega)
    · apply Nat.coprime_prod_left_iff.mpr
      intro y hy
      exact (((pr q hq).1.coprime_iff_not_dvd).mpr
        (fun d => term y hy q hq (d.trans (divshift y)))).symm
  have rem := ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d')
  have powCop : (3*v).Coprime (2^(a+1)) :=
    ((show Nat.Coprime 3 2 by decide).mul_left cop2).pow_right _
  have odd := powCop.dvd_of_dvd_mul_left rem
  rw [pow_succ] at odd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    (by simpa [mul_left_comm,mul_comm,mul_assoc,v] using odd)

theorem least_has_no_child {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

theorem next_ordinary {a c D s y : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (least : ∀q∈P,y≤q) :
    ∃ k j : ℕ, 1≤k ∧ j≤c ∧ y+1=2^k*3^j*(∏f∈X.filter (fun f => f∣y+1),f) := by
  have only : ({y}:Finset ℕ) ⊆ P.erase s := by
    simpa only [Finset.singleton_subset_iff,Finset.mem_erase] using And.intro ordinary hy
  have d := budget pr hs use3 E only (fun z hz => by
    have eq := Finset.mem_singleton.mp hz
    exact eq ▸ least_has_no_child pr hy least)
  have odd := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := odd; omega
  apply step_shape px x2 x3 even
  simpa using d

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- Removing a listed prime from the balance consumes its odd successor
    divisors and introduces that prime as a fresh endpoint. -/
theorem successor_balance {a c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    (2^a+1)*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^(a+1)*(3^(c-j+1)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^(c+1) = 3^j*3^(c-j+1) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- A distinguished prime either has the exact short shape tested by the
    generator, or exceeds six times the lower bound, minus one. -/
theorem seed_alternatives {a c D s m : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (x2 : 2∉X) (x3 : 3∉X) (hs : s∈P)
    (res : s%2097152=1) (mod3 : s%3=2) (floorP : ∀q∈P,m≤q)
    (E : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) :
    6*m ≤ s+1 ∨ ∃ j : ℕ,1≤j ∧ j≤c+1 ∧
      s+1=2*3^j*(∏f∈X.filter (fun f=>f∣s+1),f) := by
  classical
  have even : 2∣s+1 := by omega
  have div3 : 3∣s+1 := by omega
  by_cases child : ∃q∈P,q∣s+1
  · left
    obtain ⟨q,hq,dq⟩ := child
    have q2 : q≠2 := by have := (pr q hq).2; omega
    have q3 : q≠3 := by have := (pr q hq).2; omega
    have cp : q.Coprime (2*3) :=
      ((Nat.coprime_primes (pr q hq).1 Nat.prime_two).mpr q2).mul_right
        ((Nat.coprime_primes (pr q hq).1 Nat.prime_three).mpr q3)
    have dd : 2*3∣s+1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd even div3
    have le := Nat.le_of_dvd (Nat.succ_pos s) (cp.mul_dvd_of_dvd_of_dvd dq dd)
    have := floorP q hq
    omega
  · right
    let t := (s+1)/2^((s+1).factorization 2)
    have dt : t∣s+1 := Nat.ordCompl_dvd _ _
    have no : ¬2∣t := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero s)
    have c2 := ((Nat.prime_two.coprime_iff_not_dvd.mpr no).symm).pow_right (a+1)
    have cP : t.Coprime (∏q∈P,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((pr q hq).1.coprime_iff_not_dvd.mpr
        (fun d => child ⟨q,hq,d.trans dt⟩)).symm
    have d := (dt.trans (Finset.dvd_prod_of_mem (fun q=>q+1) hs)).mul_left ((2^a+1)*D)
    rw [E] at d
    have oddPart := c2.dvd_of_dvd_mul_left (cP.dvd_of_dvd_mul_right d)
    obtain ⟨k,j,kp,jb,eq⟩ := step_shape px x2 x3 even oddPart
    have k1 : k=1 := by
      by_contra! other
      have le : 2≤k := by omega
      have four : 4∣s+1 := eq ▸
        (((pow_dvd_pow 2 le).mul_right (3^j)).mul_right _)
      omega
    have j1 : 1≤j := by
      by_contra! none
      have j0 : j=0 := by omega
      rw [j0,k1,pow_one,pow_zero,mul_one] at eq
      rw [eq] at div3
      have hit := (Nat.prime_three.dvd_mul.mp div3).resolve_left (by decide)
      obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hit
      have f3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (px f (mem_filter.mp hf).1)).mp df
      exact x3 (f3 ▸ (mem_filter.mp hf).1)
    exact ⟨j,j1,jb,by simpa [k1] using eq⟩

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- A rational price for each endpoint and one for each remaining factor of
    three can exclude an entire suffix of possible least primes. -/
theorem exclude_by_price {a c D s e : ℕ} {P X : Finset ℕ} {cost : ℕ → ℚ} {rate seedCap : ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x3 : 3∉X)
    (apart : ∀q∈P,q∉X) (hs : s∈P) (seed : s∣2^a+1) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (large : 100≤a) (below : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (he : 2≤e) (expFloor : ∀q∈P,∀k:ℕ,q+1=2^k → e≤k)
    (cs : 1/(s:ℚ) ≤ seedCap) (pr0 : ∀f∈X,0≤cost f) (rate0 : 0≤rate)
    (cover : ∀q∈P, q≠s → (∀r∈P,¬r∣q+1) → (¬ ∃ k : ℕ, q+1=2^k) →
      2/((q:ℚ)-1) ≤ ((((q+1)/2^((q+1).factorization 2))).factorization 3:ℚ)*rate+
        ∑f∈X.filter (fun f=>f∣((q+1)/2^((q+1).factorization 2))),cost f)
    (tooSmall : seedCap+8/(3*((2:ℚ)^e-2))+((c:ℚ)*rate+∑f∈X,cost f) <
      1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100) : False := by
  classical
  let N := insert 3 X
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1, by have := (pr q hq).2; omega⟩
  have nk (p : ℕ) (hp : p.Prime) (d : p∣3^(c+1)*(∏f∈X,f)) : p∈N := by
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq hp (px q hq)).mp dq
      exact mem_insert_of_mem (eq ▸ hq)
  have positive : 0<3^(c+1)*(∏f∈X,f) := Nat.mul_pos (by positivity) (prod_pos fun f hf => (px f hf).pos)
  have out (q) (hq:q∈P) : q∉N := by
    exact fun h => (mem_insert.mp h).elim (by have := (pr q hq).2; omega) (apart q hq)
  obtain ⟨L,sub,leaf,gap⟩ := forest_gap pp nk positive balance hs (out s hs) seed large below
  let O := L.erase s
  let M := O.filter (fun q => ∃k:ℕ,q+1=2^k)
  let T := O.filter (fun q => ¬ ∃k:ℕ,q+1=2^k)
  have oP (q) (hq:q∈O) := sub (mem_of_mem_erase hq)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈O ∧ ¬ ∃k:ℕ,q+1=2^k)
  have tP : T⊆P.erase s := fun q h => mem_erase.mpr ⟨ne_of_mem_erase (ot q h).1,oP q (ot q h).1⟩
  have term (q) (hq:q∈T) (r) (hr:r∈P) (d:r∣q+1) : False :=
    out r hr (leaf q (mem_of_mem_erase (ot q hq).1) r (pp r hr).1 (pp r hr).2 d)
  have nz (q) (_:q∈T) : ((q+1)/2^((q+1).factorization 2))≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣((q+1)/2^((q+1).factorization 2)); rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (budget pr hs use3 balance tP term)
  let W := fun q : ℕ => 2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (c:ℚ)*rate+∑f∈X,cost f := by
    apply price_bound rate0 pr0 (fun q _ => Finset.filter_subset _ X)
      (fun f hf q hq r hr dq dr => one f hf q hq r hr (mem_filter.mp dq).2 (mem_filter.mp dr).2) charge
    intro q hq
    exact cover q (oP q (ot q hq).1) (ne_of_mem_erase (ot q hq).1) (term q hq) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := oP q qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈O,W q := sum_filter_add_sum_filter_not ..
  let v (q : ℕ) : ℚ := if q=s then 1/(q:ℚ) else W q
  have so : (∑q∈O,v q)=(∑q∈O,W q) := sum_congr rfl (fun q h=> by simp [v,ne_of_mem_erase h])
  have all : (∑q∈L,v q) ≤ seedCap + ∑q∈O,W q := by
    by_cases sl : s∈L
    · rw [←Finset.add_sum_erase L v sl]
      change v s + (∑q∈O,v q) ≤ _
      rw [so]
      exact add_le_add (by simpa [v] using cs) le_rfl
    · have oeq : O=L := Finset.erase_eq_of_notMem sl
      rw [←oeq,so]
      have z : 0≤1/(s:ℚ) := by positivity
      linarith
  change _ ≤ ∑q∈L,v q at gap
  linarith only [gap,all,split,mB,tB,tooSmall]

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

/-- For a terminal, identify exactly the two resource coordinates used in
    the finite enumeration and bound the dyadic exponent by the window. -/
theorem terminal_coordinates {a c D s y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
    let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have mass := budget pr hs use3 balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape⟩ := step_shape px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : ((y+1)/2^((y+1).factorization 2)) = 3^j*(∏f∈U,f) := by
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (((y+1)/2^((y+1).factorization 2))).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

end SeventeenFrontier



namespace SeventeenFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : ((y+1)/2^((y+1).factorization 2)) ∣ 3^c*(∏f∈X,f)) :
    1≤(((y+1)/2^((y+1).factorization 2))).factorization 3 ∨ ∃f∈X,f∣((y+1)/2^((y+1).factorization 2)) := by
  have nz : ((y+1)/2^((y+1).factorization 2))≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣((y+1)/2^((y+1).factorization 2)); rw [eq]; exact dvd_zero _)
  have ne : ((y+1)/2^((y+1).factorization 2))≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*((y+1)/2^((y+1).factorization 2)) = y+1 at h
    simpa [eq] using h.symm
  let f := (((y+1)/2^((y+1).factorization 2))).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣((y+1)/2^((y+1).factorization 2)) := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

/-- Finite window checks and a single price for each out-of-window resource
    suffice for the universal terminal predicate in the pruning theorem. -/
theorem terminal_price_from_window {a c D s lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (hs : s∈P) (use3 : 3∣s+1)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (ordinary : y≠s) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((((y+1)/2^((y+1).factorization 2))).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2))),price f := by
  classical
  let U := X.filter (fun f=>f∣((y+1)/2^((y+1).factorization 2)))
  let j := (((y+1)/2^((y+1).factorization 2))).factorization 3
  have st : ({y}:Finset ℕ)⊆P.erase s := singleton_subset_iff.mpr (mem_erase.mpr ⟨ordinary,hy⟩)
  have ledger := budget pr hs use3 balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := terminal_coordinates pr px x2 x3 hs use3 balance hy ordinary terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

end SeventeenFrontier

namespace SeventeenFrontier
open Finset

set_option maxHeartbeats 1800000 in
theorem finite_cut {b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ→ℚ} {rate : ℚ}
    (he : 2 ≤ e)
    (Hmin : 2 ≤ H)
    (affordable : ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1)
    (charge_base : 2/((H:ℚ)-1) ≤ rate)
    (endpoint_base : ∀f∈X,2/((H:ℚ)-1) ≤ cost f)
    (noSmallMersenne : ∀k : Fin e,let q:=2^k.val-1
    q<z ∨ ¬q.Prime ∨ q∈({31,61}:Finset ℕ))
    (noSeed : ∀j : Fin (c+2),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
    1 ≤ j.val → z ≤ q → q ≤ H → q%2097152=1 → q.Prime → False)
    (priced : ∀k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,let q:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U
    1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
      2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f)
    (close : (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) + (8:ℚ)/(3*((2:ℚ)^e-2))+
      ((c:ℚ)*rate+∑f∈X,cost f) < 1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
    {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q))
    (allBig : ∀q∈P,z ≤ q) : False := by
  classical
  have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
  have px (q) (hq:q∈X) := (endpoints q hq).1
  have x2 : 2∉X := fun hx=>by have := (endpoints 2 hx).2.1; omega
  have x3 : 3∉X := fun hx=>by have := (endpoints 3 hx).2.1; omega
  have apart (q) (hq:q∈P) : q∉X := fun qx => (Nat.not_le_of_lt (above q hq)) (endpoints q qx).2.2
  have use3 : 3∣s+1 := by clear * - seed_mod; omega
  have expBound (q) (hq:q∈P) (k:ℕ) (eq:q+1=2^k) : e ≤ k := by
    by_contra! smaller
    have test := noSmallMersenne ⟨k,smaller⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    exact test.elim (Nat.not_lt_of_ge (allBig q hq))
      (fun h=>h.elim (fun np=>np (pr q hq).1) ((primes q hq).2.2))
  have sBound : max 2097153 (min H (6*z-1)) ≤ s := by
    apply max_le seed_floor
    rcases seed_alternatives pr px x2 x3 seed_mem seed_res seed_mod allBig balance with h|⟨j,jp,jc,sh⟩
    · exact (min_le_right _ _).trans (by omega)
    · by_contra! bad
      let U := X.filter (fun f=>f∣s+1)
      have eq : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
        change s+1=2*3^j*(∏f∈U,f) at sh
        dsimp only
        rw [pow_one,←sh]; omega
      have test := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
      dsimp only at test
      dsimp only at eq
      rw [eq] at test
      exact test jp (allBig _ seed_mem) (bad.le.trans (min_le_left _ _)) seed_res (pr _ seed_mem).1
  have sPos : (0:ℚ)< (max 2097153 (min H (6*z-1)):ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0<2097153) (le_max_left 2097153 (min H (6*z-1))))
  have seedCap : 1/(s:ℚ) ≤ (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ) :=
    one_div_le_one_div_of_le sPos (by exact_mod_cast sBound)
  have den : 0<(H:ℚ)-1 := by
    have lb : (2:ℚ) ≤ H := by exact_mod_cast Hmin
    linarith
  have cut0 : 0 ≤ 2/((H:ℚ)-1) := by positivity
  apply exclude_by_price pr px x3 apart seed_mem seed_div use3 balance large
    affordable he expBound seedCap (fun f hf=>cut0.trans (endpoint_base f hf))
    (cut0.trans charge_base) _ close
  intro y hy neq term nonM
  apply terminal_price_from_window pr px x2 x3 seed_mem use3 balance cut0
    charge_base endpoint_base _ priced hy neq term nonM (allBig y hy)
  intro q lh
  have qt : (H:ℚ)<q := by exact_mod_cast lh
  rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) den]
  linarith

theorem full_cut {b c D : ℕ} {X : Finset ℕ}
    (full : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) {a s : ℕ} {P : Finset ℕ}
    (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
    (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
    (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
    (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
    (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)) : False := by
  let K := 3^(c+1)*(∏f∈X,f)
  have kp : 0<K := Nat.mul_pos (by positivity) (prod_pos (fun f hf => (endpoints f hf).1.pos))
  have pp : 0<∏q∈P,q := prod_pos (fun q hq=>(primes q hq).1.pos)
  have greater : 2^a*(2*K) < (2^a+1)*D :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega : 0<2*K)).trans_le
      (Nat.mul_le_mul_left _ full)
  have lifts : (∏q∈P,q) ≤ ∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  have strict := (Nat.mul_lt_mul_of_pos_right greater pp).trans_le
    (Nat.mul_le_mul_left _ lifts)
  have bal := balance
  change (2^a+1)*D*(∏q∈P,(q+1)) = 2^(a+1)*K*(∏q∈P,q) at bal
  rw [bal,pow_succ] at strict
  simpa only [mul_assoc,lt_self_iff_false] using strict

end SeventeenFrontier

open Finset

namespace SeventeenCertificate

def ordinary (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k*3^j*(∏f∈U,f)-1

abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop

def Step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({31,61}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({31,61}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))


abbrev State := ℕ × ℕ × ℕ × Finset ℕ
def Forest : Family
  | 0 => fun _ _ _ _ => False
  | n+1 => fun b c D X => Step (fun _ => Forest n) n b c D X

def Composite (ds : List ℕ) (q : ℕ) : Prop :=
  q < 2 ∨ ∃ d∈ds, 1 < d ∧ d < q ∧ q%d = 0

instance (ds : List ℕ) (q : ℕ) : Decidable (Composite ds q) := by
  unfold Composite
  infer_instance

theorem prime_survives (ds : List ℕ) {q : ℕ} (hp : q.Prime) : ¬ Composite ds q := by
  rintro (hlt | ⟨d,_,hlo,hhi,hd⟩)
  · exact (not_lt_of_ge hp.two_le) hlt
  · rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

def Local (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=ordinary 1 j U
    1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=ordinary k j U
    1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=ordinary k j U
    1 ≤ k.val → b<y → y<z → y∉({31,61}:Finset ℕ) →
    (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
instance (ds : List ℕ) (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State) :
    Decidable (Local ds b c D X z H e cost rate kids) := by
  dsimp only [Local]
  infer_instance

theorem verified {l b c D z H e : ℕ} {X : Finset ℕ} (ds : List ℕ)
    (cost : ℕ→ℚ) (rate : ℚ) (kids : List State)
    (h : Local ds b c D X z H e cost rate kids)
    (next : ∀ s∈kids, Forest l s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Forest (l+1) b c D X := by
  change Step Forest l b c D X
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  right
  refine ⟨z,H,e,cost,rate,he,hH,hr,hbase,hprice,?_,?_,?_,hgap,?_⟩
  · intro k
    rcases hm k with ha|ha|ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl (fun hp => prime_survives ds hp ha))
  · dsimp only
    intro j U hU hj hlo hhi hmod hp
    exact prime_survives ds hp (hd j U hU hj hlo hhi hmod)
  · dsimp only
    intro k j U hU hk hlo hhi hp hordinary
    exact (hfee k j U hU hk hlo hhi hordinary).resolve_right (prime_survives ds hp)
  · dsimp only
    intro k j U hU hk hlo hhi hp hn
    exact next _ ((hkid k j U hU hk hlo hhi hn).resolve_right (prime_survives ds hp))

theorem enough {l b c D : ℕ} {X : Finset ℕ} (h : 2*(3^(c+1)*(∏f∈X,f)) ≤ D) :
    Forest (l+1) b c D X :=
  Or.inl h

open SeventeenFrontier

set_option maxHeartbeats 2400000 in
theorem sound {l b c D : ℕ} {X : Finset ℕ} (w : Forest l b c D X) :
    ∀ {a s : ℕ} {P : Finset ℕ}
  (large : 100 ≤ a) (primes : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({31,61}:Finset ℕ))
  (above : ∀p∈P,b<p) (endpoints : ∀f∈X,f.Prime ∧ 3<f ∧ f ≤ b)
  (seed_mem : s∈P) (seed_div : s∣2^a+1) (seed_mod : s%3=2)
  (seed_res : s%2097152=1) (seed_floor : 2097153 ≤ s)
  (balance : (2^a+1)*D*(∏q∈P,(q+1))=2^(a+1)*(3^(c+1)*(∏f∈X,f))*(∏q∈P,q)), False := by
  induction l generalizing b c D X with
  | zero => exact False.elim (show False from w)
  | succ l ih =>
    intro a s P large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
    rcases w with full | ⟨z,H,e,cost,rate,he,hH,aff,cr,ce,me,se,tab,cl,sub⟩
    · exact full_cut full large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
    have tail : (∀q∈P,z ≤ q) → False := by
      apply finite_cut he hH aff cr ce me _ tab cl large primes above endpoints seed_mem seed_div seed_mod seed_res seed_floor balance
      intro j U hu
      dsimp only
      intro jp lo hi res
      exact se j U hu jp ((min_le_right _ _).trans lo) (hi.trans (le_max_right _ _)) res
    have noSeed (j : Fin (c+2)) (U : Finset ℕ) (hu : U∈X.powerset) :
        let y:=(fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U
        1 ≤ j.val → b<y → y<z → y%2097152=1 → ¬y.Prime := by
      dsimp only
      intro jp lo hi res
      exact se j U hu jp ((min_le_left _ _).trans lo) ((Nat.le_pred_of_lt hi).trans (le_max_left _ _)) res
    let p := P.min' ⟨s,seed_mem⟩
    have pm : p∈P := P.min'_mem _
    have least (q) (hq:q∈P) : p ≤ q := P.min'_le q hq
    have small : p<z := by
      by_contra! h
      exact tail (fun q hq => h.trans (least q hq))
    have gt := above p pm
    have pr (q) (hq:q∈P) := And.intro (primes q hq).1 (primes q hq).2.1
    have px (f) (hf:f∈X) := (endpoints f hf).1
    have no2 : 2∉X := fun h => (by have hh := (endpoints 2 h).2.1; exact (by decide : ¬3<2) hh)
    have no3 : 3∉X := fun h => (by exact (lt_irrefl _) (endpoints 3 h).2.1)
    have use3 : 3∣s+1 := by clear * - seed_mod; omega
    by_cases isSeed : p=s
    · have m (q) (hq:q∈P) : s ≤ q := isSeed ▸ least q hq
      rcases seed_alternatives pr px no2 no3 seed_mem seed_res seed_mod m balance with bad|⟨j,jp,jc,sh⟩
      · clear * - bad seed_floor; omega
      · let U := X.filter (fun f=>f∣s+1)
        have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) 1 j U=s := by
          change s+1=2*3^j*(∏f∈U,f) at sh
          dsimp only
          rw [pow_one,←sh]; omega
        have bad := noSeed ⟨j,by omega⟩ U (mem_powerset.mpr (filter_subset _ _))
        dsimp only at bad
        dsimp only at y
        rw [y,←isSeed] at bad
        exact bad jp gt small (isSeed ▸ seed_res) (pr p pm).1
    · obtain ⟨k,kp,kz,jc,us,sh⟩ := terminal_coordinates pr px no2 no3 seed_mem use3 balance
          pm isSeed (least_has_no_child pr pm least) (Nat.le_of_lt small)
      let j := (((p+1)/2^((p+1).factorization 2))).factorization 3
      let U := X.filter (fun f=>f∣((p+1)/2^((p+1).factorization 2)))
      have shape : p+1=2^k*3^j*(∏f∈U,f) := sh
      have y : (fun (k j : ℕ) (U : Finset ℕ) => 2^k*3^j*(∏f∈U,f)-1) k j U=p := by dsimp only; rw [←shape]; omega
      have next := sub ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
      dsimp only [ordinary] at next
      dsimp only at y
      rw [y] at next
      have child := next kp gt small (pr p pm).1 (primes p pm).2.2
      have fresh : p∉X := fun h => (Nat.not_le_of_lt gt) (endpoints p h).2.2
      refine ih child (a:=a) (P:=P.erase p) (s:=s) large (fun q hq=>primes q (mem_of_mem_erase hq))
        (fun q hq => lt_of_le_of_ne (least q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm)
        ?_ (mem_erase.mpr ⟨Ne.symm isSeed,seed_mem⟩) seed_div seed_mod seed_res seed_floor ?_
      · intro f hf
        rcases mem_insert.mp hf with rfl|h
        · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
        · have hX := endpoints f (mem_sdiff.mp h).1
          exact ⟨hX.1,hX.2.1,hX.2.2.trans (Nat.le_of_lt gt)⟩
      · exact successor_balance pm fresh (mem_powerset.mp us) jc
          (fun f h => (px f h).pos) shape balance


/-- A compact certificate reuses named states when several branches meet. -/
abbrev Good (l : ℕ) (s : State) : Prop := Forest l s.1 s.2.1 s.2.2.1 s.2.2.2

private def prices (xs : List (ℕ × ℚ)) (fallback : ℚ) (p : ℕ) : ℚ :=
  match xs with
  | [] => fallback
  | (x,w)::rest => if p=x then w else prices rest fallback p

/-- Every arithmetic state in this branch has exhausted its ternary budget.
    Enumerate each subset once, then check the binary coordinates belonging to it. -/
private def LocalZero (ds : List ℕ) (b D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3 * (∏ f ∈ X, f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f ∈ X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q := 2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ U ∈ X.powerset, let q := ordinary 1 1 U
    min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ U ∈ X.powerset, ∀ k : Fin ((H+1).log2+1), let q := ordinary k 0 U
    1 ≤ k.val → z ≤ q → q ≤ H → U.Nonempty →
    2/((q:ℚ)-1) ≤ (∑ f ∈ U, cost f) ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    (∑ f ∈ X, cost f) < 1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ U ∈ X.powerset, ∀ k : Fin ((z+1).log2+1), let y := ordinary k 0 U
    1 ≤ k.val → b<y → y<z → y∉({31,61}:Finset ℕ) →
    (y,0,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
private instance (ds : List ℕ) (b D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) :
    Decidable (LocalZero ds b D X z H e cost rate kids) := by
  dsimp only [LocalZero]
  infer_instance

private def LocalFast (ds : List ℕ) (b D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) : Prop :=
  let K := 3 * (∏ f ∈ X, f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f ∈ X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q := 2^k.val-1
    q<z ∨ q∈({31,61}:Finset ℕ) ∨ Composite ds q) ∧
  (∀ U ∈ X.powerset, let q := ordinary 1 1 U
    min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → Composite ds q) ∧
  (∀ U ∈ X.powerset, U.Nonempty → ordinary 1 0 U ≤ H →
    (1 < max z (ordinary 1 0 U) ∧ 2/(((max z (ordinary 1 0 U):ℕ):ℚ)-1) ≤ ∑ f ∈ U,cost f) ∨
    ∀ k : Fin ((H+1).log2+1), let q := ordinary k 0 U
    1 ≤ k.val → z ≤ q → q ≤ H →
    2/((q:ℚ)-1) ≤ (∑ f ∈ U, cost f) ∨ Composite ds q) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
    (∑ f ∈ X, cost f) < 1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ U ∈ X.powerset, ordinary 1 0 U < z → ∀ k : Fin ((z+1).log2+1), let y := ordinary k 0 U
    1 ≤ k.val → b<y → y<z → y∉({31,61}:Finset ℕ) →
    (y,0,D*2^k.val,insert y (X \ U)) ∈ kids ∨ Composite ds y

set_option synthInstance.maxSize 2048 in
private instance (ds : List ℕ) (b D : ℕ) (X : Finset ℕ) (z H e : ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) :
    Decidable (LocalFast ds b D X z H e cost rate kids) := by
  dsimp only [LocalFast]
  infer_instance


private theorem first_dyadic_le {k : ℕ} (hk : 1 ≤ k) (U : Finset ℕ) :
    ordinary 1 0 U ≤ ordinary k 0 U := by
  unfold ordinary
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk))) 1

private theorem local_zero_of_fast {ds : List ℕ} {b D : ℕ} {X : Finset ℕ} {z H e : ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} {kids : List State}
    (h : LocalFast ds b D X z H e cost rate kids) : LocalZero ds b D X z H e cost rate kids := by
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  refine ⟨he,hH,hr,hbase,hprice,hm,hd,?_,hgap,?_⟩
  · intro U hU k
    dsimp only
    intro hk hlo hhi nonempty
    have seed := first_dyadic_le hk U
    rcases hfee U hU nonempty (seed.trans hhi) with ⟨one,cheap⟩ | check
    · left
      have t : (1:ℚ) < (max z (ordinary 1 0 U) : ℕ) := by exact_mod_cast one
      have q : ((max z (ordinary 1 0 U) : ℕ) : ℚ) ≤ ordinary k 0 U := by
        exact_mod_cast max_le hlo seed
      exact (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2) (by linarith)
        (by linarith : ((max z (ordinary 1 0 U) : ℕ):ℚ)-1 ≤ (ordinary k 0 U:ℚ)-1)).trans cheap
    · exact check k hk hlo hhi
  · intro U hU k
    dsimp only
    intro hk hb hz hnot
    exact hkid U hU (lt_of_le_of_lt (first_dyadic_le hk U) hz) k hk hb hz hnot

private theorem local_of_zero {ds : List ℕ} {b D : ℕ} {X : Finset ℕ} {z H e : ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} {kids : List State}
    (h : LocalZero ds b D X z H e cost rate kids) : Local ds b 0 D X z H e cost rate kids := by
  obtain ⟨he,hH,hr,hbase,hprice,hm,hd,hfee,hgap,hkid⟩ := h
  refine ⟨he,hH,?_,hbase,hprice,hm,?_,?_,?_,?_⟩
  · simpa using hr
  · intro j U hU
    fin_cases j
    · simp
    · simpa using hd U hU
  · intro k j U hU
    have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    simpa [hj] using hfee U hU k
  · simpa using hgap
  · intro k j U hU
    have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    simpa [hj] using hkid U hU k

private theorem replay {l : ℕ} {s : State} (z H e : ℕ) (ds : List ℕ)
    (cost : ℕ → ℚ) (rate : ℚ) (kids : List State) (zeroBudget : s.2.1 = 0)
    (localCheck : LocalFast ds s.1 s.2.2.1 s.2.2.2 z H e cost rate kids)
    (next : ∀ t ∈ kids, Good l t) : Good (l+1) s := by
  refine verified (l := l) (b := s.1) (c := s.2.1) (D := s.2.2.1) (X := s.2.2.2)
    (z := z) (H := H) (e := e) ds cost rate kids ?_ next
  simpa only [zeroBudget] using local_of_zero (local_zero_of_fast localCheck)

private theorem emptyChildren {l : ℕ} : ∀ t ∈ ([] : List State), Good l t := by simp

private theorem addChild {l : ℕ} {s : State} {xs : List State}
    (first : Good l s) (tail : ∀ t ∈ xs, Good l t) :
    ∀ t ∈ s :: xs, Good l t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact first
  · exact tail t h


private theorem small_prime : ∀ q : Fin 20, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
    q.val ∈ ({5,7,11,13,17,19,31,61} : Finset ℕ) := by decide

set_option maxHeartbeats 1600000 in
theorem from_root (root : Good 24 (19,0,262144,({11,13,17,19}:Finset ℕ))) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := by
  classical
  refine ⟨0,?_⟩
  intro m r t Q hm hdiv hr hr3 hr2 hrt members _ balance
  exfalso
  have hm100 : 100 ≤ m := (by decide : 100 ≤ 1048576).trans
    (Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 64) hm) hdiv)
  have hrlo : 2097153 ≤ r := by
    clear * - hr hr2
    by_contra! small
    have h1 : r = 1 := by omega
    exact hr.ne_one h1
  have hrQ : r ∉ Q := fun h => (members r h).2.2.2.1 rfl
  let P := insert r Q
  have aboveQ (q : ℕ) (hq : q ∈ Q) : 19 < q := by
    obtain ⟨hp,h2,h3,_,hbad⟩ := members q hq
    by_contra! small
    exact hbad (small_prime ⟨q,Nat.lt_succ_of_le small⟩ hp h2 h3)
  have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p ∧ p ∉ ({31,61}:Finset ℕ) := by
    rcases mem_insert.mp hp with rfl|h
    · refine ⟨hr,lt_of_lt_of_le (by decide : 3 < 2097153) hrlo,?_⟩
      have h31 : p ≠ 31 := ne_of_gt (lt_of_lt_of_le (by decide : 31 < 2097153) hrlo)
      have h61 : p ≠ 61 := ne_of_gt (lt_of_lt_of_le (by decide : 61 < 2097153) hrlo)
      simp [h31,h61]
    · have hs : ({31,61}:Finset ℕ) ⊆ {5,7,11,13,17,19,31,61} := by decide
      exact ⟨(members p h).1,lt_trans (by decide : 3 < 19) (aboveQ p h),fun he => (members p h).2.2.2.2 (hs he)⟩
  have above (q : ℕ) (hq : q ∈ P) : 19 < q := by
    rcases mem_insert.mp hq with rfl|h
    · exact lt_of_lt_of_le (by decide : 19 < 2097153) hrlo
    · exact aboveQ q h
  have ends : ∀ f ∈ ({11,13,17,19}:Finset ℕ), f.Prime ∧ 3 < f ∧ f ≤ 19 := by decide
  have bal : (2^m+1)*262144*(∏p∈P,(p+1)) =
      2^(m+1)*(3^(0+1)*(∏f ∈ ({11,13,17,19}:Finset ℕ),f))*(∏p∈P,p) := by
    have k : 3^(0+1)*(∏f ∈ ({11,13,17,19}:Finset ℕ),f) = 138567 := by decide
    simp only [P,prod_insert hrQ,k]
    calc
      (2^m+1)*262144*((r+1)*∏p∈Q,(p+1)) =
          r*(262144*(2^m+1+t)*(∏p∈Q,(p+1))) := by rw [←hrt]; ring
      _ = _ := by rw [balance]; ring
  exact sound root hm100 pr above ends (mem_insert_self _ _) ⟨t,hrt.symm⟩ hr3 hr2 hrlo bal

private abbrev s0 : State := (19,0,262144,{11,13,17,19})
private abbrev s1 : State := (37,0,524288,{11,13,17,37})
private abbrev s2 : State := (43,0,2097152,{13,17,37,43})
private abbrev s3 : State := (67,0,8388608,{13,37,43,67})
private abbrev s4 : State := (73,0,4194304,{13,17,43,73})
private abbrev s5 : State := (103,0,16777216,{17,37,43,103})
private abbrev s6 : State := (127,0,268435456,{13,17,37,43,127})
private abbrev s7 : State := (271,0,33554432,{13,37,43,271})
private abbrev s8 : State := (541,0,67108864,{13,37,43,541})
private abbrev s9 : State := (1117,0,134217728,{37,541,1117})
private abbrev s10 : State := (1663,0,8589934592,{37,43,541,1663})
private abbrev s11 : State := (3181,0,134217728,{13,541,3181})
private abbrev s12 : State := (4327,0,1073741824,{13,3181,4327})
private abbrev s13 : State := (6361,0,268435456,{13,541,6361})
private abbrev s14 : State := (8191,0,1099511627776,{13,541,3181,8191})
private abbrev s15 : State := (25447,0,1073741824,{13,541,25447})
private abbrev s16 : State := (50893,0,2147483648,{13,541,50893})
private abbrev s17 : State := (56263,0,17179869184,{50893,56263})
private abbrev s18 : State := (69247,0,274877906944,{13,50893,69247})
private abbrev s19 : State := (131071,0,36028797018963968,{13,50893,69247,131071})
private abbrev s20 : State := (3847,0,536870912,{43,541,3847})
private abbrev s21 : State := (4327,0,4294967296,{43,3847,4327})
private abbrev s22 : State := (5503,0,68719476736,{541,3847,5503})
private abbrev s23 : State := (8191,0,4398046511104,{43,541,3847,8191})
private abbrev s24 : State := (16381,0,8796093022208,{43,541,3847,16381})
private abbrev s25 : State := (69247,0,562949953421312,{43,3847,8191,69247})
private abbrev s26 : State := (131071,0,73786976294838206464,{43,3847,8191,69247,131071})
private abbrev s27 : State := (138493,0,147573952589676412928,{43,3847,8191,131071,138493})
private abbrev s28 : State := (262111,0,4722366482869645213696,{43,3847,131071,138493,262111})
private abbrev s29 : State := (524221,0,9444732965739290427392,{43,3847,131071,138493,524221})
private abbrev s30 : State := (524287,0,4951760157141521099596496896,{43,3847,131071,138493,524221,524287})
private abbrev s31 : State := (1048573,0,9903520314283042199192993792,{43,3847,131071,138493,524221,1048573})
private abbrev s32 : State := (1323367,0,39614081257132168796771975168,{131071,138493,524221,524287,1323367})
private abbrev s33 : State := (4194271,0,158456325028528675187087900672,{43,3847,138493,524221,524287,4194271})
private abbrev s34 : State := (524287,0,2475880078570760549798248448,{43,3847,131071,138493,262111,524287})
private abbrev s35 : State := (1048573,0,4951760157141521099596496896,{43,3847,131071,138493,262111,1048573})
private abbrev s36 : State := (1323367,0,39614081257132168796771975168,{131071,138493,262111,1048573,1323367})
private abbrev s37 : State := (2646733,0,79228162514264337593543950336,{131071,138493,262111,1048573,2646733})
private abbrev s38 : State := (4194271,0,2535301200456458802993406410752,{138493,262111,1048573,2646733,4194271})
private abbrev s39 : State := (524287,0,77371252455336267181195264,{43,3847,8191,131071,138493,524287})
private abbrev s40 : State := (262111,0,2361183241434822606848,{43,3847,69247,131071,262111})
private abbrev s41 : State := (524221,0,4722366482869645213696,{43,3847,69247,131071,524221})
private abbrev s42 : State := (138493,0,1125899906842624,{43,3847,8191,138493})
private abbrev s43 : State := (131071,0,576460752303423488,{43,541,3847,8191,131071})
private abbrev s44 : State := (4327,0,536870912,{13,37,43,4327})
private abbrev s45 : State := (5503,0,68719476736,{13,37,4327,5503})
private abbrev s46 : State := (8191,0,562949953421312,{13,37,4327,5503,8191})
private abbrev s47 : State := (15391,0,2199023255552,{4327,5503,15391})
private abbrev s48 : State := (112501,0,137438953472,{37,5503,112501})
private abbrev s49 : State := (131071,0,9007199254740992,{13,37,4327,5503,131071})
private abbrev s50 : State := (246271,0,35184372088832,{4327,5503,246271})
private abbrev s51 : State := (524287,0,18446744073709551616,{4327,5503,246271,524287})
private abbrev s52 : State := (1048573,0,36893488147419103232,{4327,5503,246271,1048573})
private abbrev s53 : State := (407221,0,137438953472,{13,4327,407221})
private abbrev s54 : State := (524287,0,72057594037927936,{13,4327,407221,524287})
private abbrev s55 : State := (1048573,0,144115188075855872,{13,4327,407221,1048573})
private abbrev s56 : State := (524287,0,36028797018963968,{13,37,4327,5503,524287})
private abbrev s57 : State := (572311,0,288230376151711744,{37,4327,524287,572311})
private abbrev s58 : State := (1048573,0,576460752303423488,{37,4327,572311,1048573})
private abbrev s59 : State := (1144621,0,1152921504606846976,{37,4327,1048573,1144621})
private abbrev s60 : State := (1280791,0,9223372036854775808,{1048573,1144621,1280791})
private abbrev s61 : State := (1144621,0,576460752303423488,{37,4327,524287,1144621})
private abbrev s62 : State := (8191,0,4398046511104,{13,37,43,4327,8191})
private abbrev s63 : State := (15391,0,140737488355328,{43,4327,8191,15391})
private abbrev s64 : State := (16381,0,281474976710656,{43,4327,15391,16381})
private abbrev s65 : State := (30781,0,281474976710656,{43,4327,8191,30781})
private abbrev s66 : State := (123127,0,1125899906842624,{43,4327,8191,123127})
private abbrev s67 : State := (131071,0,18446744073709551616,{43,4327,8191,15391,131071})
private abbrev s68 : State := (262111,0,4503599627370496,{43,4327,15391,262111})
private abbrev s69 : State := (372121,0,281474976710656,{8191,15391,372121})
private abbrev s70 : State := (492511,0,4503599627370496,{43,4327,8191,492511})
private abbrev s71 : State := (524287,0,73786976294838206464,{43,4327,8191,15391,524287})
private abbrev s72 : State := (1048447,0,18014398509481984,{43,4327,15391,1048447})
private abbrev s73 : State := (2096893,0,36028797018963968,{43,4327,15391,2096893})
private abbrev s74 : State := (5953951,0,576460752303423488,{15391,1048447,5953951})
private abbrev s75 : State := (16381,0,8796093022208,{13,37,43,4327,16381})
private abbrev s76 : State := (71551,0,1125899906842624,{37,4327,16381,71551})
private abbrev s77 : State := (112501,0,17592186044416,{37,43,16381,112501})
private abbrev s78 : State := (131071,0,1152921504606846976,{13,37,43,4327,16381,131071})
private abbrev s79 : State := (165463,0,70368744177664,{4327,16381,165463})
private abbrev s80 : State := (246271,0,4503599627370496,{43,4327,16381,246271})
private abbrev s81 : State := (372121,0,9007199254740992,{16381,246271,372121})
private abbrev s82 : State := (524287,0,2361183241434822606848,{43,4327,16381,246271,524287})
private abbrev s83 : State := (372121,0,17592186044416,{13,37,16381,372121})
private abbrev s84 : State := (524287,0,9223372036854775808,{13,37,16381,372121,524287})
private abbrev s85 : State := (1048573,0,18446744073709551616,{13,37,16381,372121,1048573})
private abbrev s86 : State := (3940351,0,75557863725914323419136,{16381,372121,524287,3940351})
private abbrev s87 : State := (524287,0,4611686018427387904,{13,37,43,4327,16381,524287})
private abbrev s88 : State := (1048573,0,9223372036854775808,{13,37,43,4327,16381,1048573})
private abbrev s89 : State := (5503,0,8589934592,{13,37,541,5503})
private abbrev s90 : State := (8191,0,70368744177664,{13,37,541,5503,8191})
private abbrev s91 : State := (15391,0,2251799813685248,{541,5503,8191,15391})
private abbrev s92 : State := (16381,0,4503599627370496,{541,5503,15391,16381})
private abbrev s93 : State := (30781,0,4503599627370496,{541,5503,8191,30781})
private abbrev s94 : State := (61561,0,9007199254740992,{541,5503,8191,61561})
private abbrev s95 : State := (69247,0,1152921504606846976,{5503,8191,61561,69247})
private abbrev s96 : State := (123121,0,18014398509481984,{541,5503,8191,123121})
private abbrev s97 : State := (131071,0,1180591620717411303424,{541,5503,8191,61561,131071})
private abbrev s98 : State := (262111,0,288230376151711744,{541,5503,61561,262111})
private abbrev s99 : State := (492487,0,72057594037927936,{541,5503,8191,492487})
private abbrev s100 : State := (524287,0,4722366482869645213696,{541,5503,8191,61561,524287})
private abbrev s101 : State := (1048447,0,604462909807314587353088,{541,5503,61561,524287,1048447})
private abbrev s102 : State := (1048573,0,9444732965739290427392,{541,5503,8191,61561,1048573})
private abbrev s103 : State := (4431871,0,38685626227668133590597632,{5503,8191,61561,524287,4431871})
private abbrev s104 : State := (16777183,0,151115727451828646838272,{541,5503,8191,61561,16777183})
private abbrev s105 : State := (1048447,0,1152921504606846976,{541,5503,61561,1048447})
private abbrev s106 : State := (2096893,0,2305843009213693952,{541,5503,61561,2096893})
private abbrev s107 : State := (4431871,0,18889465931478580854784,{5503,61561,2096893,4431871})
private abbrev s108 : State := (69247,0,576460752303423488,{5503,8191,30781,69247})
private abbrev s109 : State := (131071,0,75557863725914323419136,{5503,8191,30781,69247,131071})
private abbrev s110 : State := (138493,0,1152921504606846976,{5503,8191,30781,138493})
private abbrev s111 : State := (246247,0,4611686018427387904,{5503,8191,69247,246247})
private abbrev s112 : State := (262111,0,18446744073709551616,{5503,30781,69247,262111})
private abbrev s113 : State := (524287,0,302231454903657293676544,{5503,8191,30781,69247,524287})
private abbrev s114 : State := (1048447,0,38685626227668133590597632,{5503,30781,69247,524287,1048447})
private abbrev s115 : State := (1048573,0,77371252455336267181195264,{5503,30781,69247,1048447,1048573})
private abbrev s116 : State := (2096893,0,77371252455336267181195264,{5503,30781,69247,524287,2096893})
private abbrev s117 : State := (2215903,0,2475880078570760549798248448,{5503,30781,524287,2096893,2215903})
private abbrev s118 : State := (2215903,0,1237940039285380274899124224,{5503,30781,524287,1048447,2215903})
private abbrev s119 : State := (1048573,0,604462909807314587353088,{5503,8191,30781,69247,1048573})
private abbrev s120 : State := (2215903,0,19342813113834066795298816,{5503,8191,30781,1048573,2215903})
private abbrev s121 : State := (131071,0,590295810358705651712,{541,5503,8191,30781,131071})
private abbrev s122 : State := (246247,0,4722366482869645213696,{541,5503,8191,131071,246247})
private abbrev s123 : State := (262111,0,151115727451828646838272,{541,5503,131071,246247,262111})
private abbrev s124 : State := (524221,0,302231454903657293676544,{541,5503,131071,246247,524221})
private abbrev s125 : State := (524287,0,158456325028528675187087900672,{541,5503,131071,246247,524221,524287})
private abbrev s126 : State := (4194271,0,9671406556917033397649408,{541,5503,246247,524221,4194271})
private abbrev s127 : State := (4431871,0,79228162514264337593543950336,{5503,246247,524221,4194271,4431871})
private abbrev s128 : State := (524287,0,79228162514264337593543950336,{541,5503,131071,246247,262111,524287})
private abbrev s129 : State := (1048573,0,158456325028528675187087900672,{541,5503,131071,246247,262111,1048573})
private abbrev s130 : State := (4194271,0,2535301200456458802993406410752,{541,5503,246247,262111,524287,4194271})
private abbrev s131 : State := (4431871,0,20769187434139310514121985316880384,{5503,246247,262111,524287,4194271,4431871})
private abbrev s132 : State := (524287,0,2475880078570760549798248448,{541,5503,8191,131071,246247,524287})
private abbrev s133 : State := (1048447,0,316912650057057350374175801344,{541,5503,131071,246247,524287,1048447})
private abbrev s134 : State := (1048573,0,633825300114114700748351602688,{541,5503,131071,246247,1048447,1048573})
private abbrev s135 : State := (262111,0,18889465931478580854784,{541,5503,30781,131071,262111})
private abbrev s136 : State := (524221,0,37778931862957161709568,{541,5503,30781,131071,524221})
private abbrev s137 : State := (524287,0,19807040628566084398385987584,{541,5503,30781,131071,524221,524287})
private abbrev s138 : State := (1048573,0,39614081257132168796771975168,{541,5503,30781,131071,524221,1048573})
private abbrev s139 : State := (246247,0,36028797018963968,{541,5503,8191,246247})
private abbrev s140 : State := (69247,0,288230376151711744,{5503,8191,15391,69247})
private abbrev s141 : State := (123127,0,2305843009213693952,{5503,8191,69247,123127})
private abbrev s142 : State := (131071,0,302231454903657293676544,{5503,8191,69247,123127,131071})
private abbrev s143 : State := (138493,0,604462909807314587353088,{5503,8191,123127,131071,138493})
private abbrev s144 : State := (262111,0,19342813113834066795298816,{5503,123127,131071,138493,262111})
private abbrev s145 : State := (524221,0,38685626227668133590597632,{5503,123127,131071,138493,524221})
private abbrev s146 : State := (138493,0,4611686018427387904,{5503,8191,123127,138493})
private abbrev s147 : State := (131071,0,37778931862957161709568,{5503,8191,15391,69247,131071})
private abbrev s148 : State := (138493,0,75557863725914323419136,{5503,8191,15391,131071,138493})
private abbrev s149 : State := (16381,0,140737488355328,{13,37,541,5503,16381})
private abbrev s150 : State := (56263,0,1125899906842624,{37,5503,16381,56263})
private abbrev s151 : State := (69247,0,18014398509481984,{13,37,5503,16381,69247})
private abbrev s152 : State := (131071,0,2361183241434822606848,{13,37,5503,16381,69247,131071})
private abbrev s153 : State := (8191,0,549755813888,{13,37,43,541,8191})
private abbrev s154 : State := (15391,0,17592186044416,{43,541,8191,15391})
private abbrev s155 : State := (16381,0,35184372088832,{43,541,15391,16381})
private abbrev s156 : State := (67,0,2097152,{11,13,37,67})
private abbrev s157 : State := (73,0,4194304,{11,13,67,73})
private abbrev s158 : State := (103,0,33554432,{11,67,73,103})
private abbrev s159 : State := (127,0,536870912,{11,13,67,73,127})
private abbrev s160 : State := (571,0,16777216,{67,73,571})
private abbrev s161 : State := (1663,0,536870912,{11,67,73,1663})
private abbrev s162 : State := (1741,0,8388608,{11,73,1741})
private abbrev s163 : State := (2143,0,134217728,{11,13,73,2143})
private abbrev s164 : State := (2287,0,2147483648,{73,2143,2287})
private abbrev s165 : State := (7591,0,1073741824,{11,2143,7591})
private abbrev s166 : State := (8191,0,1099511627776,{11,13,73,2143,8191})
private abbrev s167 : State := (9151,0,8589934592,{73,2143,9151})
private abbrev s168 : State := (9343,0,17179869184,{11,13,2143,9343})
private abbrev s169 : State := (30367,0,4294967296,{11,2143,30367})
private abbrev s170 : State := (60733,0,8589934592,{11,2143,60733})
private abbrev s171 : State := (94291,0,34359738368,{60733,94291})
private abbrev s172 : State := (131071,0,1125899906842624,{11,2143,60733,131071})
private abbrev s173 : State := (524287,0,4503599627370496,{11,2143,60733,524287})
private abbrev s174 : State := (1048573,0,9007199254740992,{11,2143,60733,1048573})
private abbrev s175 : State := (1508671,0,288230376151711744,{60733,524287,1508671})
private abbrev s176 : State := (6034687,0,1152921504606846976,{60733,524287,6034687})
private abbrev s177 : State := (94291,0,17179869184,{30367,94291})
private abbrev s178 : State := (131071,0,2251799813685248,{30367,94291,131071})
private abbrev s179 : State := (524287,0,1180591620717411303424,{30367,94291,131071,524287})
private abbrev s180 : State := (4194271,0,72057594037927936,{30367,94291,4194271})
private abbrev s181 : State := (131071,0,562949953421312,{11,2143,30367,131071})
private abbrev s182 : State := (36607,0,34359738368,{73,2143,36607})
private abbrev s183 : State := (131071,0,4503599627370496,{73,2143,36607,131071})
private abbrev s184 : State := (149503,0,9223372036854775808,{2143,36607,131071,149503})
private abbrev s185 : State := (55717,0,268435456,{11,73,55717})
private abbrev s186 : State := (131071,0,35184372088832,{11,73,55717,131071})
private abbrev s187 : State := (94291,0,536870912,{13,73,94291})
private abbrev s188 : State := (2287,0,67108864,{67,73,2287})
private abbrev s189 : State := (8191,0,549755813888,{67,73,2287,8191})
private abbrev s190 : State := (9343,0,8589934592,{67,2287,9343})
private abbrev s191 : State := (9781,0,134217728,{2287,9781})
private abbrev s192 : State := (34303,0,34359738368,{73,2287,34303})
private abbrev s193 : State := (6967,0,33554432,{11,73,6967})
private abbrev s194 : State := (8191,0,274877906944,{11,73,6967,8191})
private abbrev s195 : State := (9343,0,35184372088832,{11,6967,8191,9343})
private abbrev s196 : State := (13933,0,70368744177664,{11,8191,9343,13933})
private abbrev s197 : State := (16381,0,140737488355328,{11,9343,13933,16381})
private abbrev s198 : State := (131071,0,18446744073709551616,{11,9343,13933,16381,131071})
private abbrev s199 : State := (524287,0,9671406556917033397649408,{11,9343,13933,16381,131071,524287})
private abbrev s200 : State := (720763,0,38685626227668133590597632,{9343,13933,131071,524287,720763})
private abbrev s201 : State := (1048573,0,77371252455336267181195264,{9343,13933,131071,720763,1048573})
private abbrev s202 : State := (1783423,0,9903520314283042199192993792,{9343,131071,720763,1048573,1783423})
private abbrev s203 : State := (4194271,0,316912650057057350374175801344,{9343,720763,1048573,1783423,4194271})
private abbrev s204 : State := (33554167,0,2535301200456458802993406410752,{9343,720763,1048573,1783423,33554167})
private abbrev s205 : State := (1783423,0,4951760157141521099596496896,{9343,131071,524287,720763,1783423})
private abbrev s206 : State := (1048573,0,19342813113834066795298816,{11,9343,13933,16381,131071,1048573})
private abbrev s207 : State := (1644367,0,309485009821345068724781056,{13933,16381,131071,1048573,1644367})
private abbrev s208 : State := (1783423,0,39614081257132168796771975168,{16381,131071,1048573,1644367,1783423})
private abbrev s209 : State := (16381,0,70368744177664,{11,6967,9343,16381})
private abbrev s210 : State := (13933,0,549755813888,{11,73,8191,13933})
private abbrev s211 : State := (9343,0,4294967296,{11,6967,9343})
private abbrev s212 : State := (7591,0,33554432,{11,67,7591})
private abbrev s213 : State := (8191,0,274877906944,{11,67,7591,8191})
private abbrev s214 : State := (8191,0,34359738368,{11,13,67,73,8191})
private abbrev s215 : State := (9151,0,2199023255552,{67,73,8191,9151})
private abbrev s216 : State := (9343,0,281474976710656,{67,8191,9151,9343})
private abbrev s217 : State := (16381,0,562949953421312,{67,9151,9343,16381})
private abbrev s218 : State := (18301,0,1125899906842624,{67,9343,16381,18301})
private abbrev s219 : State := (34303,0,576460752303423488,{9343,16381,18301,34303})
private abbrev s220 : State := (131071,0,75557863725914323419136,{9343,16381,18301,34303,131071})
private abbrev s221 : State := (146407,0,604462909807314587353088,{9343,16381,34303,131071,146407})
private abbrev s222 : State := (18301,0,562949953421312,{67,8191,9343,18301})
private abbrev s223 : State := (9781,0,4398046511104,{8191,9151,9781})
private abbrev s224 : State := (16381,0,8796093022208,{9151,9781,16381})
private abbrev s225 : State := (18301,0,17592186044416,{9781,16381,18301})
private abbrev s226 : State := (16381,0,4398046511104,{67,73,9151,16381})
private abbrev s227 : State := (9343,0,4398046511104,{11,13,67,8191,9343})
private abbrev s228 : State := (9781,0,68719476736,{11,13,8191,9781})
private abbrev s229 : State := (103,0,16777216,{11,37,67,103})
private abbrev s230 : State := (127,0,2147483648,{11,37,67,103,127})
private abbrev s231 : State := (823,0,134217728,{11,37,67,823})
private abbrev s232 : State := (127,0,268435456,{11,13,37,67,127})
private abbrev s233 : State := (73,0,1048576,{11,13,17,73})
private abbrev s234 : State := (103,0,8388608,{11,17,73,103})
private abbrev s235 : State := (127,0,1073741824,{11,17,73,103,127})
private abbrev s236 : State := (271,0,134217728,{11,73,103,271})
private abbrev s237 : State := (541,0,268435456,{11,73,103,541})
private abbrev s238 : State := (823,0,2147483648,{11,73,541,823})
private abbrev s239 : State := (4327,0,2147483648,{11,73,103,4327})
private abbrev s240 : State := (8191,0,2199023255552,{11,73,103,541,8191})
private abbrev s241 : State := (9343,0,281474976710656,{11,103,541,8191,9343})
private abbrev s242 : State := (13183,0,281474976710656,{11,73,541,8191,13183})
private abbrev s243 : State := (16381,0,4398046511104,{11,73,103,541,16381})
private abbrev s244 : State := (18127,0,35184372088832,{73,541,8191,18127})
private abbrev s245 : State := (69247,0,281474976710656,{11,73,103,8191,69247})
private abbrev s246 : State := (131071,0,36893488147419103232,{11,73,103,8191,69247,131071})
private abbrev s247 : State := (138493,0,562949953421312,{11,73,103,8191,138493})
private abbrev s248 : State := (149503,0,576460752303423488,{11,103,8191,69247,149503})
private abbrev s249 : State := (210943,0,576460752303423488,{11,73,8191,69247,210943})
private abbrev s250 : State := (262111,0,18446744073709551616,{11,73,69247,210943,262111})
private abbrev s251 : State := (524287,0,302231454903657293676544,{11,73,8191,69247,210943,524287})
private abbrev s252 : State := (1048447,0,73786976294838206464,{11,73,69247,210943,1048447})
private abbrev s253 : State := (2215903,0,18446744073709551616,{11,73,8191,210943,2215903})
private abbrev s254 : State := (3289087,0,2361183241434822606848,{8191,69247,210943,3289087})
private abbrev s255 : State := (5766463,0,36893488147419103232,{73,69247,210943,5766463})
private abbrev s256 : State := (9281491,0,2305843009213693952,{73,8191,69247,9281491})
private abbrev s257 : State := (38273023,0,1208925819614629174706176,{8191,69247,9281491,38273023})
private abbrev s258 : State := (2147483647,0,2596148429267413814265248164610048,{8191,69247,9281491,38273023,2147483647})
private abbrev s259 : State := (240607,0,9007199254740992,{11,8191,69247,240607})
private abbrev s260 : State := (262111,0,288230376151711744,{11,69247,240607,262111})
private abbrev s261 : State := (524287,0,4722366482869645213696,{11,8191,69247,240607,524287})
private abbrev s262 : State := (1048447,0,1152921504606846976,{11,69247,240607,1048447})
private abbrev s263 : State := (2215903,0,288230376151711744,{11,8191,240607,2215903})
private abbrev s264 : State := (5766463,0,18446744073709551616,{240607,2215903,5766463})
private abbrev s265 : State := (7699423,0,590295810358705651712,{2215903,5766463,7699423})
private abbrev s266 : State := (7699423,0,9223372036854775808,{11,8191,2215903,7699423})
private abbrev s267 : State := (262111,0,9007199254740992,{11,73,103,69247,262111})
private abbrev s268 : State := (290047,0,2305843009213693952,{73,69247,262111,290047})
private abbrev s269 : State := (524221,0,18014398509481984,{11,73,103,69247,524221})
private abbrev s270 : State := (524287,0,4722366482869645213696,{11,73,103,69247,262111,524287})
private abbrev s271 : State := (962431,0,1152921504606846976,{11,69247,262111,962431})
private abbrev s272 : State := (1924861,0,2305843009213693952,{11,69247,262111,1924861})
private abbrev s273 : State := (2215903,0,36893488147419103232,{11,262111,962431,2215903})
private abbrev s274 : State := (677551423,0,73786976294838206464,{69247,262111,677551423})
private abbrev s275 : State := (2215903,0,288230376151711744,{11,73,103,262111,2215903})
private abbrev s276 : State := (3289087,0,1180591620717411303424,{103,262111,2215903,3289087})
private abbrev s277 : State := (290047,0,72057594037927936,{73,8191,69247,290047})
private abbrev s278 : State := (524287,0,37778931862957161709568,{73,8191,69247,290047,524287})
private abbrev s279 : State := (580093,0,144115188075855872,{73,8191,69247,580093})
private abbrev s280 : State := (1048447,0,9223372036854775808,{73,69247,290047,1048447})
private abbrev s281 : State := (2096893,0,18446744073709551616,{73,69247,290047,2096893})
private abbrev s282 : State := (2215903,0,295147905179352825856,{73,290047,1048447,2215903})
private abbrev s283 : State := (38273023,0,154742504910672534362390528,{290047,1048447,2215903,38273023})
private abbrev s284 : State := (42346861,0,590295810358705651712,{1048447,2215903,42346861})
private abbrev s285 : State := (524287,0,147573952589676412928,{11,73,103,8191,69247,524287})
private abbrev s286 : State := (962431,0,18889465931478580854784,{11,8191,69247,524287,962431})
private abbrev s287 : State := (1048447,0,2417851639229258349412352,{11,69247,524287,962431,1048447})
private abbrev s288 : State := (1048573,0,4835703278458516698824704,{11,69247,962431,1048447,1048573})
private abbrev s289 : State := (1924861,0,9671406556917033397649408,{11,69247,1048447,1048573,1924861})
private abbrev s290 : State := (2096893,0,9671406556917033397649408,{11,69247,962431,1048573,2096893})
private abbrev s291 : State := (2215903,0,154742504910672534362390528,{11,962431,1048447,1048573,2215903})
private abbrev s292 : State := (46131667,0,19342813113834066795298816,{69247,962431,1048573,46131667})
private abbrev s293 : State := (2147477503,0,39614081257132168796771975168,{69247,962431,46131667,2147477503})
private abbrev s294 : State := (2147483647,0,41538374868278621028243970633760768,{69247,962431,1048573,46131667,2147483647})
private abbrev s295 : State := (46137211,0,19342813113834066795298816,{69247,962431,1048447,46137211})
private abbrev s296 : State := (92274421,0,38685626227668133590597632,{69247,962431,1048447,92274421})
private abbrev s297 : State := (2147483647,0,41538374868278621028243970633760768,{69247,962431,1048447,46137211,2147483647})
private abbrev s298 : State := (8588877823,0,158456325028528675187087900672,{69247,962431,46137211,8588877823})
private abbrev s299 : State := (9076342783,0,20769187434139310514121985316880384,{962431,46137211,8588877823,9076342783})
private abbrev s300 : State := (1924861,0,4835703278458516698824704,{11,69247,524287,1048447,1924861})
private abbrev s301 : State := (2096893,0,9671406556917033397649408,{11,69247,524287,1924861,2096893})
private abbrev s302 : State := (2215903,0,154742504910672534362390528,{11,524287,1048447,1924861,2215903})
private abbrev s303 : State := (16777183,0,4951760157141521099596496896,{11,1048447,1924861,2215903,16777183})
private abbrev s304 : State := (46131667,0,618970019642690137449562112,{524287,1924861,2215903,46131667})
private abbrev s305 : State := (61595551,0,4951760157141521099596496896,{11,524287,1048447,2215903,61595551})
private abbrev s306 : State := (738197503,0,10384593717069655257060992658440192,{524287,1048447,1924861,2215903,738197503})
private abbrev s307 : State := (2096893,0,4835703278458516698824704,{11,69247,524287,962431,2096893})
private abbrev s308 : State := (2215903,0,154742504910672534362390528,{11,524287,962431,2096893,2215903})
private abbrev s309 : State := (16777183,0,4951760157141521099596496896,{11,962431,2096893,2215903,16777183})
private abbrev s310 : State := (2215903,0,77371252455336267181195264,{11,524287,962431,1048447,2215903})
private abbrev s311 : State := (1048573,0,37778931862957161709568,{11,8191,69247,962431,1048573})
private abbrev s312 : State := (1924861,0,75557863725914323419136,{11,8191,69247,1048573,1924861})
private abbrev s313 : State := (2215903,0,2417851639229258349412352,{11,8191,1048573,1924861,2215903})
private abbrev s314 : State := (5766463,0,154742504910672534362390528,{1048573,1924861,2215903,5766463})
private abbrev s315 : State := (46137211,0,9671406556917033397649408,{8191,1924861,2215903,46137211})
private abbrev s316 : State := (61595551,0,77371252455336267181195264,{11,8191,1048573,2215903,61595551})
private abbrev s317 : State := (738197503,0,162259276829213363391578010288128,{8191,1048573,1924861,2215903,738197503})
private abbrev s318 : State := (5766463,0,4835703278458516698824704,{69247,1048573,1924861,5766463})
private abbrev s319 : State := (2215903,0,1208925819614629174706176,{11,8191,962431,1048573,2215903})
private abbrev s320 : State := (1924861,0,37778931862957161709568,{11,8191,69247,524287,1924861})
private abbrev s321 : State := (2215903,0,1208925819614629174706176,{11,8191,524287,1924861,2215903})
private abbrev s322 : State := (1048447,0,18889465931478580854784,{11,73,103,69247,524287,1048447})
private abbrev s323 : State := (1048573,0,37778931862957161709568,{11,73,103,69247,1048447,1048573})
private abbrev s324 : State := (2096893,0,75557863725914323419136,{11,73,103,69247,1048573,2096893})
private abbrev s325 : State := (2215903,0,2417851639229258349412352,{11,73,103,1048573,2096893,2215903})
private abbrev s326 : State := (3289087,0,9903520314283042199192993792,{103,1048573,2096893,2215903,3289087})
private abbrev s327 : State := (18563071,0,39614081257132168796771975168,{73,1048573,2096893,2215903,18563071})
private abbrev s328 : State := (38273023,0,1267650600228229401496703205376,{11,103,1048573,2096893,2215903,38273023})
private abbrev s329 : State := (3289087,0,309485009821345068724781056,{103,69247,1048573,2096893,3289087})
private abbrev s330 : State := (2215903,0,1208925819614629174706176,{11,73,103,1048447,1048573,2215903})
private abbrev s331 : State := (3289087,0,4951760157141521099596496896,{103,1048447,1048573,2215903,3289087})
private abbrev s332 : State := (2096893,0,37778931862957161709568,{11,73,103,69247,524287,2096893})
private abbrev s333 : State := (2215903,0,1208925819614629174706176,{11,73,103,524287,2096893,2215903})
private abbrev s334 : State := (1048573,0,295147905179352825856,{11,73,103,8191,69247,1048573})
private abbrev s335 : State := (962431,0,36028797018963968,{11,8191,69247,962431})
private abbrev s336 : State := (1048447,0,4611686018427387904,{11,69247,962431,1048447})
private abbrev s337 : State := (1924861,0,9223372036854775808,{11,69247,1048447,1924861})
private abbrev s338 : State := (131071,0,288230376151711744,{11,73,103,541,8191,131071})
private abbrev s339 : State := (149503,0,590295810358705651712,{11,103,541,8191,131071,149503})
private abbrev s340 : State := (210943,0,1208925819614629174706176,{11,541,8191,131071,149503,210943})
private abbrev s341 : State := (262111,0,38685626227668133590597632,{11,541,131071,149503,210943,262111})
private abbrev s342 : State := (524287,0,633825300114114700748351602688,{11,541,8191,131071,149503,210943,524287})
private abbrev s343 : State := (1048447,0,154742504910672534362390528,{11,541,131071,149503,210943,1048447})
private abbrev s344 : State := (4194271,0,38685626227668133590597632,{11,541,8191,149503,210943,4194271})
private abbrev s345 : State := (4431871,0,316912650057057350374175801344,{11,8191,149503,210943,4194271,4431871})
private abbrev s346 : State := (5766463,0,2475880078570760549798248448,{541,149503,210943,4194271,5766463})
private abbrev s347 : State := (9281491,0,154742504910672534362390528,{541,8191,149503,4194271,9281491})
private abbrev s348 : State := (33554167,0,309485009821345068724781056,{11,541,8191,149503,210943,33554167})
private abbrev s349 : State := (37125967,0,618970019642690137449562112,{541,8191,149503,4194271,37125967})
private abbrev s350 : State := (4431871,0,9903520314283042199192993792,{11,8191,131071,149503,210943,4431871})
private abbrev s351 : State := (5766463,0,633825300114114700748351602688,{131071,149503,210943,4431871,5766463})
private abbrev s352 : State := (9281491,0,39614081257132168796771975168,{8191,131071,149503,4431871,9281491})
private abbrev s353 : State := (37125967,0,158456325028528675187087900672,{8191,131071,149503,4431871,37125967})
private abbrev s354 : State := (67108351,0,81129638414606681695789005144064,{8191,149503,4431871,37125967,67108351})
private abbrev s355 : State := (141819871,0,5070602400912917605986812821504,{8191,131071,149503,37125967,141819871})
private abbrev s356 : State := (67108351,0,5070602400912917605986812821504,{11,8191,149503,210943,4431871,67108351})
private abbrev s357 : State := (141819871,0,162259276829213363391578010288128,{11,8191,149503,210943,67108351,141819871})
private abbrev s358 : State := (5766463,0,77371252455336267181195264,{541,131071,149503,210943,5766463})
private abbrev s359 : State := (9281491,0,4835703278458516698824704,{541,8191,131071,149503,9281491})
private abbrev s360 : State := (262111,0,18889465931478580854784,{11,103,541,131071,149503,262111})
private abbrev s361 : State := (290047,0,4835703278458516698824704,{541,131071,149503,262111,290047})
private abbrev s362 : State := (524221,0,37778931862957161709568,{11,103,541,131071,149503,524221})
private abbrev s363 : State := (524287,0,9903520314283042199192993792,{11,103,541,131071,149503,262111,524287})
private abbrev s364 : State := (2451811,0,75557863725914323419136,{131071,149503,262111,2451811})
private abbrev s365 : State := (290047,0,151115727451828646838272,{541,8191,131071,149503,290047})
private abbrev s366 : State := (524287,0,79228162514264337593543950336,{541,8191,131071,149503,290047,524287})
private abbrev s367 : State := (580093,0,302231454903657293676544,{541,8191,131071,149503,580093})
private abbrev s368 : State := (1048447,0,19342813113834066795298816,{541,131071,149503,290047,1048447})
private abbrev s369 : State := (2096893,0,38685626227668133590597632,{541,131071,149503,290047,2096893})
private abbrev s370 : State := (4194271,0,1237940039285380274899124224,{541,149503,290047,2096893,4194271})
private abbrev s371 : State := (4431871,0,316912650057057350374175801344,{131071,149503,290047,2096893,4431871})
private abbrev s372 : State := (4194271,0,618970019642690137449562112,{541,149503,290047,1048447,4194271})
private abbrev s373 : State := (4431871,0,5070602400912917605986812821504,{149503,290047,1048447,4194271,4431871})
private abbrev s374 : State := (524287,0,309485009821345068724781056,{11,103,541,8191,131071,149503,524287})
private abbrev s375 : State := (1048447,0,39614081257132168796771975168,{11,103,541,131071,149503,524287,1048447})
private abbrev s376 : State := (1048573,0,79228162514264337593543950336,{11,103,541,131071,149503,1048447,1048573})
private abbrev s377 : State := (2096893,0,158456325028528675187087900672,{11,103,541,131071,149503,1048573,2096893})
private abbrev s378 : State := (2451811,0,633825300114114700748351602688,{131071,149503,1048573,2096893,2451811})
private abbrev s379 : State := (4194271,0,20282409603651670423947251286016,{149503,1048573,2096893,2451811,4194271})
private abbrev s380 : State := (19614487,0,162259276829213363391578010288128,{149503,1048573,2096893,4194271,19614487})
private abbrev s381 : State := (33554167,0,1298074214633706907132624082305024,{149503,1048573,2096893,19614487,33554167})
private abbrev s382 : State := (33554167,0,162259276829213363391578010288128,{149503,1048573,2096893,2451811,33554167})
private abbrev s383 : State := (4194271,0,5070602400912917605986812821504,{11,103,541,149503,1048573,2096893,4194271})
private abbrev s384 : State := (4431871,0,41538374868278621028243970633760768,{11,103,149503,1048573,2096893,4194271,4431871})
private abbrev s385 : State := (2451811,0,316912650057057350374175801344,{131071,149503,1048447,1048573,2451811})
private abbrev s386 : State := (2096893,0,79228162514264337593543950336,{11,103,541,131071,149503,524287,2096893})
private abbrev s387 : State := (1048573,0,618970019642690137449562112,{11,103,541,8191,131071,149503,1048573})
private abbrev s388 : State := (210943,0,590295810358705651712,{11,73,541,8191,131071,210943})
private abbrev s389 : State := (262111,0,18889465931478580854784,{11,73,541,131071,210943,262111})
private abbrev s390 : State := (524221,0,37778931862957161709568,{11,73,541,131071,210943,524221})
private abbrev s391 : State := (524287,0,19807040628566084398385987584,{11,73,541,131071,210943,524221,524287})
private abbrev s392 : State := (1737691,0,151115727451828646838272,{131071,210943,524221,1737691})
private abbrev s393 : State := (3289087,0,154742504910672534362390528,{541,131071,210943,524221,3289087})
private abbrev s394 : State := (4194271,0,4951760157141521099596496896,{541,210943,524221,3289087,4194271})
private abbrev s395 : State := (4194271,0,1208925819614629174706176,{11,73,541,210943,524221,4194271})
private abbrev s396 : State := (524287,0,9903520314283042199192993792,{11,73,541,131071,210943,262111,524287})
private abbrev s397 : State := (1048573,0,19807040628566084398385987584,{11,73,541,131071,210943,262111,1048573})
private abbrev s398 : State := (1737691,0,79228162514264337593543950336,{131071,210943,262111,1048573,1737691})
private abbrev s399 : State := (3289087,0,81129638414606681695789005144064,{541,131071,210943,262111,1048573,3289087})
private abbrev s400 : State := (4194271,0,633825300114114700748351602688,{11,73,541,210943,262111,1048573,4194271})
private abbrev s401 : State := (4431871,0,5192296858534827628530496329220096,{11,73,210943,262111,1048573,4194271,4431871})
private abbrev s402 : State := (9281491,0,2535301200456458802993406410752,{73,541,262111,1048573,4194271,9281491})
private abbrev s403 : State := (27803071,0,40564819207303340847894502572032,{210943,262111,1048573,4194271,27803071})
private abbrev s404 : State := (30797677,0,1267650600228229401496703205376,{11,541,262111,1048573,4194271,30797677})
private abbrev s405 : State := (33554167,0,5070602400912917605986812821504,{11,73,541,210943,262111,1048573,33554167})
private abbrev s406 : State := (37125967,0,81129638414606681695789005144064,{73,541,262111,1048573,33554167,37125967})
private abbrev s407 : State := (38273023,0,2658455991569831745807614120560689152,{11,541,210943,262111,1048573,33554167,38273023})
private abbrev s408 : State := (46137211,0,20282409603651670423947251286016,{73,541,210943,262111,33554167,46137211})
private abbrev s409 : State := (52625407,0,332306998946228968225951765070086144,{541,210943,262111,1048573,33554167,52625407})
private abbrev s410 : State := (111212287,0,1298074214633706907132624082305024,{210943,262111,1048573,33554167,111212287})
private abbrev s411 : State := (492762847,0,162259276829213363391578010288128,{11,541,262111,1048573,33554167,492762847})
private abbrev s412 : State := (738197503,0,10889035741470030830827987437816582766592,{541,262111,1048573,33554167,492762847,738197503})
private abbrev s413 : State := (985525693,0,324518553658426726783156020576256,{11,541,262111,1048573,33554167,985525693})
private abbrev s414 : State := (1073733343,0,5192296858534827628530496329220096,{11,541,262111,1048573,492762847,1073733343})
private abbrev s415 : State := (2147477503,0,332306998946228968225951765070086144,{11,541,262111,33554167,492762847,2147477503})
private abbrev s416 : State := (2147483647,0,348449143727040986586495598010130648530944,{11,541,262111,1048573,33554167,492762847,2147483647})
private abbrev s417 : State := (4537665631,0,5192296858534827628530496329220096,{11,1048573,33554167,492762847,4537665631})
private abbrev s418 : State := (612366631,0,40564819207303340847894502572032,{11,541,210943,262111,33554167,612366631})
private abbrev s419 : State := (738197503,0,2722258935367507707706996859454145691648,{541,210943,262111,33554167,612366631,738197503})
private abbrev s420 : State := (912961303,0,324518553658426726783156020576256,{11,262111,33554167,612366631,912961303})
private abbrev s421 : State := (1073733343,0,1298074214633706907132624082305024,{11,541,210943,262111,612366631,1073733343})
private abbrev s422 : State := (2147483647,0,87112285931760246646623899502532662132736,{11,541,210943,262111,33554167,612366631,2147483647})
private abbrev s423 : State := (4537665631,0,2787593149816327892691964784081045188247552,{11,210943,33554167,612366631,2147483647,4537665631})
private abbrev s424 : State := (94488534271,0,713623846352979940529142984724747568191373312,{210943,612366631,2147483647,4537665631,94488534271})
private abbrev s425 : State := (5021287171,0,348449143727040986586495598010130648530944,{262111,33554167,612366631,2147483647,5021287171})
private abbrev s426 : State := (738197503,0,340282366920938463463374607431768211456,{73,541,210943,262111,1048573,33554167,738197503})
private abbrev s427 : State := (912961303,0,2722258935367507707706996859454145691648,{73,262111,1048573,33554167,738197503,912961303})
private abbrev s428 : State := (1073733343,0,10889035741470030830827987437816582766592,{73,541,210943,262111,1048573,738197503,1073733343})
private abbrev s429 : State := (1971051391,0,1393796574908163946345982392040522594123776,{541,262111,1048573,738197503,1073733343,1971051391})
private abbrev s430 : State := (2147477503,0,22300745198530623141535718272648361505980416,{73,541,210943,262111,738197503,1073733343,2147477503})
private abbrev s431 : State := (2147483647,0,23384026197294446691258957323460528314494920687616,{73,541,210943,262111,1048573,738197503,1073733343,2147483647})
private abbrev s432 : State := (2449165183,0,1393796574908163946345982392040522594123776,{541,210943,1048573,738197503,1073733343,2449165183})
private abbrev s433 : State := (4537665631,0,348449143727040986586495598010130648530944,{73,210943,1048573,738197503,1073733343,4537665631})
private abbrev s434 : State := (18152947711,0,365375409332725729550921208179070754913983135744,{73,210943,262111,1048573,738197503,1073733343,18152947711})
private abbrev s435 : State := (1971051391,0,43556142965880123323311949751266331066368,{541,262111,1048573,33554167,738197503,1971051391})
private abbrev s436 : State := (2147477503,0,89202980794122492566142873090593446023921664,{541,262111,33554167,738197503,1971051391,2147477503})
private abbrev s437 : State := (2147483647,0,191561942608236107294793378393788647952342390272950272,{541,262111,33554167,738197503,1971051391,2147477503,2147483647})
private abbrev s438 : State := (3942102781,0,178405961588244985132285746181186892047843328,{541,262111,33554167,738197503,2147477503,3942102781})
private abbrev s439 : State := (4537665631,0,2854495385411919762116571938898990272765493248,{33554167,738197503,1971051391,2147477503,4537665631})
private abbrev s440 : State := (18152947711,0,2993155353253689176481146537402947624255349848014848,{262111,33554167,738197503,1971051391,2147477503,18152947711})
private abbrev s441 : State := (2147483647,0,93536104789177786765035829293842113257979682750464,{541,262111,1048573,33554167,738197503,1971051391,2147483647})
private abbrev s442 : State := (3942102781,0,187072209578355573530071658587684226515959365500928,{541,262111,1048573,33554167,738197503,2147483647,3942102781})
private abbrev s443 : State := (4537665631,0,2993155353253689176481146537402947624255349848014848,{1048573,33554167,738197503,1971051391,2147483647,4537665631})
private abbrev s444 : State := (18152947711,0,3138550867693340381917894711603833208051177722232017256448,{262111,1048573,33554167,738197503,1971051391,2147483647,18152947711})
private abbrev s445 : State := (3942102781,0,87112285931760246646623899502532662132736,{541,262111,1048573,33554167,738197503,3942102781})
private abbrev s446 : State := (4537665631,0,2787593149816327892691964784081045188247552,{1048573,33554167,738197503,3942102781,4537665631})
private abbrev s447 : State := (4537665631,0,1393796574908163946345982392040522594123776,{1048573,33554167,738197503,1971051391,4537665631})
private abbrev s448 : State := (2147477503,0,696898287454081973172991196020261297061888,{73,541,210943,262111,33554167,738197503,2147477503})
private abbrev s449 : State := (2147483647,0,1496577676626844588240573268701473812127674924007424,{73,541,210943,262111,33554167,738197503,2147477503,2147483647})
private abbrev s450 : State := (2449165183,0,191561942608236107294793378393788647952342390272950272,{541,210943,33554167,738197503,2147477503,2147483647,2449165183})
private abbrev s451 : State := (4537665631,0,47890485652059026823698344598447161988085597568237568,{73,210943,33554167,738197503,2147477503,2147483647,4537665631})
private abbrev s452 : State := (4898908381,0,2993155353253689176481146537402947624255349848014848,{541,210943,262111,738197503,2147477503,2147483647,4898908381})
private abbrev s453 : State := (18152947711,0,50216813883093446110686315385661331328818843555712276103168,{73,210943,262111,33554167,738197503,2147477503,2147483647,18152947711})
private abbrev s454 : State := (313532612461,0,100433627766186892221372630771322662657637687111424552206336,{210943,262111,33554167,738197503,2147477503,18152947711,313532612461})
private abbrev s455 : State := (2449165183,0,89202980794122492566142873090593446023921664,{541,210943,33554167,738197503,2147477503,2449165183})
private abbrev s456 : State := (18152947711,0,2993155353253689176481146537402947624255349848014848,{210943,33554167,738197503,2147477503,2449165183,18152947711})
private abbrev s457 : State := (4537665631,0,22300745198530623141535718272648361505980416,{73,210943,33554167,738197503,2147477503,4537665631})
private abbrev s458 : State := (4898908381,0,44601490397061246283071436545296723011960832,{210943,738197503,2147477503,4537665631,4898908381})
private abbrev s459 : State := (4898908381,0,1393796574908163946345982392040522594123776,{541,210943,262111,738197503,2147477503,4898908381})
private abbrev s460 : State := (2147483647,0,730750818665451459101842416358141509827966271488,{73,541,210943,262111,1048573,33554167,738197503,2147483647})
private abbrev s461 : State := (2449165183,0,93536104789177786765035829293842113257979682750464,{541,210943,1048573,33554167,738197503,2147483647,2449165183})
private abbrev s462 : State := (18152947711,0,3138550867693340381917894711603833208051177722232017256448,{210943,1048573,33554167,738197503,2147483647,2449165183,18152947711})
private abbrev s463 : State := (4537665631,0,23384026197294446691258957323460528314494920687616,{73,210943,1048573,33554167,738197503,2147483647,4537665631})
private abbrev s464 : State := (4898908381,0,46768052394588893382517914646921056628989841375232,{210943,1048573,738197503,2147483647,4537665631,4898908381})
private abbrev s465 : State := (4898908381,0,1461501637330902918203684832716283019655932542976,{541,210943,262111,1048573,738197503,2147483647,4898908381})
private abbrev s466 : State := (2449165183,0,43556142965880123323311949751266331066368,{541,210943,1048573,33554167,738197503,2449165183})
private abbrev s467 : State := (912961303,0,40564819207303340847894502572032,{11,73,262111,1048573,33554167,912961303})
private abbrev s468 : State := (1073733343,0,1298074214633706907132624082305024,{11,73,262111,1048573,912961303,1073733343})
private abbrev s469 : State := (2147477503,0,2658455991569831745807614120560689152,{11,73,262111,912961303,1073733343,2147477503})
private abbrev s470 : State := (2147483647,0,2787593149816327892691964784081045188247552,{11,73,262111,1048573,912961303,1073733343,2147483647})
private abbrev s471 : State := (2449165183,0,166153499473114484112975882535043072,{11,1048573,912961303,1073733343,2449165183})
private abbrev s472 : State := (2147477503,0,83076749736557242056487941267521536,{11,73,262111,33554167,912961303,2147477503})
private abbrev s473 : State := (2147483647,0,178405961588244985132285746181186892047843328,{11,73,262111,33554167,912961303,2147477503,2147483647})
private abbrev s474 : State := (2449165183,0,22835963083295358096932575511191922182123945984,{11,33554167,912961303,2147477503,2147483647,2449165183})
private abbrev s475 : State := (4898908381,0,356811923176489970264571492362373784095686656,{11,262111,912961303,2147477503,2147483647,4898908381})
private abbrev s476 : State := (2449165183,0,10633823966279326983230456482242756608,{11,33554167,912961303,2147477503,2449165183})
private abbrev s477 : State := (2147483647,0,87112285931760246646623899502532662132736,{11,73,262111,1048573,33554167,912961303,2147483647})
private abbrev s478 : State := (2449165183,0,11150372599265311570767859136324180752990208,{11,1048573,33554167,912961303,2147483647,2449165183})
private abbrev s479 : State := (1073733343,0,162259276829213363391578010288128,{11,73,541,210943,262111,1048573,1073733343})
private abbrev s480 : State := (1971051391,0,20769187434139310514121985316880384,{11,541,262111,1048573,1073733343,1971051391})
private abbrev s481 : State := (2147477503,0,42535295865117307932921825928971026432,{11,541,262111,1073733343,1971051391,2147477503})
private abbrev s482 : State := (2147483647,0,91343852333181432387730302044767688728495783936,{11,541,262111,1073733343,1971051391,2147477503,2147483647})
private abbrev s483 : State := (3942102781,0,85070591730234615865843651857942052864,{11,541,262111,1073733343,2147477503,3942102781})
private abbrev s484 : State := (4537665631,0,2722258935367507707706996859454145691648,{11,1073733343,2147477503,3942102781,4537665631})
private abbrev s485 : State := (4537665631,0,1361129467683753853853498429727072845824,{11,1073733343,1971051391,2147477503,4537665631})
private abbrev s486 : State := (2147483647,0,44601490397061246283071436545296723011960832,{11,541,262111,1048573,1073733343,1971051391,2147483647})
private abbrev s487 : State := (3942102781,0,89202980794122492566142873090593446023921664,{11,541,262111,1048573,1073733343,2147483647,3942102781})
private abbrev s488 : State := (4537665631,0,2854495385411919762116571938898990272765493248,{11,1048573,1073733343,2147483647,3942102781,4537665631})
private abbrev s489 : State := (4537665631,0,1427247692705959881058285969449495136382746624,{11,1048573,1073733343,1971051391,2147483647,4537665631})
private abbrev s490 : State := (3942102781,0,41538374868278621028243970633760768,{11,541,262111,1048573,1073733343,3942102781})
private abbrev s491 : State := (2147477503,0,332306998946228968225951765070086144,{11,73,541,210943,262111,1073733343,2147477503})
private abbrev s492 : State := (2147483647,0,713623846352979940529142984724747568191373312,{11,73,541,210943,262111,1073733343,2147477503,2147483647})
private abbrev s493 : State := (2449165183,0,91343852333181432387730302044767688728495783936,{11,541,210943,1073733343,2147477503,2147483647,2449165183})
private abbrev s494 : State := (5021287171,0,365375409332725729550921208179070754913983135744,{1073733343,2147477503,2147483647,2449165183,5021287171})
private abbrev s495 : State := (18152947711,0,3064991081731777716716694054300618367237478244367204352,{11,210943,1073733343,2147477503,2147483647,2449165183,18152947711})
private abbrev s496 : State := (4537665631,0,22835963083295358096932575511191922182123945984,{11,73,210943,1073733343,2147477503,2147483647,4537665631})
private abbrev s497 : State := (2449165183,0,42535295865117307932921825928971026432,{11,541,210943,1073733343,2147477503,2449165183})
private abbrev s498 : State := (2147483647,0,348449143727040986586495598010130648530944,{11,73,541,210943,262111,1048573,1073733343,2147483647})
private abbrev s499 : State := (2449165183,0,44601490397061246283071436545296723011960832,{11,541,210943,1048573,1073733343,2147483647,2449165183})
private abbrev s500 : State := (1971051391,0,649037107316853453566312041152512,{11,541,262111,1048573,33554167,1971051391})
private abbrev s501 : State := (2147477503,0,1329227995784915872903807060280344576,{11,541,262111,33554167,1971051391,2147477503})
private abbrev s502 : State := (2147483647,0,2854495385411919762116571938898990272765493248,{11,541,262111,33554167,1971051391,2147477503,2147483647})
private abbrev s503 : State := (3942102781,0,5708990770823839524233143877797980545530986496,{11,541,262111,33554167,2147477503,2147483647,3942102781})
private abbrev s504 : State := (2147483647,0,1393796574908163946345982392040522594123776,{11,541,262111,1048573,33554167,1971051391,2147483647})
private abbrev s505 : State := (2147477503,0,10384593717069655257060992658440192,{11,73,541,210943,262111,33554167,2147477503})
private abbrev s506 : State := (2147483647,0,22300745198530623141535718272648361505980416,{11,73,541,210943,262111,33554167,2147477503,2147483647})
private abbrev s507 : State := (2147483647,0,10889035741470030830827987437816582766592,{11,73,541,210943,262111,1048573,33554167,2147483647})
private abbrev s508 : State := (37125967,0,10141204801825835211973625643008,{73,541,262111,1048573,4194271,37125967})
private abbrev s509 : State := (38273023,0,5316911983139663491615228241121378304,{541,262111,1048573,4194271,37125967,38273023})
private abbrev s510 : State := (612366631,0,81129638414606681695789005144064,{541,262111,4194271,37125967,612366631})
private abbrev s511 : State := (38273023,0,332306998946228968225951765070086144,{11,541,210943,262111,1048573,4194271,38273023})
private abbrev s512 : State := (46137211,0,1329227995784915872903807060280344576,{541,210943,262111,4194271,38273023,46137211})
private abbrev s513 : State := (738197503,0,22300745198530623141535718272648361505980416,{541,210943,262111,1048573,4194271,38273023,738197503})
private abbrev s514 : State := (912961303,0,178405961588244985132285746181186892047843328,{262111,1048573,4194271,38273023,738197503,912961303})
private abbrev s515 : State := (46137211,0,2535301200456458802993406410752,{73,541,210943,262111,4194271,46137211})
private abbrev s516 : State := (92274421,0,5070602400912917605986812821504,{73,541,210943,262111,4194271,92274421})
private abbrev s517 : State := (52625407,0,41538374868278621028243970633760768,{541,210943,262111,1048573,4194271,52625407})
private abbrev s518 : State := (4431871,0,162259276829213363391578010288128,{11,73,131071,210943,262111,1048573,4431871})
private abbrev s519 : State := (9281491,0,649037107316853453566312041152512,{73,131071,262111,1048573,4431871,9281491})
private abbrev s520 : State := (30797677,0,324518553658426726783156020576256,{11,131071,262111,1048573,4431871,30797677})
private abbrev s521 : State := (46137211,0,1298074214633706907132624082305024,{131071,262111,4431871,30797677,46137211})
private abbrev s522 : State := (67108351,0,166153499473114484112975882535043072,{11,262111,1048573,4431871,30797677,67108351})
private abbrev s523 : State := (141819871,0,10384593717069655257060992658440192,{11,131071,262111,1048573,30797677,141819871})
private abbrev s524 : State := (738197503,0,696898287454081973172991196020261297061888,{131071,262111,1048573,30797677,141819871,738197503})
private abbrev s525 : State := (985525663,0,22300745198530623141535718272648361505980416,{131071,262111,1048573,141819871,738197503,985525663})
private abbrev s526 : State := (195002323,0,1298074214633706907132624082305024,{131071,262111,1048573,30797677,195002323})
private abbrev s527 : State := (37125967,0,2596148429267413814265248164610048,{73,131071,262111,1048573,4431871,37125967})
private abbrev s528 : State := (38273023,0,1361129467683753853853498429727072845824,{131071,262111,1048573,4431871,37125967,38273023})
private abbrev s529 : State := (67108351,0,1329227995784915872903807060280344576,{73,262111,1048573,4431871,37125967,67108351})
private abbrev s530 : State := (141819871,0,42535295865117307932921825928971026432,{73,262111,1048573,37125967,67108351,141819871})
private abbrev s531 : State := (536866807,0,10633823966279326983230456482242756608,{73,262111,1048573,4431871,37125967,536866807})
private abbrev s532 : State := (612366631,0,85070591730234615865843651857942052864,{262111,4431871,37125967,536866807,612366631})
private abbrev s533 : State := (2147477503,0,21778071482940061661655974875633165533184,{73,262111,4431871,37125967,536866807,2147477503})
private abbrev s534 : State := (2147483647,0,46768052394588893382517914646921056628989841375232,{73,262111,4431871,37125967,536866807,2147477503,2147483647})
private abbrev s535 : State := (2269117951,0,23945242826029513411849172299223580994042798784118784,{73,262111,37125967,536866807,2147477503,2147483647,2269117951})
private abbrev s536 : State := (2449165183,0,5986310706507378352962293074805895248510699696029696,{4431871,37125967,536866807,2147477503,2147483647,2449165183})
private abbrev s537 : State := (5420391181,0,93536104789177786765035829293842113257979682750464,{262111,4431871,536866807,2147477503,2147483647,5420391181})
private abbrev s538 : State := (2269117951,0,11150372599265311570767859136324180752990208,{73,262111,37125967,536866807,2147477503,2269117951})
private abbrev s539 : State := (2449165183,0,1427247692705959881058285969449495136382746624,{37125967,536866807,2147477503,2269117951,2449165183})
private abbrev s540 : State := (5420391181,0,22300745198530623141535718272648361505980416,{262111,536866807,2147477503,2269117951,5420391181})
private abbrev s541 : State := (2449165183,0,2787593149816327892691964784081045188247552,{4431871,37125967,536866807,2147477503,2449165183})
private abbrev s542 : State := (2147483647,0,22835963083295358096932575511191922182123945984,{73,262111,1048573,4431871,37125967,536866807,2147483647})
private abbrev s543 : State := (2269117951,0,11692013098647223345629478661730264157247460343808,{73,262111,1048573,37125967,536866807,2147483647,2269117951})
private abbrev s544 : State := (2449165183,0,1496577676626844588240573268701473812127674924007424,{1048573,37125967,536866807,2147483647,2269117951,2449165183})
private abbrev s545 : State := (5420391181,0,23384026197294446691258957323460528314494920687616,{262111,1048573,536866807,2147483647,2269117951,5420391181})
private abbrev s546 : State := (2449165183,0,2923003274661805836407369665432566039311865085952,{1048573,4431871,37125967,536866807,2147483647,2449165183})
private abbrev s547 : State := (2269117951,0,5444517870735015415413993718908291383296,{73,262111,1048573,37125967,536866807,2269117951})
private abbrev s548 : State := (2449165183,0,696898287454081973172991196020261297061888,{1048573,37125967,536866807,2269117951,2449165183})
private abbrev s549 : State := (612366631,0,10633823966279326983230456482242756608,{262111,4431871,37125967,67108351,612366631})
private abbrev s550 : State := (2147483647,0,22835963083295358096932575511191922182123945984,{262111,4431871,37125967,67108351,612366631,2147483647})
private abbrev s551 : State := (2147477503,0,2722258935367507707706996859454145691648,{73,262111,4431871,37125967,67108351,2147477503})
private abbrev s552 : State := (2147483647,0,5846006549323611672814739330865132078623730171904,{73,262111,4431871,37125967,67108351,2147477503,2147483647})
private abbrev s553 : State := (141819871,0,83076749736557242056487941267521536,{73,131071,262111,1048573,37125967,141819871})
private abbrev s554 : State := (38273023,0,85070591730234615865843651857942052864,{11,131071,210943,262111,1048573,4431871,38273023})
private abbrev s555 : State := (46137211,0,340282366920938463463374607431768211456,{131071,210943,262111,4431871,38273023,46137211})
private abbrev s556 : State := (67108351,0,43556142965880123323311949751266331066368,{11,210943,262111,1048573,4431871,38273023,67108351})
private abbrev s557 : State := (141819871,0,1393796574908163946345982392040522594123776,{11,210943,262111,1048573,38273023,67108351,141819871})
private abbrev s558 : State := (195002323,0,174224571863520493293247799005065324265472,{210943,262111,1048573,38273023,67108351,195002323})
private abbrev s559 : State := (536866807,0,348449143727040986586495598010130648530944,{11,210943,262111,1048573,4431871,38273023,536866807})
private abbrev s560 : State := (738197503,0,23384026197294446691258957323460528314494920687616,{210943,262111,1048573,4431871,38273023,536866807,738197503})
private abbrev s561 : State := (2147477503,0,47890485652059026823698344598447161988085597568237568,{210943,262111,4431871,38273023,536866807,738197503,2147477503})
private abbrev s562 : State := (2147483647,0,102844034832575377634685573909834406561420991602098741459288064,{210943,262111,4431871,38273023,536866807,738197503,2147477503,2147483647})
private abbrev s563 : State := (2269117951,0,24519928653854221733733552434404946937899825954937634816,{210943,262111,38273023,536866807,738197503,2147477503,2269117951})
private abbrev s564 : State := (2147483647,0,50216813883093446110686315385661331328818843555712276103168,{210943,262111,1048573,4431871,38273023,536866807,738197503,2147483647})
private abbrev s565 : State := (2269117951,0,25711008708143844408671393477458601640355247900524685364822016,{210943,262111,1048573,38273023,536866807,738197503,2147483647,2269117951})
private abbrev s566 : State := (2269117951,0,11972621413014756705924586149611790497021399392059392,{210943,262111,1048573,38273023,536866807,738197503,2269117951})
private abbrev s567 : State := (2147477503,0,713623846352979940529142984724747568191373312,{11,210943,262111,4431871,38273023,536866807,2147477503})
private abbrev s568 : State := (2147483647,0,1532495540865888858358347027150309183618739122183602176,{11,210943,262111,4431871,38273023,536866807,2147477503,2147483647})
private abbrev s569 : State := (2147483647,0,748288838313422294120286634350736906063837462003712,{11,210943,262111,1048573,4431871,38273023,536866807,2147483647})
private abbrev s570 : State := (738197503,0,2923003274661805836407369665432566039311865085952,{210943,262111,1048573,4431871,38273023,67108351,738197503})
private abbrev s571 : State := (2147477503,0,5986310706507378352962293074805895248510699696029696,{210943,262111,4431871,38273023,67108351,738197503,2147477503})
private abbrev s572 : State := (2147483647,0,12855504354071922204335696738729300820177623950262342682411008,{210943,262111,4431871,38273023,67108351,738197503,2147477503,2147483647})
private abbrev s573 : State := (141819871,0,2722258935367507707706996859454145691648,{11,131071,210943,262111,1048573,38273023,141819871})
private abbrev s574 : State := (46137211,0,649037107316853453566312041152512,{73,131071,210943,262111,4431871,46137211})
private abbrev s575 : State := (67108351,0,332306998946228968225951765070086144,{73,210943,262111,4431871,46137211,67108351})
private abbrev s576 : State := (92274421,0,664613997892457936451903530140172288,{73,210943,262111,4431871,67108351,92274421})
private abbrev s577 : State := (141819871,0,10633823966279326983230456482242756608,{73,210943,262111,46137211,67108351,141819871})
private abbrev s578 : State := (492762847,0,340282366920938463463374607431768211456,{262111,46137211,67108351,141819871,492762847})
private abbrev s579 : State := (536866807,0,85070591730234615865843651857942052864,{73,210943,262111,46137211,141819871,536866807})
private abbrev s580 : State := (1971051391,0,1361129467683753853853498429727072845824,{262111,46137211,67108351,141819871,1971051391})
private abbrev s581 : State := (2147483647,0,2923003274661805836407369665432566039311865085952,{262111,46137211,67108351,141819871,1971051391,2147483647})
private abbrev s582 : State := (3942102781,0,5846006549323611672814739330865132078623730171904,{262111,46137211,67108351,141819871,2147483647,3942102781})
private abbrev s583 : State := (2147483647,0,22835963083295358096932575511191922182123945984,{73,210943,262111,46137211,67108351,141819871,2147483647})
private abbrev s584 : State := (2449165183,0,2923003274661805836407369665432566039311865085952,{210943,46137211,67108351,141819871,2147483647,2449165183})
private abbrev s585 : State := (492762847,0,10633823966279326983230456482242756608,{262111,4431871,46137211,67108351,492762847})
private abbrev s586 : State := (536866807,0,85070591730234615865843651857942052864,{262111,4431871,46137211,492762847,536866807})
private abbrev s587 : State := (985525693,0,170141183460469231731687303715884105728,{262111,4431871,46137211,536866807,985525693})
private abbrev s588 : State := (92274421,0,1298074214633706907132624082305024,{73,131071,210943,262111,4431871,92274421})
private abbrev s589 : State := (141819871,0,41538374868278621028243970633760768,{73,131071,210943,262111,92274421,141819871})
private abbrev s590 : State := (492762847,0,1329227995784915872903807060280344576,{131071,262111,92274421,141819871,492762847})
private abbrev s591 : State := (985525693,0,2658455991569831745807614120560689152,{131071,262111,92274421,141819871,985525693})
private abbrev s592 : State := (52625407,0,10633823966279326983230456482242756608,{131071,210943,262111,1048573,4431871,52625407})
private abbrev s593 : State := (67108351,0,5444517870735015415413993718908291383296,{210943,262111,1048573,4431871,52625407,67108351})
private abbrev s594 : State := (141819871,0,174224571863520493293247799005065324265472,{210943,262111,1048573,52625407,67108351,141819871})
private abbrev s595 : State := (536866807,0,1393796574908163946345982392040522594123776,{210943,262111,1048573,52625407,141819871,536866807})
private abbrev s596 : State := (2147477503,0,2854495385411919762116571938898990272765493248,{210943,262111,52625407,141819871,536866807,2147477503})
private abbrev s597 : State := (67108351,0,83076749736557242056487941267521536,{11,73,210943,262111,1048573,4431871,67108351})
private abbrev s598 : State := (9281491,0,79228162514264337593543950336,{73,541,131071,262111,1048573,9281491})
private abbrev s599 : State := (1737691,0,39614081257132168796771975168,{131071,210943,262111,524287,1737691})
private abbrev s600 : State := (4194271,0,1267650600228229401496703205376,{210943,262111,524287,1737691,4194271})
private abbrev s601 : State := (3289087,0,40564819207303340847894502572032,{541,131071,210943,262111,524287,3289087})
private abbrev s602 : State := (4194271,0,1298074214633706907132624082305024,{541,210943,262111,524287,3289087,4194271})
private abbrev s603 : State := (4431871,0,10633823966279326983230456482242756608,{210943,262111,524287,3289087,4194271,4431871})
private abbrev s604 : State := (4194271,0,316912650057057350374175801344,{11,73,541,210943,262111,524287,4194271})
private abbrev s605 : State := (524287,0,309485009821345068724781056,{11,73,541,8191,131071,210943,524287})
private abbrev s606 : State := (1048447,0,39614081257132168796771975168,{11,73,541,131071,210943,524287,1048447})
private abbrev s607 : State := (1048573,0,79228162514264337593543950336,{11,73,541,131071,210943,1048447,1048573})
private abbrev s608 : State := (240607,0,9223372036854775808,{11,541,8191,131071,240607})
private abbrev s609 : State := (262111,0,295147905179352825856,{11,541,131071,240607,262111})
private abbrev s610 : State := (524221,0,590295810358705651712,{11,541,131071,240607,524221})
private abbrev s611 : State := (524287,0,309485009821345068724781056,{11,541,131071,240607,524221,524287})
private abbrev s612 : State := (524287,0,154742504910672534362390528,{11,541,131071,240607,262111,524287})
private abbrev s613 : State := (1048573,0,309485009821345068724781056,{11,541,131071,240607,262111,1048573})
private abbrev s614 : State := (4194271,0,9903520314283042199192993792,{11,541,240607,262111,1048573,4194271})
private abbrev s615 : State := (4431871,0,81129638414606681695789005144064,{11,240607,262111,1048573,4194271,4431871})
private abbrev s616 : State := (7699423,0,2596148429267413814265248164610048,{11,262111,1048573,4194271,4431871,7699423})
private abbrev s617 : State := (524287,0,4835703278458516698824704,{11,541,8191,131071,240607,524287})
private abbrev s618 : State := (262111,0,9223372036854775808,{11,73,103,541,131071,262111})
private abbrev s619 : State := (290047,0,2361183241434822606848,{73,541,131071,262111,290047})
private abbrev s620 : State := (524221,0,4722366482869645213696,{73,541,131071,290047,524221})
private abbrev s621 : State := (524287,0,2475880078570760549798248448,{73,541,131071,290047,524221,524287})
private abbrev s622 : State := (580093,0,4951760157141521099596496896,{73,541,131071,524221,524287,580093})
private abbrev s623 : State := (1048573,0,4951760157141521099596496896,{73,541,131071,290047,524221,1048573})
private abbrev s624 : State := (4194271,0,79228162514264337593543950336,{73,541,290047,524221,524287,4194271})
private abbrev s625 : State := (4431871,0,649037107316853453566312041152512,{73,290047,524221,524287,4194271,4431871})
private abbrev s626 : State := (16777183,0,20769187434139310514121985316880384,{73,290047,524221,4194271,4431871,16777183})
private abbrev s627 : State := (33554167,0,166153499473114484112975882535043072,{73,290047,524221,4431871,16777183,33554167})
private abbrev s628 : State := (38273023,0,87112285931760246646623899502532662132736,{290047,524221,4431871,16777183,33554167,38273023})
private abbrev s629 : State := (141819871,0,2787593149816327892691964784081045188247552,{290047,524221,16777183,33554167,38273023,141819871})
private abbrev s630 : State := (42346861,0,332306998946228968225951765070086144,{524221,4431871,16777183,33554167,42346861})
private abbrev s631 : State := (38273023,0,10889035741470030830827987437816582766592,{290047,524221,4194271,4431871,16777183,38273023})
private abbrev s632 : State := (33554167,0,5192296858534827628530496329220096,{73,290047,524221,524287,4431871,33554167})
private abbrev s633 : State := (4431871,0,20282409603651670423947251286016,{73,131071,290047,524221,524287,4431871})
private abbrev s634 : State := (580093,0,9444732965739290427392,{73,541,131071,524221,580093})
private abbrev s635 : State := (4194271,0,302231454903657293676544,{73,541,524221,580093,4194271})
private abbrev s636 : State := (4431871,0,2475880078570760549798248448,{73,524221,580093,4194271,4431871})
private abbrev s637 : State := (524287,0,1237940039285380274899124224,{73,541,131071,262111,290047,524287})
private abbrev s638 : State := (580093,0,2475880078570760549798248448,{73,541,131071,262111,524287,580093})
private abbrev s639 : State := (1048573,0,4951760157141521099596496896,{73,541,131071,262111,580093,1048573})
private abbrev s640 : State := (4194271,0,79228162514264337593543950336,{73,541,262111,524287,580093,4194271})
private abbrev s641 : State := (4431871,0,649037107316853453566312041152512,{73,262111,524287,580093,4194271,4431871})
private abbrev s642 : State := (1048573,0,2475880078570760549798248448,{73,541,131071,262111,290047,1048573})
private abbrev s643 : State := (580093,0,4722366482869645213696,{73,541,131071,262111,580093})
private abbrev s644 : State := (524221,0,18446744073709551616,{11,73,103,541,131071,524221})
private abbrev s645 : State := (524287,0,9671406556917033397649408,{11,73,103,541,131071,524221,524287})
private abbrev s646 : State := (962431,0,1237940039285380274899124224,{11,541,131071,524221,524287,962431})
private abbrev s647 : State := (1048573,0,2475880078570760549798248448,{11,541,131071,524221,962431,1048573})
private abbrev s648 : State := (1924861,0,4951760157141521099596496896,{11,541,131071,524221,1048573,1924861})
private abbrev s649 : State := (524287,0,4835703278458516698824704,{11,73,103,541,131071,262111,524287})
private abbrev s650 : State := (290047,0,73786976294838206464,{73,541,8191,131071,290047})
private abbrev s651 : State := (524287,0,38685626227668133590597632,{73,541,8191,131071,290047,524287})
private abbrev s652 : State := (580093,0,77371252455336267181195264,{73,541,8191,131071,524287,580093})
private abbrev s653 : State := (1048447,0,9903520314283042199192993792,{73,541,131071,524287,580093,1048447})
private abbrev s654 : State := (1048573,0,19807040628566084398385987584,{73,541,131071,580093,1048447,1048573})
private abbrev s655 : State := (149503,0,4503599627370496,{11,103,541,8191,149503})
private abbrev s656 : State := (210943,0,9223372036854775808,{11,541,8191,149503,210943})
private abbrev s657 : State := (262111,0,295147905179352825856,{11,541,149503,210943,262111})
private abbrev s658 : State := (524221,0,590295810358705651712,{11,541,149503,210943,524221})
private abbrev s659 : State := (524287,0,309485009821345068724781056,{11,541,149503,210943,524221,524287})
private abbrev s660 : State := (1048573,0,618970019642690137449562112,{11,541,149503,210943,524221,1048573})
private abbrev s661 : State := (4431871,0,2535301200456458802993406410752,{11,149503,210943,524221,524287,4431871})
private abbrev s662 : State := (9281491,0,10141204801825835211973625643008,{149503,524221,524287,4431871,9281491})
private abbrev s663 : State := (16777183,0,81129638414606681695789005144064,{11,149503,210943,524221,4431871,16777183})
private abbrev s664 : State := (23065723,0,10141204801825835211973625643008,{149503,210943,524287,4431871,23065723})
private abbrev s665 : State := (37125967,0,40564819207303340847894502572032,{149503,524221,524287,4431871,37125967})
private abbrev s666 : State := (141819871,0,1298074214633706907132624082305024,{149503,524221,524287,37125967,141819871})
private abbrev s667 : State := (9281491,0,1237940039285380274899124224,{541,149503,524221,524287,9281491})
private abbrev s668 : State := (524287,0,154742504910672534362390528,{11,541,149503,210943,262111,524287})
private abbrev s669 : State := (1048573,0,309485009821345068724781056,{11,541,149503,210943,262111,1048573})
private abbrev s670 : State := (524287,0,4835703278458516698824704,{11,541,8191,149503,210943,524287})
private abbrev s671 : State := (262111,0,144115188075855872,{11,103,541,149503,262111})
private abbrev s672 : State := (290047,0,36893488147419103232,{541,149503,262111,290047})
private abbrev s673 : State := (524221,0,73786976294838206464,{541,149503,290047,524221})
private abbrev s674 : State := (524287,0,38685626227668133590597632,{541,149503,290047,524221,524287})
private abbrev s675 : State := (580093,0,77371252455336267181195264,{541,149503,524221,524287,580093})
private abbrev s676 : State := (1048573,0,77371252455336267181195264,{541,149503,290047,524221,1048573})
private abbrev s677 : State := (4431871,0,633825300114114700748351602688,{149503,290047,524221,1048573,4431871})
private abbrev s678 : State := (580093,0,147573952589676412928,{541,149503,524221,580093})
private abbrev s679 : State := (524287,0,19342813113834066795298816,{541,149503,262111,290047,524287})
private abbrev s680 : State := (580093,0,38685626227668133590597632,{541,149503,262111,524287,580093})
private abbrev s681 : State := (1048573,0,77371252455336267181195264,{541,149503,262111,580093,1048573})
private abbrev s682 : State := (524221,0,288230376151711744,{11,103,541,149503,524221})
private abbrev s683 : State := (290047,0,1152921504606846976,{541,8191,149503,290047})
private abbrev s684 : State := (524287,0,604462909807314587353088,{541,8191,149503,290047,524287})
private abbrev s685 : State := (580093,0,1208925819614629174706176,{541,8191,149503,524287,580093})
private abbrev s686 : State := (210943,0,4503599627370496,{11,73,541,8191,210943})
private abbrev s687 : State := (240607,0,70368744177664,{11,541,8191,240607})
private abbrev s688 : State := (262111,0,70368744177664,{11,73,103,541,262111})
private abbrev s689 : State := (290047,0,18014398509481984,{73,541,262111,290047})
private abbrev s690 : State := (524221,0,36028797018963968,{73,541,290047,524221})
private abbrev s691 : State := (9343,0,34359738368,{11,103,541,9343})
private abbrev s692 : State := (13183,0,4398046511104,{11,541,9343,13183})
private abbrev s693 : State := (18127,0,549755813888,{541,9343,18127})
private abbrev s694 : State := (69247,0,4398046511104,{11,103,9343,69247})
private abbrev s695 : State := (131071,0,576460752303423488,{11,103,9343,69247,131071})
private abbrev s696 : State := (138493,0,1152921504606846976,{11,103,9343,131071,138493})
private abbrev s697 : State := (210943,0,2361183241434822606848,{11,9343,131071,138493,210943})
private abbrev s698 : State := (524287,0,1237940039285380274899124224,{11,9343,131071,138493,210943,524287})
private abbrev s699 : State := (1644367,0,37778931862957161709568,{131071,138493,210943,1644367})
private abbrev s700 : State := (4194271,0,75557863725914323419136,{11,9343,138493,210943,4194271})
private abbrev s701 : State := (9281491,0,302231454903657293676544,{9343,138493,4194271,9281491})
private abbrev s702 : State := (24374767,0,1208925819614629174706176,{9343,210943,4194271,24374767})
private abbrev s703 : State := (33554167,0,9671406556917033397649408,{9343,210943,24374767,33554167})
private abbrev s704 : State := (33554167,0,604462909807314587353088,{11,9343,138493,210943,33554167})
private abbrev s705 : State := (37125967,0,9671406556917033397649408,{9343,138493,33554167,37125967})
private abbrev s706 : State := (290047,0,295147905179352825856,{9343,131071,138493,290047})
private abbrev s707 : State := (524287,0,154742504910672534362390528,{9343,131071,138493,290047,524287})
private abbrev s708 : State := (580093,0,590295810358705651712,{9343,131071,138493,580093})
private abbrev s709 : State := (524287,0,604462909807314587353088,{11,103,9343,131071,138493,524287})
private abbrev s710 : State := (1048573,0,1208925819614629174706176,{11,103,9343,131071,138493,1048573})
private abbrev s711 : State := (210943,0,1180591620717411303424,{11,9343,69247,131071,210943})
private abbrev s712 : State := (524287,0,618970019642690137449562112,{11,9343,69247,131071,210943,524287})
private abbrev s713 : State := (290047,0,147573952589676412928,{9343,69247,131071,290047})
private abbrev s714 : State := (524287,0,77371252455336267181195264,{9343,69247,131071,290047,524287})
private abbrev s715 : State := (580093,0,154742504910672534362390528,{9343,69247,131071,524287,580093})
private abbrev s716 : State := (138493,0,8796093022208,{11,103,9343,138493})
private abbrev s717 : State := (210943,0,18014398509481984,{11,9343,138493,210943})
private abbrev s718 : State := (13183,0,34359738368,{11,73,541,13183})
private abbrev s719 : State := (18127,0,4294967296,{73,541,18127})
private abbrev s720 : State := (823,0,1073741824,{11,73,271,823})
private abbrev s721 : State := (373,0,16777216,{73,103,373})
private abbrev s722 : State := (823,0,134217728,{73,373,823})
private abbrev s723 : State := (127,0,134217728,{11,13,17,73,127})
private abbrev s724 : State := (271,0,2147483648,{11,13,73,127,271})
private abbrev s725 : State := (541,0,4294967296,{11,13,73,127,541})
private abbrev s726 : State := (571,0,17179869184,{73,127,541,571})
private abbrev s727 : State := (4327,0,137438953472,{73,127,571,4327})
private abbrev s728 : State := (4567,0,137438953472,{73,127,541,4567})
private abbrev s729 : State := (8191,0,140737488355328,{73,127,541,571,8191})
private abbrev s730 : State := (9343,0,18014398509481984,{127,541,571,8191,9343})
private abbrev s731 : State := (16381,0,281474976710656,{73,127,541,571,16381})
private abbrev s732 : State := (18541,0,562949953421312,{541,571,16381,18541})
private abbrev s733 : State := (69247,0,36028797018963968,{73,127,571,16381,69247})
private abbrev s734 : State := (74167,0,288230376151711744,{571,16381,69247,74167})
private abbrev s735 : State := (131071,0,4722366482869645213696,{73,127,571,16381,69247,131071})
private abbrev s736 : State := (138493,0,9444732965739290427392,{73,127,571,16381,131071,138493})
private abbrev s737 : State := (149503,0,9671406556917033397649408,{127,571,16381,69247,131071,149503})
private abbrev s738 : State := (292351,0,2417851639229258349412352,{73,127,16381,69247,131071,292351})
private abbrev s739 : State := (524287,0,1267650600228229401496703205376,{73,127,16381,69247,131071,292351,524287})
private abbrev s740 : State := (2215903,0,77371252455336267181195264,{73,127,16381,131071,292351,2215903})
private abbrev s741 : State := (524287,0,2475880078570760549798248448,{73,127,571,16381,69247,131071,524287})
private abbrev s742 : State := (1048573,0,4951760157141521099596496896,{73,127,571,16381,69247,131071,1048573})
private abbrev s743 : State := (2215903,0,158456325028528675187087900672,{73,127,571,16381,131071,1048573,2215903})
private abbrev s744 : State := (138493,0,72057594037927936,{73,127,571,16381,138493})
private abbrev s745 : State := (149503,0,147573952589676412928,{127,571,16381,138493,149503})
private abbrev s746 : State := (292351,0,36893488147419103232,{73,127,16381,138493,292351})
private abbrev s747 : State := (524287,0,19342813113834066795298816,{73,127,16381,138493,292351,524287})
private abbrev s748 : State := (1048573,0,38685626227668133590597632,{73,127,16381,138493,292351,1048573})
private abbrev s749 : State := (9355231,0,618970019642690137449562112,{73,127,16381,138493,524287,9355231})
private abbrev s750 : State := (16777183,0,19807040628566084398385987584,{73,127,16381,138493,9355231,16777183})
private abbrev s751 : State := (33548287,0,40564819207303340847894502572032,{73,127,138493,9355231,16777183,33548287})
private abbrev s752 : State := (38273023,0,21267647932558653966460912964485513216,{127,138493,9355231,16777183,33548287,38273023})
private abbrev s753 : State := (299367391,0,680564733841876926926749214863536422912,{127,138493,16777183,33548287,38273023,299367391})
private abbrev s754 : State := (38273023,0,10384593717069655257060992658440192,{127,16381,138493,9355231,16777183,38273023})
private abbrev s755 : State := (66572383,0,332306998946228968225951765070086144,{138493,9355231,16777183,38273023,66572383})
private abbrev s756 : State := (33548287,0,1267650600228229401496703205376,{73,127,138493,524287,9355231,33548287})
private abbrev s757 : State := (16777183,0,618970019642690137449562112,{73,127,16381,138493,292351,16777183})
private abbrev s758 : State := (524287,0,37778931862957161709568,{73,127,571,16381,138493,524287})
private abbrev s759 : State := (149503,0,73786976294838206464,{127,571,16381,69247,149503})
private abbrev s760 : State := (292351,0,37778931862957161709568,{127,16381,69247,149503,292351})
private abbrev s761 : State := (524287,0,19807040628566084398385987584,{127,16381,69247,149503,292351,524287})
private abbrev s762 : State := (1048573,0,39614081257132168796771975168,{127,16381,69247,149503,292351,1048573})
private abbrev s763 : State := (2215903,0,633825300114114700748351602688,{127,16381,149503,292351,524287,2215903})
private abbrev s764 : State := (9355231,0,20282409603651670423947251286016,{127,16381,149503,524287,2215903,9355231})
private abbrev s765 : State := (16777183,0,649037107316853453566312041152512,{127,16381,149503,2215903,9355231,16777183})
private abbrev s766 : State := (524287,0,38685626227668133590597632,{127,571,16381,69247,149503,524287})
private abbrev s767 : State := (292351,0,18446744073709551616,{73,127,16381,69247,292351})
private abbrev s768 : State := (74167,0,2251799813685248,{541,571,16381,74167})
private abbrev s769 : State := (131071,0,295147905179352825856,{541,571,16381,74167,131071})
private abbrev s770 : State := (292351,0,151115727451828646838272,{541,16381,74167,131071,292351})
private abbrev s771 : State := (524287,0,79228162514264337593543950336,{541,16381,74167,131071,292351,524287})
private abbrev s772 : State := (1048573,0,158456325028528675187087900672,{541,16381,74167,131071,292351,1048573})
private abbrev s773 : State := (4194271,0,2535301200456458802993406410752,{541,16381,74167,292351,524287,4194271})
private abbrev s774 : State := (4431871,0,20769187434139310514121985316880384,{16381,74167,292351,524287,4194271,4431871})
private abbrev s775 : State := (9355231,0,664613997892457936451903530140172288,{16381,74167,524287,4194271,4431871,9355231})
private abbrev s776 : State := (16777183,0,21267647932558653966460912964485513216,{16381,74167,4194271,4431871,9355231,16777183})
private abbrev s777 : State := (33548287,0,43556142965880123323311949751266331066368,{74167,4194271,4431871,9355231,16777183,33548287})
private abbrev s778 : State := (9355231,0,81129638414606681695789005144064,{541,16381,74167,524287,4194271,9355231})
private abbrev s779 : State := (4431871,0,649037107316853453566312041152512,{16381,74167,131071,292351,524287,4431871})
private abbrev s780 : State := (524287,0,154742504910672534362390528,{541,571,16381,74167,131071,524287})
private abbrev s781 : State := (131071,0,36893488147419103232,{73,127,541,571,16381,131071})
private abbrev s782 : State := (137413,0,73786976294838206464,{73,571,16381,131071,137413})
private abbrev s783 : State := (149503,0,151115727451828646838272,{571,16381,131071,137413,149503})
private abbrev s784 : State := (292351,0,77371252455336267181195264,{16381,131071,137413,149503,292351})
private abbrev s785 : State := (524287,0,40564819207303340847894502572032,{16381,131071,137413,149503,292351,524287})
private abbrev s786 : State := (1048573,0,81129638414606681695789005144064,{16381,131071,137413,149503,292351,1048573})
private abbrev s787 : State := (4194271,0,1298074214633706907132624082305024,{16381,137413,149503,292351,524287,4194271})
private abbrev s788 : State := (9355231,0,41538374868278621028243970633760768,{16381,137413,149503,524287,4194271,9355231})
private abbrev s789 : State := (16777183,0,41538374868278621028243970633760768,{16381,137413,149503,292351,4194271,16777183})
private abbrev s790 : State := (33548287,0,85070591730234615865843651857942052864,{137413,149503,292351,4194271,16777183,33548287})
private abbrev s791 : State := (33554167,0,332306998946228968225951765070086144,{16381,137413,149503,292351,16777183,33554167})
private abbrev s792 : State := (281421823,0,85070591730234615865843651857942052864,{16381,149503,292351,4194271,16777183,281421823})
private abbrev s793 : State := (33548287,0,2658455991569831745807614120560689152,{137413,149503,292351,524287,4194271,33548287})
private abbrev s794 : State := (33554167,0,21267647932558653966460912964485513216,{137413,149503,292351,524287,33548287,33554167})
private abbrev s795 : State := (281421823,0,43556142965880123323311949751266331066368,{149503,292351,524287,33548287,33554167,281421823})
private abbrev s796 : State := (1073733343,0,680564733841876926926749214863536422912,{137413,149503,292351,524287,33548287,1073733343})
private abbrev s797 : State := (33554167,0,10384593717069655257060992658440192,{16381,137413,149503,292351,524287,33554167})
private abbrev s798 : State := (9355231,0,1298074214633706907132624082305024,{16381,131071,137413,149503,524287,9355231})
private abbrev s799 : State := (16777183,0,41538374868278621028243970633760768,{16381,131071,137413,149503,9355231,16777183})
private abbrev s800 : State := (524287,0,79228162514264337593543950336,{571,16381,131071,137413,149503,524287})
private abbrev s801 : State := (292351,0,37778931862957161709568,{73,16381,131071,137413,292351})
private abbrev s802 : State := (149503,0,75557863725914323419136,{127,541,571,16381,131071,149503})
private abbrev s803 : State := (292351,0,38685626227668133590597632,{127,541,16381,131071,149503,292351})
private abbrev s804 : State := (137413,0,562949953421312,{73,571,16381,137413})
private abbrev s805 : State := (149503,0,1152921504606846976,{571,16381,137413,149503})
private abbrev s806 : State := (18541,0,281474976710656,{541,571,8191,18541})
private abbrev s807 : State := (69247,0,36028797018963968,{571,8191,18541,69247})
private abbrev s808 : State := (131071,0,4722366482869645213696,{571,8191,18541,69247,131071})
private abbrev s809 : State := (138493,0,9444732965739290427392,{571,8191,18541,131071,138493})
private abbrev s810 : State := (262111,0,302231454903657293676544,{571,18541,131071,138493,262111})
private abbrev s811 : State := (292351,0,154742504910672534362390528,{18541,131071,138493,262111,292351})
private abbrev s812 : State := (524221,0,604462909807314587353088,{571,18541,131071,138493,524221})
private abbrev s813 : State := (524287,0,158456325028528675187087900672,{571,18541,131071,138493,262111,524287})
private abbrev s814 : State := (2373247,0,38685626227668133590597632,{571,131071,138493,262111,2373247})
private abbrev s815 : State := (4194271,0,1237940039285380274899124224,{571,138493,262111,2373247,4194271})
private abbrev s816 : State := (292351,0,4835703278458516698824704,{8191,18541,131071,138493,292351})
private abbrev s817 : State := (524287,0,2535301200456458802993406410752,{8191,18541,131071,138493,292351,524287})
private abbrev s818 : State := (1048447,0,618970019642690137449562112,{18541,131071,138493,292351,1048447})
private abbrev s819 : State := (2096893,0,1237940039285380274899124224,{18541,131071,138493,292351,2096893})
private abbrev s820 : State := (2373247,0,158456325028528675187087900672,{131071,138493,292351,2096893,2373247})
private abbrev s821 : State := (4194271,0,39614081257132168796771975168,{18541,138493,292351,2096893,4194271})
private abbrev s822 : State := (9355231,0,39614081257132168796771975168,{18541,131071,138493,2096893,9355231})
private abbrev s823 : State := (9492991,0,20282409603651670423947251286016,{131071,138493,2096893,9355231,9492991})
private abbrev s824 : State := (9492991,0,633825300114114700748351602688,{131071,138493,292351,2096893,9492991})
private abbrev s825 : State := (2373247,0,79228162514264337593543950336,{131071,138493,292351,1048447,2373247})
private abbrev s826 : State := (4194271,0,2535301200456458802993406410752,{138493,292351,1048447,2373247,4194271})
private abbrev s827 : State := (4746493,0,5070602400912917605986812821504,{138493,292351,1048447,4194271,4746493})
private abbrev s828 : State := (9355231,0,81129638414606681695789005144064,{138493,1048447,2373247,4194271,9355231})
private abbrev s829 : State := (33554167,0,20282409603651670423947251286016,{138493,292351,1048447,2373247,33554167})
private abbrev s830 : State := (4746493,0,158456325028528675187087900672,{131071,138493,292351,1048447,4746493})
private abbrev s831 : State := (9355231,0,5070602400912917605986812821504,{131071,138493,1048447,4746493,9355231})
private abbrev s832 : State := (67108351,0,81129638414606681695789005144064,{138493,292351,1048447,4746493,67108351})
private abbrev s833 : State := (9355231,0,2535301200456458802993406410752,{131071,138493,1048447,2373247,9355231})
private abbrev s834 : State := (4194271,0,19807040628566084398385987584,{18541,138493,292351,1048447,4194271})
private abbrev s835 : State := (9355231,0,633825300114114700748351602688,{18541,138493,1048447,4194271,9355231})
private abbrev s836 : State := (2373247,0,618970019642690137449562112,{8191,131071,138493,292351,2373247})
private abbrev s837 : State := (524287,0,4951760157141521099596496896,{571,8191,18541,131071,138493,524287})
private abbrev s838 : State := (1048447,0,633825300114114700748351602688,{571,18541,131071,138493,524287,1048447})
private abbrev s839 : State := (1048573,0,1267650600228229401496703205376,{571,18541,131071,138493,1048447,1048573})
private abbrev s840 : State := (2096893,0,2535301200456458802993406410752,{571,18541,131071,138493,1048573,2096893})
private abbrev s841 : State := (2373247,0,324518553658426726783156020576256,{571,131071,138493,1048573,2096893,2373247})
private abbrev s842 : State := (4194271,0,10384593717069655257060992658440192,{571,138493,1048573,2096893,2373247,4194271})
private abbrev s843 : State := (4746493,0,20769187434139310514121985316880384,{571,138493,1048573,2096893,4194271,4746493})
private abbrev s844 : State := (33554167,0,83076749736557242056487941267521536,{571,138493,1048573,2096893,2373247,33554167})
private abbrev s845 : State := (4746493,0,649037107316853453566312041152512,{571,131071,138493,1048573,2096893,4746493})
private abbrev s846 : State := (4194271,0,81129638414606681695789005144064,{571,18541,138493,1048573,2096893,4194271})
private abbrev s847 : State := (2373247,0,162259276829213363391578010288128,{571,131071,138493,1048447,1048573,2373247})
private abbrev s848 : State := (4194271,0,5192296858534827628530496329220096,{571,138493,1048447,1048573,2373247,4194271})
private abbrev s849 : State := (2096893,0,1267650600228229401496703205376,{571,18541,131071,138493,524287,2096893})
private abbrev s850 : State := (1048573,0,9903520314283042199192993792,{571,8191,18541,131071,138493,1048573})
private abbrev s851 : State := (262111,0,151115727451828646838272,{571,18541,69247,131071,262111})
private abbrev s852 : State := (292351,0,77371252455336267181195264,{18541,69247,131071,262111,292351})
private abbrev s853 : State := (524221,0,154742504910672534362390528,{18541,69247,131071,292351,524221})
private abbrev s854 : State := (524287,0,81129638414606681695789005144064,{18541,69247,131071,292351,524221,524287})
private abbrev s855 : State := (1048573,0,162259276829213363391578010288128,{18541,69247,131071,292351,524221,1048573})
private abbrev s856 : State := (2215903,0,5192296858534827628530496329220096,{18541,131071,292351,524221,1048573,2215903})
private abbrev s857 : State := (2373247,0,20769187434139310514121985316880384,{69247,131071,292351,524221,1048573,2373247})
private abbrev s858 : State := (4194271,0,5192296858534827628530496329220096,{18541,69247,292351,524221,1048573,4194271})
private abbrev s859 : State := (9355231,0,166153499473114484112975882535043072,{18541,69247,524221,1048573,4194271,9355231})
private abbrev s860 : State := (9492991,0,2658455991569831745807614120560689152,{69247,292351,524221,1048573,4194271,9492991})
private abbrev s861 : State := (33554167,0,41538374868278621028243970633760768,{18541,69247,292351,524221,1048573,33554167})
private abbrev s862 : State := (9355231,0,5192296858534827628530496329220096,{18541,69247,131071,524221,1048573,9355231})
private abbrev s863 : State := (9492991,0,2658455991569831745807614120560689152,{69247,131071,524221,1048573,9355231,9492991})
private abbrev s864 : State := (67108351,0,1361129467683753853853498429727072845824,{69247,524221,1048573,9355231,9492991,67108351})
private abbrev s865 : State := (9492991,0,83076749736557242056487941267521536,{69247,131071,292351,524221,1048573,9492991})
private abbrev s866 : State := (2215903,0,2596148429267413814265248164610048,{18541,131071,292351,524221,524287,2215903})
private abbrev s867 : State := (2373247,0,332306998946228968225951765070086144,{131071,292351,524221,524287,2215903,2373247})
private abbrev s868 : State := (4194271,0,10633823966279326983230456482242756608,{292351,524221,524287,2215903,2373247,4194271})
private abbrev s869 : State := (4746493,0,21267647932558653966460912964485513216,{292351,524221,524287,2215903,4194271,4746493})
private abbrev s870 : State := (9355231,0,340282366920938463463374607431768211456,{524221,524287,2215903,2373247,4194271,9355231})
private abbrev s871 : State := (16777183,0,340282366920938463463374607431768211456,{292351,524221,2215903,2373247,4194271,16777183})
private abbrev s872 : State := (33554167,0,2722258935367507707706996859454145691648,{292351,524221,2215903,2373247,16777183,33554167})
private abbrev s873 : State := (4746493,0,664613997892457936451903530140172288,{131071,292351,524221,524287,2215903,4746493})
private abbrev s874 : State := (9355231,0,21267647932558653966460912964485513216,{131071,524221,524287,2215903,4746493,9355231})
private abbrev s875 : State := (16777183,0,680564733841876926926749214863536422912,{131071,524221,2215903,4746493,9355231,16777183})
private abbrev s876 : State := (67108351,0,10889035741470030830827987437816582766592,{524221,524287,2215903,4746493,9355231,67108351})
private abbrev s877 : State := (299367391,0,348449143727040986586495598010130648530944,{524221,524287,2215903,4746493,67108351,299367391})
private abbrev s878 : State := (536866807,0,2787593149816327892691964784081045188247552,{524221,524287,2215903,4746493,299367391,536866807})
private abbrev s879 : State := (607551103,0,356811923176489970264571492362373784095686656,{524221,524287,2215903,299367391,536866807,607551103})
private abbrev s880 : State := (536866807,0,87112285931760246646623899502532662132736,{524221,524287,2215903,4746493,9355231,536866807})
private abbrev s881 : State := (16777183,0,21267647932558653966460912964485513216,{131071,292351,524221,2215903,4746493,16777183})
private abbrev s882 : State := (9355231,0,10633823966279326983230456482242756608,{131071,524221,524287,2215903,2373247,9355231})
private abbrev s883 : State := (4194271,0,83076749736557242056487941267521536,{18541,292351,524221,524287,2215903,4194271})
private abbrev s884 : State := (9355231,0,2658455991569831745807614120560689152,{18541,524221,524287,2215903,4194271,9355231})
private abbrev s885 : State := (9492991,0,1361129467683753853853498429727072845824,{524221,524287,2215903,4194271,9355231,9492991})
private abbrev s886 : State := (2373247,0,10384593717069655257060992658440192,{69247,131071,292351,524221,524287,2373247})
private abbrev s887 : State := (4194271,0,332306998946228968225951765070086144,{69247,292351,524221,524287,2373247,4194271})
private abbrev s888 : State := (4746493,0,664613997892457936451903530140172288,{69247,292351,524221,524287,4194271,4746493})
private abbrev s889 : State := (9355231,0,21267647932558653966460912964485513216,{69247,524221,524287,4194271,4746493,9355231})
private abbrev s890 : State := (4746493,0,20769187434139310514121985316880384,{69247,131071,292351,524221,524287,4746493})
private abbrev s891 : State := (524287,0,40564819207303340847894502572032,{18541,69247,131071,262111,292351,524287})
private abbrev s892 : State := (1048573,0,81129638414606681695789005144064,{18541,69247,131071,262111,292351,1048573})
private abbrev s893 : State := (2215903,0,2596148429267413814265248164610048,{18541,131071,262111,292351,1048573,2215903})
private abbrev s894 : State := (524221,0,302231454903657293676544,{571,18541,69247,131071,524221})
private abbrev s895 : State := (524287,0,158456325028528675187087900672,{571,18541,69247,131071,524221,524287})
private abbrev s896 : State := (292351,0,2417851639229258349412352,{8191,18541,69247,131071,292351})
private abbrev s897 : State := (524287,0,1267650600228229401496703205376,{8191,18541,69247,131071,292351,524287})
private abbrev s898 : State := (138493,0,72057594037927936,{571,8191,18541,138493})
private abbrev s899 : State := (262111,0,2305843009213693952,{571,18541,138493,262111})
private abbrev s900 : State := (292351,0,1180591620717411303424,{18541,138493,262111,292351})
private abbrev s901 : State := (524221,0,2361183241434822606848,{18541,138493,292351,524221})
private abbrev s902 : State := (524287,0,1237940039285380274899124224,{18541,138493,292351,524221,524287})
private abbrev s903 : State := (1048573,0,2475880078570760549798248448,{18541,138493,292351,524221,1048573})
private abbrev s904 : State := (2373247,0,316912650057057350374175801344,{138493,292351,524221,1048573,2373247})
private abbrev s905 : State := (4746493,0,633825300114114700748351602688,{138493,292351,524221,1048573,4746493})
private abbrev s906 : State := (9355231,0,20282409603651670423947251286016,{138493,524221,1048573,4746493,9355231})
private abbrev s907 : State := (9355231,0,10141204801825835211973625643008,{138493,524221,1048573,2373247,9355231})
private abbrev s908 : State := (524287,0,618970019642690137449562112,{18541,138493,262111,292351,524287})
private abbrev s909 : State := (524221,0,4611686018427387904,{571,18541,138493,524221})
private abbrev s910 : State := (292351,0,36893488147419103232,{8191,18541,138493,292351})
private abbrev s911 : State := (262111,0,1152921504606846976,{571,18541,69247,262111})
private abbrev s912 : State := (292351,0,590295810358705651712,{18541,69247,262111,292351})
private abbrev s913 : State := (131071,0,36893488147419103232,{541,571,8191,18541,131071})
private abbrev s914 : State := (69247,0,18014398509481984,{73,127,571,8191,69247})
private abbrev s915 : State := (74167,0,144115188075855872,{571,8191,69247,74167})
private abbrev s916 : State := (9343,0,2199023255552,{127,541,571,9343})
private abbrev s917 : State := (1663,0,549755813888,{11,73,127,541,1663})
private abbrev s918 : State := (571,0,8589934592,{73,127,271,571})
private abbrev s919 : State := (103,0,4194304,{11,17,37,103})
private abbrev s920 : State := (127,0,536870912,{11,17,37,103,127})
private abbrev s921 : State := (271,0,8589934592,{11,37,103,127,271})
private abbrev s922 : State := (541,0,17179869184,{11,37,103,127,541})
private abbrev s923 : State := (127,0,67108864,{11,13,17,37,127})
private abbrev s924 : State := (43,0,1048576,{13,17,19,43})
private abbrev s925 : State := (67,0,4194304,{13,19,43,67})
private abbrev s926 : State := (103,0,33554432,{19,43,67,103})
private abbrev s927 : State := (127,0,4294967296,{19,43,67,103,127})
private abbrev s928 : State := (151,0,34359738368,{43,67,103,127,151})
private abbrev s929 : State := (607,0,137438953472,{43,67,103,127,607})
private abbrev s930 : State := (823,0,34359738368,{19,43,67,127,823})
private abbrev s931 : State := (2143,0,137438953472,{19,43,103,127,2143})
private abbrev s932 : State := (5503,0,549755813888,{19,67,103,127,5503})
private abbrev s933 : State := (8191,0,4503599627370496,{19,67,103,127,5503,8191})
private abbrev s934 : State := (13183,0,70368744177664,{19,67,127,5503,13183})
private abbrev s935 : State := (34303,0,36028797018963968,{19,127,5503,13183,34303})
private abbrev s936 : State := (131071,0,4722366482869645213696,{19,127,5503,13183,34303,131071})
private abbrev s937 : State := (274423,0,37778931862957161709568,{19,127,5503,13183,131071,274423})
private abbrev s938 : State := (500953,0,9444732965739290427392,{127,5503,34303,131071,500953})
private abbrev s939 : State := (524287,0,4951760157141521099596496896,{127,5503,34303,131071,500953,524287})
private abbrev s940 : State := (1397761,0,18889465931478580854784,{34303,131071,500953,1397761})
private abbrev s941 : State := (2795521,0,37778931862957161709568,{34303,131071,500953,2795521})
private abbrev s942 : State := (4007623,0,302231454903657293676544,{34303,131071,2795521,4007623})
private abbrev s943 : State := (4194271,0,1208925819614629174706176,{34303,500953,2795521,4194271})
private abbrev s944 : State := (5591041,0,75557863725914323419136,{34303,131071,500953,5591041})
private abbrev s945 : State := (64121983,0,4835703278458516698824704,{34303,131071,2795521,64121983})
private abbrev s946 : State := (67108351,0,2475880078570760549798248448,{34303,2795521,64121983,67108351})
private abbrev s947 : State := (4007623,0,151115727451828646838272,{34303,131071,1397761,4007623})
private abbrev s948 : State := (4194271,0,4835703278458516698824704,{34303,1397761,4007623,4194271})
private abbrev s949 : State := (4194271,0,604462909807314587353088,{34303,500953,1397761,4194271})
private abbrev s950 : State := (4007623,0,75557863725914323419136,{127,5503,34303,131071,4007623})
private abbrev s951 : State := (524287,0,2475880078570760549798248448,{19,127,5503,13183,34303,131071,524287})
private abbrev s952 : State := (1048573,0,4951760157141521099596496896,{19,127,5503,13183,34303,131071,1048573})
private abbrev s953 : State := (1397761,0,9903520314283042199192993792,{19,13183,34303,131071,1048573,1397761})
private abbrev s954 : State := (3348481,0,9903520314283042199192993792,{19,5503,34303,131071,1048573,3348481})
private abbrev s955 : State := (4194271,0,158456325028528675187087900672,{19,127,5503,13183,34303,1048573,4194271})
private abbrev s956 : State := (13393927,0,1267650600228229401496703205376,{19,5503,34303,1048573,4194271,13393927})
private abbrev s957 : State := (20856223,0,5070602400912917605986812821504,{127,5503,13183,1048573,4194271,20856223})
private abbrev s958 : State := (33554167,0,1267650600228229401496703205376,{19,127,5503,13183,34303,1048573,33554167})
private abbrev s959 : State := (34851847,0,10141204801825835211973625643008,{19,5503,13183,1048573,33554167,34851847})
private abbrev s960 : State := (39845887,0,2658455991569831745807614120560689152,{127,5503,13183,34303,1048573,33554167,39845887})
private abbrev s961 : State := (106229911,0,10141204801825835211973625643008,{13183,34303,1048573,33554167,106229911})
private abbrev s962 : State := (1073733343,0,324518553658426726783156020576256,{13183,34303,1048573,106229911,1073733343})
private abbrev s963 : State := (139407391,0,40564819207303340847894502572032,{19,5503,13183,1048573,33554167,139407391})
private abbrev s964 : State := (34851847,0,1267650600228229401496703205376,{19,5503,13183,1048573,4194271,34851847})
private abbrev s965 : State := (39845887,0,2658455991569831745807614120560689152,{5503,13183,1048573,4194271,34851847,39845887})
private abbrev s966 : State := (69703693,0,2535301200456458802993406410752,{19,5503,13183,1048573,4194271,69703693})
private abbrev s967 : State := (2147477503,0,5192296858534827628530496329220096,{19,5503,13183,4194271,69703693,2147477503})
private abbrev s968 : State := (2147483647,0,11150372599265311570767859136324180752990208,{19,5503,13183,4194271,69703693,2147477503,2147483647})
private abbrev s969 : State := (2885156863,0,5846006549323611672814739330865132078623730171904,{19,13183,4194271,69703693,2147477503,2147483647,2885156863})
private abbrev s970 : State := (2147483647,0,5444517870735015415413993718908291383296,{19,5503,13183,1048573,4194271,69703693,2147483647})
private abbrev s971 : State := (39845887,0,332306998946228968225951765070086144,{127,5503,13183,34303,1048573,4194271,39845887})
private abbrev s972 : State := (139407391,0,10633823966279326983230456482242756608,{5503,13183,1048573,4194271,39845887,139407391})
private abbrev s973 : State := (13393927,0,39614081257132168796771975168,{19,5503,34303,131071,1048573,13393927})
private abbrev s974 : State := (1397761,0,4951760157141521099596496896,{19,13183,34303,131071,524287,1397761})
private abbrev s975 : State := (2795521,0,9903520314283042199192993792,{19,13183,34303,131071,524287,2795521})
private abbrev s976 : State := (4194271,0,316912650057057350374175801344,{19,13183,34303,524287,2795521,4194271})
private abbrev s977 : State := (5591041,0,19807040628566084398385987584,{19,13183,34303,131071,524287,5591041})
private abbrev s978 : State := (16777183,0,316912650057057350374175801344,{19,13183,34303,131071,2795521,16777183})
private abbrev s979 : State := (20856223,0,10141204801825835211973625643008,{13183,131071,2795521,16777183,20856223})
private abbrev s980 : State := (67108351,0,5192296858534827628530496329220096,{13183,2795521,16777183,20856223,67108351})
private abbrev s981 : State := (39845887,0,664613997892457936451903530140172288,{13183,34303,131071,2795521,16777183,39845887})
private abbrev s982 : State := (4194271,0,158456325028528675187087900672,{19,13183,34303,524287,1397761,4194271})
private abbrev s983 : State := (16777183,0,5070602400912917605986812821504,{19,13183,34303,1397761,4194271,16777183})
private abbrev s984 : State := (3348481,0,4951760157141521099596496896,{19,5503,34303,131071,524287,3348481})
private abbrev s985 : State := (274423,0,288230376151711744,{19,127,5503,13183,274423})
private abbrev s986 : State := (500953,0,576460752303423488,{127,5503,274423,500953})
private abbrev s987 : State := (524287,0,302231454903657293676544,{127,5503,274423,500953,524287})
private abbrev s988 : State := (1048573,0,604462909807314587353088,{127,5503,274423,500953,1048573})
private abbrev s989 : State := (1397761,0,1208925819614629174706176,{274423,500953,1048573,1397761})
private abbrev s990 : State := (2195383,0,9671406556917033397649408,{500953,1048573,1397761,2195383})
private abbrev s991 : State := (2795521,0,19342813113834066795298816,{500953,1048573,2195383,2795521})
private abbrev s992 : State := (4007623,0,154742504910672534362390528,{1048573,2195383,2795521,4007623})
private abbrev s993 : State := (524287,0,151115727451828646838272,{19,127,5503,13183,274423,524287})
private abbrev s994 : State := (500953,0,72057594037927936,{127,5503,34303,500953})
private abbrev s995 : State := (68071,0,562949953421312,{19,5503,13183,68071})
private abbrev s996 : State := (131071,0,73786976294838206464,{19,5503,13183,68071,131071})
private abbrev s997 : State := (26161,0,1099511627776,{19,67,5503,26161})
private abbrev s998 : State := (34303,0,562949953421312,{19,5503,26161,34303})
private abbrev s999 : State := (52321,0,1125899906842624,{19,5503,34303,52321})
private abbrev s1000 : State := (131071,0,147573952589676412928,{19,5503,34303,52321,131071})
private abbrev s1001 : State := (8191,0,35184372088832,{19,43,67,103,127,8191})
private abbrev s1002 : State := (13183,0,4503599627370496,{19,43,67,127,8191,13183})
private abbrev s1003 : State := (16381,0,9007199254740992,{19,43,67,127,13183,16381})
private abbrev s1004 : State := (34303,0,4611686018427387904,{19,43,127,13183,16381,34303})
private abbrev s1005 : State := (131071,0,604462909807314587353088,{19,43,127,13183,16381,34303,131071})
private abbrev s1006 : State := (207517,0,1208925819614629174706176,{13183,16381,34303,131071,207517})
private abbrev s1007 : State := (274423,0,4835703278458516698824704,{19,43,127,13183,16381,131071,274423})
private abbrev s1008 : State := (418303,0,309485009821345068724781056,{127,13183,16381,34303,131071,418303})
private abbrev s1009 : State := (500953,0,1208925819614629174706176,{43,127,16381,34303,131071,500953})
private abbrev s1010 : State := (524287,0,316912650057057350374175801344,{19,43,127,13183,16381,34303,131071,524287})
private abbrev s1011 : State := (622477,0,1208925819614629174706176,{43,127,13183,34303,131071,622477})
private abbrev s1012 : State := (699007,0,154742504910672534362390528,{13183,34303,131071,622477,699007})
private abbrev s1013 : State := (1244953,0,2417851639229258349412352,{43,127,13183,34303,131071,1244953})
private abbrev s1014 : State := (3348481,0,2417851639229258349412352,{43,34303,131071,622477,3348481})
private abbrev s1015 : State := (4194271,0,38685626227668133590597632,{43,127,13183,34303,622477,4194271})
private abbrev s1016 : State := (4534951,0,9671406556917033397649408,{127,34303,131071,622477,4534951})
private abbrev s1017 : State := (11184127,0,2475880078570760549798248448,{13183,34303,131071,622477,11184127})
private abbrev s1018 : State := (22368253,0,4951760157141521099596496896,{13183,34303,131071,622477,22368253})
private abbrev s1019 : State := (67108351,0,1267650600228229401496703205376,{13183,34303,622477,11184127,67108351})
private abbrev s1020 : State := (13393927,0,9671406556917033397649408,{43,34303,131071,622477,13393927})
private abbrev s1021 : State := (67108351,0,4951760157141521099596496896,{43,34303,622477,13393927,67108351})
private abbrev s1022 : State := (699007,0,77371252455336267181195264,{19,13183,16381,34303,131071,699007})
private abbrev s1023 : State := (4194271,0,2475880078570760549798248448,{19,13183,16381,34303,699007,4194271})
private abbrev s1024 : State := (20856223,0,79228162514264337593543950336,{13183,16381,699007,4194271,20856223})
private abbrev s1025 : State := (22368223,0,2535301200456458802993406410752,{13183,16381,4194271,20856223,22368223})
private abbrev s1026 : State := (33548287,0,162259276829213363391578010288128,{13183,699007,4194271,20856223,33548287})
private abbrev s1027 : State := (33554167,0,633825300114114700748351602688,{13183,16381,699007,20856223,33554167})
private abbrev s1028 : State := (22368223,0,79228162514264337593543950336,{19,13183,16381,34303,4194271,22368223})
private abbrev s1029 : State := (33548287,0,162259276829213363391578010288128,{19,13183,34303,4194271,22368223,33548287})
private abbrev s1030 : State := (33554167,0,633825300114114700748351602688,{19,13183,16381,34303,22368223,33554167})
private abbrev s1031 : State := (39845887,0,166153499473114484112975882535043072,{13183,16381,34303,4194271,22368223,39845887})
private abbrev s1032 : State := (159354367,0,40564819207303340847894502572032,{13183,34303,4194271,22368223,159354367})
private abbrev s1033 : State := (33548287,0,5070602400912917605986812821504,{19,13183,34303,699007,4194271,33548287})
private abbrev s1034 : State := (33554167,0,40564819207303340847894502572032,{19,13183,34303,699007,33548287,33554167})
private abbrev s1035 : State := (39845887,0,10633823966279326983230456482242756608,{13183,34303,699007,4194271,33548287,39845887})
private abbrev s1036 : State := (2147483647,0,22835963083295358096932575511191922182123945984,{13183,34303,699007,4194271,33548287,39845887,2147483647})
private abbrev s1037 : State := (33554167,0,19807040628566084398385987584,{19,13183,16381,34303,699007,33554167})
private abbrev s1038 : State := (39845887,0,41538374868278621028243970633760768,{13183,16381,34303,699007,33554167,39845887})
private abbrev s1039 : State := (1073733343,0,1329227995784915872903807060280344576,{13183,16381,34303,699007,39845887,1073733343})
private abbrev s1040 : State := (2147483647,0,89202980794122492566142873090593446023921664,{13183,16381,34303,699007,33554167,39845887,2147483647})
private abbrev s1041 : State := (39845887,0,5192296858534827628530496329220096,{13183,16381,34303,699007,4194271,39845887})
private abbrev s1042 : State := (20856223,0,2475880078570760549798248448,{13183,16381,131071,699007,20856223})
private abbrev s1043 : State := (207517,0,9223372036854775808,{13183,16381,34303,207517})
private abbrev s1044 : State := (274423,0,73786976294838206464,{13183,16381,207517,274423})
private abbrev s1045 : State := (524287,0,38685626227668133590597632,{13183,16381,207517,274423,524287})
private abbrev s1046 : State := (2195383,0,590295810358705651712,{13183,16381,207517,2195383})
private abbrev s1047 : State := (524287,0,4835703278458516698824704,{13183,16381,34303,207517,524287})
private abbrev s1048 : State := (274423,0,36893488147419103232,{19,43,127,13183,16381,274423})
private abbrev s1049 : State := (418303,0,18889465931478580854784,{127,13183,16381,274423,418303})
private abbrev s1050 : State := (524287,0,9903520314283042199192993792,{127,13183,16381,274423,418303,524287})
private abbrev s1051 : State := (1048573,0,19807040628566084398385987584,{127,13183,16381,274423,418303,1048573})
private abbrev s1052 : State := (2195383,0,158456325028528675187087900672,{127,13183,16381,418303,1048573,2195383})
private abbrev s1053 : State := (3348481,0,316912650057057350374175801344,{16381,418303,1048573,2195383,3348481})
private abbrev s1054 : State := (13393927,0,1267650600228229401496703205376,{16381,418303,1048573,2195383,13393927})
private abbrev s1055 : State := (33548287,0,324518553658426726783156020576256,{127,13183,418303,1048573,2195383,33548287})
private abbrev s1056 : State := (66572383,0,5070602400912917605986812821504,{13183,418303,1048573,2195383,66572383})
private abbrev s1057 : State := (557627281,0,316912650057057350374175801344,{13183,16381,418303,1048573,557627281})
private abbrev s1058 : State := (2147477503,0,649037107316853453566312041152512,{13183,16381,418303,557627281,2147477503})
private abbrev s1059 : State := (2147483647,0,1393796574908163946345982392040522594123776,{13183,16381,418303,557627281,2147477503,2147483647})
private abbrev s1060 : State := (2147483647,0,680564733841876926926749214863536422912,{13183,16381,418303,1048573,557627281,2147483647})
private abbrev s1061 : State := (2147477503,0,324518553658426726783156020576256,{127,13183,16381,418303,2195383,2147477503})
private abbrev s1062 : State := (3348481,0,39614081257132168796771975168,{16381,274423,418303,1048573,3348481})
private abbrev s1063 : State := (2195383,0,79228162514264337593543950336,{127,13183,16381,418303,524287,2195383})
private abbrev s1064 : State := (500953,0,73786976294838206464,{43,127,16381,274423,500953})
private abbrev s1065 : State := (524287,0,38685626227668133590597632,{43,127,16381,274423,500953,524287})
private abbrev s1066 : State := (699007,0,4951760157141521099596496896,{16381,274423,500953,524287,699007})
private abbrev s1067 : State := (1048573,0,9903520314283042199192993792,{16381,274423,500953,699007,1048573})
private abbrev s1068 : State := (2195383,0,39614081257132168796771975168,{16381,500953,524287,699007,2195383})
private abbrev s1069 : State := (4007623,0,39614081257132168796771975168,{16381,274423,524287,699007,4007623})
private abbrev s1070 : State := (16777183,0,1267650600228229401496703205376,{16381,274423,699007,4007623,16777183})
private abbrev s1071 : State := (22368223,0,40564819207303340847894502572032,{16381,274423,4007623,16777183,22368223})
private abbrev s1072 : State := (33548287,0,83076749736557242056487941267521536,{274423,4007623,16777183,22368223,33548287})
private abbrev s1073 : State := (33548287,0,2596148429267413814265248164610048,{274423,699007,4007623,16777183,33548287})
private abbrev s1074 : State := (22368223,0,1267650600228229401496703205376,{16381,274423,524287,4007623,22368223})
private abbrev s1075 : State := (1048573,0,77371252455336267181195264,{43,127,16381,274423,500953,1048573})
private abbrev s1076 : State := (2195383,0,618970019642690137449562112,{43,127,16381,500953,1048573,2195383})
private abbrev s1077 : State := (4007623,0,4951760157141521099596496896,{43,127,16381,1048573,2195383,4007623})
private abbrev s1078 : State := (11184127,0,10141204801825835211973625643008,{16381,1048573,2195383,4007623,11184127})
private abbrev s1079 : State := (22368253,0,20282409603651670423947251286016,{16381,1048573,2195383,4007623,22368253})
private abbrev s1080 : State := (33548287,0,41538374868278621028243970633760768,{1048573,2195383,4007623,22368253,33548287})
private abbrev s1081 : State := (33548287,0,20769187434139310514121985316880384,{1048573,2195383,4007623,11184127,33548287})
private abbrev s1082 : State := (2195383,0,309485009821345068724781056,{43,127,16381,500953,524287,2195383})
private abbrev s1083 : State := (699007,0,9444732965739290427392,{16381,274423,500953,699007})
private abbrev s1084 : State := (524287,0,19342813113834066795298816,{19,43,127,13183,16381,274423,524287})
private abbrev s1085 : State := (622477,0,38685626227668133590597632,{43,127,13183,274423,524287,622477})
private abbrev s1086 : State := (699007,0,4951760157141521099596496896,{13183,274423,524287,622477,699007})
private abbrev s1087 : State := (1048573,0,9903520314283042199192993792,{13183,274423,622477,699007,1048573})
private abbrev s1088 : State := (1244953,0,9903520314283042199192993792,{13183,274423,524287,699007,1244953})
private abbrev s1089 : State := (2195383,0,39614081257132168796771975168,{13183,524287,622477,699007,2195383})
private abbrev s1090 : State := (1048573,0,77371252455336267181195264,{43,127,13183,274423,622477,1048573})
private abbrev s1091 : State := (1244953,0,154742504910672534362390528,{43,127,13183,274423,1048573,1244953})
private abbrev s1092 : State := (2195383,0,1237940039285380274899124224,{43,127,13183,1048573,1244953,2195383})
private abbrev s1093 : State := (3348481,0,309485009821345068724781056,{43,274423,1048573,1244953,3348481})
private abbrev s1094 : State := (23600377,0,618970019642690137449562112,{1048573,1244953,3348481,23600377})
private abbrev s1095 : State := (4534951,0,1237940039285380274899124224,{127,274423,1048573,1244953,4534951})
private abbrev s1096 : State := (2195383,0,618970019642690137449562112,{43,127,13183,622477,1048573,2195383})
private abbrev s1097 : State := (1244953,0,77371252455336267181195264,{43,127,13183,274423,524287,1244953})
private abbrev s1098 : State := (2195383,0,618970019642690137449562112,{43,127,13183,524287,1244953,2195383})
private abbrev s1099 : State := (699007,0,2475880078570760549798248448,{19,13183,16381,274423,524287,699007})
private abbrev s1100 : State := (1048573,0,4951760157141521099596496896,{19,13183,16381,274423,699007,1048573})
private abbrev s1101 : State := (1048573,0,38685626227668133590597632,{19,43,127,13183,16381,274423,1048573})
private abbrev s1102 : State := (622477,0,73786976294838206464,{43,127,13183,274423,622477})
private abbrev s1103 : State := (699007,0,9444732965739290427392,{13183,274423,622477,699007})
private abbrev s1104 : State := (1244953,0,18889465931478580854784,{13183,274423,699007,1244953})
private abbrev s1105 : State := (418303,0,2361183241434822606848,{127,13183,16381,34303,418303})
private abbrev s1106 : State := (500953,0,9223372036854775808,{43,127,16381,34303,500953})
private abbrev s1107 : State := (524287,0,4835703278458516698824704,{43,127,16381,34303,500953,524287})
private abbrev s1108 : State := (699007,0,618970019642690137449562112,{16381,34303,500953,524287,699007})
private abbrev s1109 : State := (524287,0,2417851639229258349412352,{19,43,127,13183,16381,34303,524287})
private abbrev s1110 : State := (622477,0,4835703278458516698824704,{43,127,13183,34303,524287,622477})
private abbrev s1111 : State := (699007,0,618970019642690137449562112,{13183,34303,524287,622477,699007})
private abbrev s1112 : State := (68071,0,72057594037927936,{19,43,13183,16381,68071})
private abbrev s1113 : State := (131071,0,9444732965739290427392,{19,43,13183,16381,68071,131071})
private abbrev s1114 : State := (16381,0,70368744177664,{19,43,67,103,127,16381})
private abbrev s1115 : State := (26161,0,140737488355328,{19,43,67,16381,26161})
private abbrev s1116 : State := (34303,0,72057594037927936,{19,43,16381,26161,34303})
private abbrev s1117 : State := (52321,0,144115188075855872,{19,43,16381,34303,52321})
private abbrev s1118 : State := (131071,0,18889465931478580854784,{19,43,16381,34303,52321,131071})
private abbrev s1119 : State := (151,0,268435456,{43,67,103,151})
private abbrev s1120 : State := (823,0,2147483648,{43,67,151,823})
private abbrev s1121 : State := (2143,0,68719476736,{43,151,823,2143})
private abbrev s1122 : State := (4831,0,68719476736,{43,67,823,4831})
private abbrev s1123 : State := (5503,0,8796093022208,{67,823,4831,5503})
private abbrev s1124 : State := (8191,0,562949953421312,{43,67,823,4831,8191})
private abbrev s1125 : State := (9661,0,137438953472,{43,67,823,9661})
private abbrev s1126 : State := (34303,0,70368744177664,{43,823,9661,34303})
private abbrev s1127 : State := (110281,0,274877906944,{43,9661,110281})
private abbrev s1128 : State := (131071,0,36028797018963968,{43,9661,110281,131071})
private abbrev s1129 : State := (524287,0,144115188075855872,{43,9661,110281,524287})
private abbrev s1130 : State := (882247,0,1152921504606846976,{43,9661,524287,882247})
private abbrev s1131 : State := (131071,0,18014398509481984,{43,67,823,9661,131071})
private abbrev s1132 : State := (283111,0,144115188075855872,{67,9661,131071,283111})
private abbrev s1133 : State := (524287,0,75557863725914323419136,{67,9661,131071,283111,524287})
private abbrev s1134 : State := (1048573,0,151115727451828646838272,{67,9661,131071,283111,1048573})
private abbrev s1135 : State := (441127,0,144115188075855872,{43,9661,131071,441127})
private abbrev s1136 : State := (524287,0,75557863725914323419136,{43,9661,131071,441127,524287})
private abbrev s1137 : State := (882253,0,151115727451828646838272,{43,9661,131071,524287,882253})
private abbrev s1138 : State := (1048573,0,302231454903657293676544,{43,9661,131071,882253,1048573})
private abbrev s1139 : State := (524287,0,9444732965739290427392,{43,67,823,9661,131071,524287})
private abbrev s1140 : State := (5503,0,274877906944,{67,151,823,5503})
private abbrev s1141 : State := (8191,0,2251799813685248,{67,151,823,5503,8191})
private abbrev s1142 : State := (16381,0,4503599627370496,{67,151,823,5503,16381})
private abbrev s1143 : State := (20233,0,4503599627370496,{823,5503,8191,20233})
private abbrev s1144 : State := (34303,0,1152921504606846976,{151,823,5503,8191,34303})
private abbrev s1145 : State := (110281,0,4503599627370496,{151,5503,8191,110281})
private abbrev s1146 : State := (131071,0,590295810358705651712,{151,5503,8191,110281,131071})
private abbrev s1147 : State := (262111,0,18889465931478580854784,{151,5503,110281,131071,262111})
private abbrev s1148 : State := (524221,0,37778931862957161709568,{151,5503,110281,131071,524221})
private abbrev s1149 : State := (524287,0,9903520314283042199192993792,{151,5503,110281,131071,262111,524287})
private abbrev s1150 : State := (882247,0,151115727451828646838272,{151,5503,131071,262111,882247})
private abbrev s1151 : State := (4194271,0,4835703278458516698824704,{151,5503,262111,882247,4194271})
private abbrev s1152 : State := (6647623,0,1208925819614629174706176,{131071,262111,882247,6647623})
private abbrev s1153 : State := (3528991,0,604462909807314587353088,{151,5503,131071,262111,3528991})
private abbrev s1154 : State := (524287,0,309485009821345068724781056,{151,5503,8191,110281,131071,524287})
private abbrev s1155 : State := (882247,0,2475880078570760549798248448,{151,5503,8191,131071,524287,882247})
private abbrev s1156 : State := (1048447,0,316912650057057350374175801344,{151,5503,131071,524287,882247,1048447})
private abbrev s1157 : State := (1048573,0,633825300114114700748351602688,{151,5503,131071,882247,1048447,1048573})
private abbrev s1158 : State := (2096893,0,1267650600228229401496703205376,{151,5503,131071,882247,1048573,2096893})
private abbrev s1159 : State := (4194271,0,20282409603651670423947251286016,{151,5503,882247,1048447,1048573,4194271})
private abbrev s1160 : State := (6647623,0,5070602400912917605986812821504,{131071,882247,1048447,1048573,6647623})
private abbrev s1161 : State := (2096893,0,633825300114114700748351602688,{151,5503,131071,524287,882247,2096893})
private abbrev s1162 : State := (4194271,0,20282409603651670423947251286016,{151,5503,524287,882247,2096893,4194271})
private abbrev s1163 : State := (6647623,0,162259276829213363391578010288128,{524287,882247,2096893,4194271,6647623})
private abbrev s1164 : State := (1048573,0,4951760157141521099596496896,{151,5503,8191,131071,882247,1048573})
private abbrev s1165 : State := (1048447,0,39614081257132168796771975168,{151,5503,110281,131071,524287,1048447})
private abbrev s1166 : State := (1048573,0,79228162514264337593543950336,{151,5503,110281,131071,1048447,1048573})
private abbrev s1167 : State := (2096893,0,158456325028528675187087900672,{151,5503,110281,131071,1048573,2096893})
private abbrev s1168 : State := (3528991,0,5070602400912917605986812821504,{151,5503,131071,1048573,2096893,3528991})
private abbrev s1169 : State := (4194271,0,162259276829213363391578010288128,{151,5503,1048573,2096893,3528991,4194271})
private abbrev s1170 : State := (6647623,0,1298074214633706907132624082305024,{1048573,2096893,3528991,4194271,6647623})
private abbrev s1171 : State := (3528991,0,2535301200456458802993406410752,{151,5503,131071,1048447,1048573,3528991})
private abbrev s1172 : State := (2096893,0,79228162514264337593543950336,{151,5503,110281,131071,524287,2096893})
private abbrev s1173 : State := (1048573,0,618970019642690137449562112,{151,5503,8191,110281,131071,1048573})
private abbrev s1174 : State := (882247,0,4722366482869645213696,{151,5503,8191,131071,882247})
private abbrev s1175 : State := (262111,0,144115188075855872,{151,5503,110281,262111})
private abbrev s1176 : State := (524221,0,288230376151711744,{151,5503,110281,524221})
private abbrev s1177 : State := (524287,0,151115727451828646838272,{151,5503,110281,524221,524287})
private abbrev s1178 : State := (131071,0,295147905179352825856,{67,151,823,5503,8191,131071})
private abbrev s1179 : State := (262111,0,9444732965739290427392,{67,151,823,5503,131071,262111})
private abbrev s1180 : State := (441127,0,75557863725914323419136,{151,5503,131071,262111,441127})
private abbrev s1181 : State := (524221,0,151115727451828646838272,{151,5503,131071,441127,524221})
private abbrev s1182 : State := (524287,0,79228162514264337593543950336,{151,5503,131071,441127,524221,524287})
private abbrev s1183 : State := (882253,0,158456325028528675187087900672,{151,5503,131071,524221,524287,882253})
private abbrev s1184 : State := (524287,0,39614081257132168796771975168,{151,5503,131071,262111,441127,524287})
private abbrev s1185 : State := (524221,0,18889465931478580854784,{67,151,823,5503,131071,524221})
private abbrev s1186 : State := (8191,0,17592186044416,{43,67,151,823,8191})
private abbrev s1187 : State := (16381,0,35184372088832,{43,67,151,823,16381})
private abbrev s1188 : State := (2143,0,8589934592,{43,103,151,2143})
private abbrev s1189 : State := (4831,0,274877906944,{43,103,2143,4831})
private abbrev s1190 : State := (5503,0,35184372088832,{103,2143,4831,5503})
private abbrev s1191 : State := (8191,0,288230376151711744,{103,2143,4831,5503,8191})
private abbrev s1192 : State := (127,0,536870912,{13,19,43,67,127})
private abbrev s1193 : State := (151,0,4294967296,{13,43,67,127,151})
private abbrev s1194 : State := (1117,0,8589934592,{67,127,151,1117})
private abbrev s1195 : State := (103,0,8388608,{17,19,43,103})
private abbrev s1196 : State := (127,0,1073741824,{17,19,43,103,127})
private abbrev s1197 : State := (151,0,8589934592,{17,43,103,127,151})
private abbrev s1198 : State := (271,0,137438953472,{43,103,127,151,271})
private abbrev s1199 : State := (541,0,274877906944,{43,103,127,151,541})
private abbrev s1200 : State := (823,0,2199023255552,{43,127,151,541,823})
private abbrev s1201 : State := (151,0,67108864,{17,43,103,151})
private abbrev s1202 : State := (127,0,134217728,{13,17,19,43,127})
private abbrev s1203 : State := (67,0,1048576,{11,13,19,67})
private abbrev s1204 : State := (103,0,8388608,{11,19,67,103})
private abbrev s1205 : State := (127,0,1073741824,{11,19,67,103,127})
private abbrev s1206 : State := (103,0,2097152,{11,17,19,103})

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n879 : Good 2 s879 := by
  apply replay (s := s879) 607551104 48657308166 31 [3,5,7,13,29,37,43,59,73,36979] (prices [(2215903,1/2269084671),(299367391,1/19159513023)] (2/48657308165)) (2/48657308165) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n878 : Good 3 s878 := by
  apply replay (s := s878) 607551104 9727201260 31 [3,5,7,13,17,29,37,43,59,149,233] (prices [(2215903,1/2269084671)] (2/9727201259)) (2/9727201259) [s879] rfl
  · decide +kernel
  · exact addChild n879 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n877 : Good 4 s877 := by
  apply replay (s := s877) 536866808 20084222767 31 [3,5,7,13,17,37,43,59,73,233,761] (prices [(2215903,1/2269084671),(4746493,1/303775551)] (1/10042111383)) (1/10042111383) [s878] rfl
  · decide +kernel
  · exact addChild n878 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n880 : Good 4 s880 := by
  apply replay (s := s880) 536866808 5367285424 31 [3,5,7,23,29,37,43,59,233] (prices [(2215903,1/2269084671),(4746493,1/303775551)] (2/5367285423)) (2/5367285423) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n872 : Good 5 s872 := by
  apply replay (s := s872) 33554168 2864784871 31 [3,5,7,13,17,19,29,31,43,59,67,233,739] (prices [(33554167,1/536866671)] (1/1432392435)) (1/1432392435) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n875 : Good 5 s875 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n876 : Good 5 s876 := by
  apply replay (s := s876) 536866808 4294049525 31 [3,5,7,17,31,43,83,233] (prices [(4746493,1/303775551)] (1/2147024762)) (1/2147024762) [s877,s880] rfl
  · decide +kernel
  · exact addChild n877 (addChild n880 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n454 : Good 6 s454 := by
  apply replay (s := s454) 313532612462 3059751471813 61 [3,5,7,11,23,41,127,149,431,2351,6361,13367,179951] (prices [(262111,1/274843303935),(313532612461,1/313532612460)] (1/1529875735906)) (1/1529875735906) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n484 : Good 6 s484 := by
  exact enough (by decide +kernel)

private theorem n488 : Good 6 s488 := by
  exact enough (by decide +kernel)

private theorem n494 : Good 6 s494 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n495 : Good 6 s495 := by
  apply replay (s := s495) 18152947712 1367148066982 59 [3,5,7,13,17,19,23,31,41,97,127,223,337,431,449,1091,1511,2153,2351,3167,6361,13367,71719,80513,230081] (fun _ => (2/1367148066981)) (2/1367148066981) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n535 : Good 6 s535 := by
  exact enough (by decide +kernel)

private theorem n536 : Good 6 s536 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n537 : Good 6 s537 := by
  apply replay (s := s537) 5420391182 311138931805 57 [3,5,7,11,13,17,23,29,31,59,107,127,131,223,431,503,677,1511,2351,6361,13367,28627] (fun _ => (1/155569465902)) (1/155569465902) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n539 : Good 6 s539 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n540 : Good 6 s540 := by
  apply replay (s := s540) 5420391182 227981329335 57 [3,5,7,11,13,23,29,31,59,107,127,131,223,431,2351,6361,13367,28627,65437] (fun _ => (1/113990664667)) (1/113990664667) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n544 : Good 6 s544 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n545 : Good 6 s545 := by
  apply replay (s := s545) 5420391182 260547829612 57 [3,5,7,11,13,17,23,31,59,107,127,131,223,431,2351,6361,13367,28627,65437] (fun _ => (2/260547829611)) (2/260547829611) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n562 : Good 6 s562 := by
  exact enough (by decide +kernel)

private theorem n563 : Good 6 s563 := by
  exact enough (by decide +kernel)

private theorem n565 : Good 6 s565 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n582 : Good 6 s582 := by
  apply replay (s := s582) 3942102782 444426059584 56 [3,5,7,11,13,17,23,31,127,131,223,431,653,761,1999,2243,2351,6361,9241,13367,28627] (prices [(46137211,1/47244504063)] (2/444426059583)) (2/444426059583) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n843 : Good 6 s843 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n844 : Good 6 s844 := by
  apply replay (s := s844) 33554168 632588656 31 [3,5,7,13,17,31,101,233] (fun _ => (2/632588655)) (2/632588655) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n864 : Good 6 s864 := by
  apply replay (s := s864) 67108352 1189543651 31 [3,5,7,13,17,31,43,47,83,97,233,439] (prices [(9355231,1/149683695),(67108351,1/268433403)] (1/594771825)) (1/594771825) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n869 : Good 6 s869 := by
  exact enough (by decide +kernel)

private theorem n870 : Good 6 s870 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n871 : Good 6 s871 := by
  apply replay (s := s871) 33554168 913967957 31 [3,5,7,17,19,29,31,43,67,229,233,739] (fun _ => (1/456983978)) (1/456983978) [s872] rfl
  · decide +kernel
  · exact addChild n872 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n874 : Good 6 s874 := by
  apply replay (s := s874) 67108352 1651766971 31 [3,5,7,11,17,29,31,43,71,83,173,233,1447,8941] (prices [(4746493,1/303775551),(9355231,1/149683695)] (1/825883485)) (1/825883485) [s875,s876] rfl
  · decide +kernel
  · exact addChild n875 (addChild n876 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n881 : Good 6 s881 := by
  apply replay (s := s881) 16777184 559410891 31 [3,5,7,17,19,29,31,43,173,233,739] (prices [(131071,1/33554175)] (1/279705445)) (1/279705445) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n885 : Good 6 s885 := by
  apply replay (s := s885) 9492992 127999779 31 [3,5,7,29,31,43,83,233,439,1447] (prices [(524287,1/8388591),(4194271,1/16777083)] (1/63999889)) (1/63999889) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n889 : Good 6 s889 := by
  apply replay (s := s889) 9355232 506159911 31 [3,5,7,11,17,29,31,83,173,233,1447] (prices [(524287,1/8388591),(4194271,1/16777083),(9355231,1/149683695)] (1/253079955)) (1/253079955) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n906 : Good 6 s906 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n424 : Good 7 s424 := by
  apply replay (s := s424) 94488534272 1193395423951 61 [3,5,7,17,23,37,97,127,223,347,431,2351,6361,13367,179951] (prices [(94488534271,1/377954137083)] (1/596697711975)) (1/596697711975) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n437 : Good 7 s437 := by
  exact enough (by decide +kernel)

private theorem n438 : Good 7 s438 := by
  exact enough (by decide +kernel)

private theorem n439 : Good 7 s439 := by
  exact enough (by decide +kernel)

private theorem n440 : Good 7 s440 := by
  exact enough (by decide +kernel)

private theorem n442 : Good 7 s442 := by
  exact enough (by decide +kernel)

private theorem n443 : Good 7 s443 := by
  exact enough (by decide +kernel)

private theorem n444 : Good 7 s444 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n446 : Good 7 s446 := by
  apply replay (s := s446) 1527375729960 1527375729959 61 [3,5,7,13,17,23,31,37,53,79,127,149,223,257,431,653,2243,2351,6361,13367,179951] (fun _ => (1/763687864979)) (1/763687864979) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n450 : Good 7 s450 := by
  exact enough (by decide +kernel)

private theorem n451 : Good 7 s451 := by
  exact enough (by decide +kernel)

private theorem n452 : Good 7 s452 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n453 : Good 7 s453 := by
  apply replay (s := s453) 313532612462 2793836484314 61 [3,5,7,11,17,19,23,31,41,47,53,79,97,127,131,137,149,163,223,383,431,491,1091,1511,2351,6361,7949,13367,28627,179951] (prices [(262111,1/274843303935)] (2/2793836484313)) (2/2793836484313) [s454] rfl
  · decide +kernel
  · exact addChild n454 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n456 : Good 7 s456 := by
  apply replay (s := s456) 18152947712 531523077151 59 [3,5,7,23,31,53,79,97,127,223,431,449,1091,1511,2153,2351,6361,13367] (fun _ => (1/265761538575)) (1/265761538575) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n458 : Good 7 s458 := by
  apply replay (s := s458) 4898908382 306639466233 57 [3,5,7,13,23,29,31,53,97,101,127,223,257,383,431,1511,2351,6361,13367] (prices [(4898908381,1/78382534095)] (1/153319733116)) (1/153319733116) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n462 : Good 7 s462 := by
  apply replay (s := s462) 18152947712 597952876041 59 [3,5,7,13,17,23,31,41,53,79,97,127,223,431,449,1091,2153,2351,6361,13367] (fun _ => (1/298976438020)) (1/298976438020) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n464 : Good 7 s464 := by
  apply replay (s := s464) 4898908382 350441013848 57 [3,5,7,13,17,23,31,53,97,101,127,223,257,383,431,2351,6361,13367] (prices [(4898908381,1/78382534095)] (2/350441013847)) (2/350441013847) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n474 : Good 7 s474 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n475 : Good 7 s475 := by
  apply replay (s := s475) 4898908382 312082482864 57 [3,5,7,13,17,23,29,31,43,101,107,127,131,223,383,431,1511,2351,6361,13367,28627] (prices [(11,271912185533/6268223064045669827895),(4898908381,1/78382534095)] (2/312082482863)) (2/312082482863) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n482 : Good 7 s482 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n483 : Good 7 s483 := by
  apply replay (s := s483) 4537665632 199053282439 57 [3,5,7,13,17,19,23,29,31,43,127,131,223,431,653,2243,2351,6361,13367,28627,80513] (prices [(541,1/9076473855)] (1/99526641219)) (1/99526641219) [s484] rfl
  · decide +kernel
  · exact addChild n484 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n485 : Good 7 s485 := by
  apply replay (s := s485) 4537665632 149416010840 57 [3,5,7,13,17,23,29,31,43,127,223,257,431,2351,6361,13367] (fun _ => (2/149416010839)) (2/149416010839) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n487 : Good 7 s487 := by
  apply replay (s := s487) 4537665632 223933458104 57 [3,5,7,11,13,17,19,23,31,43,127,131,223,431,653,2243,2351,6361,9241,13367,28627,71719] (prices [(541,1/9076473855)] (2/223933458103)) (2/223933458103) [s488] rfl
  · decide +kernel
  · exact addChild n488 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n489 : Good 7 s489 := by
  apply replay (s := s489) 4537665632 170760184046 57 [3,5,7,13,17,23,31,43,127,223,257,431,2351,6361,13367] (fun _ => (2/170760184045)) (2/170760184045) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n493 : Good 7 s493 := by
  apply replay (s := s493) 18152947712 511347905827 59 [3,5,7,13,17,19,23,29,31,43,61,97,127,223,337,409,431,449,1511,2153,2351,3023,6361,9241,13367,71719,80513,230081] (fun _ => (1/255673952913)) (1/255673952913) [s494,s495] rfl
  · decide +kernel
  · exact addChild n494 (addChild n495 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n496 : Good 7 s496 := by
  apply replay (s := s496) 4537665632 163086337222 57 [3,5,7,13,17,23,29,31,37,43,97,127,137,223,257,277,337,431,2351,6361,13367,17729] (fun _ => (2/163086337221)) (2/163086337221) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n503 : Good 7 s503 := by
  apply replay (s := s503) 3942102782 67504739208 56 [3,5,7,13,17,23,29,31,43,127,131,223,431,1987,2243,2351,2767,6361,9241,13367] (prices [(541,62967073577/153156967480858677705)] (2/67504739207)) (2/67504739207) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n534 : Good 7 s534 := by
  apply replay (s := s534) 5420391182 143747711484 57 [3,5,7,13,17,23,29,31,59,127,131,223,277,431,677,1103,2351,6361,9241,13367,28627] (prices [(73,102336308861/2976397178106802854213)] (2/143747711483)) (2/143747711483) [s535,s536,s537] rfl
  · decide +kernel
  · exact addChild n535 (addChild n536 (addChild n537 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n538 : Good 7 s538 := by
  apply replay (s := s538) 5420391182 118339738425 57 [3,5,7,13,17,23,29,31,59,127,131,223,277,431,2351,6361,13367,65437] (fun _ => (1/59169869212)) (1/59169869212) [s539,s540] rfl
  · decide +kernel
  · exact addChild n539 (addChild n540 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n541 : Good 7 s541 := by
  apply replay (s := s541) 2449165184 94490563401 56 [3,5,7,13,23,29,31,59,127,223,431,449,677,2351,6361,13367] (fun _ => (1/47245281700)) (1/47245281700) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n543 : Good 7 s543 := by
  apply replay (s := s543) 5420391182 133131680988 57 [3,5,7,11,13,17,23,29,31,59,71,127,131,223,277,431,2351,6361,9241,13367,65437] (fun _ => (2/133131680987)) (2/133131680987) [s544,s545] rfl
  · decide +kernel
  · exact addChild n544 (addChild n545 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n546 : Good 7 s546 := by
  apply replay (s := s546) 2449165184 107988826904 56 [3,5,7,13,17,23,31,59,127,223,431,449,677,2351,6361,9241,13367] (fun _ => (2/107988826903)) (2/107988826903) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n548 : Good 7 s548 := by
  apply replay (s := s548) 2449165184 88524650210 56 [3,5,7,13,17,23,31,59,127,223,431,449,2351,6361,13367,65437] (fun _ => (2/88524650209)) (2/88524650209) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n561 : Good 7 s561 := by
  apply replay (s := s561) 2269117952 194535782506 56 [3,5,7,11,13,23,29,31,53,59,97,101,127,131,223,431,503,677,2351,6361,13367,28627] (fun _ => (2/194535782505)) (2/194535782505) [s562,s563] rfl
  · decide +kernel
  · exact addChild n562 (addChild n563 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n564 : Good 7 s564 := by
  apply replay (s := s564) 2269117952 216149624552 56 [3,5,7,11,13,17,23,31,53,59,97,101,127,131,223,431,503,677,2351,6361,9241,13367,28627] (fun _ => (2/216149624551)) (2/216149624551) [s565] rfl
  · decide +kernel
  · exact addChild n565 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n566 : Good 7 s566 := by
  apply replay (s := s566) 2269117952 175587380164 56 [3,5,7,11,13,17,23,31,53,59,97,101,127,131,223,431,2351,6361,13367,28627,65437] (fun _ => (2/175587380163)) (2/175587380163) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n568 : Good 7 s568 := by
  apply replay (s := s568) 2147483648 133891554950 56 [3,5,7,11,13,17,19,23,29,31,43,59,97,101,127,131,149,173,223,337,431,2351,2699,6361,9241,13367] (prices [(4431871,1/1134558975)] (2/133891554949)) (2/133891554949) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n572 : Good 7 s572 := by
  apply replay (s := s572) 2147483648 30706532518 56 [3,5,7,11,13,23,29,31,127,223,431,761,2351,6361,9241,13367] (prices [(4431871,1/1134558975)] (2/30706532517)) (2/30706532517) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n581 : Good 7 s581 := by
  apply replay (s := s581) 3942102782 116388879695 56 [3,5,7,11,13,17,23,31,127,131,223,431,761,1999,2351,6361,9241,13367] (prices [(46137211,1/47244504063)] (1/58194439847)) (1/58194439847) [s582] rfl
  · decide +kernel
  · exact addChild n582 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n584 : Good 7 s584 := by
  apply replay (s := s584) 2449165184 90351275016 56 [3,5,7,11,13,17,23,31,127,223,431,449,761,1999,2351,6361,9241,13367] (fun _ => (2/90351275015)) (2/90351275015) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n587 : Good 7 s587 := by
  apply replay (s := s587) 985525694 10112222101 31 [3,5,11,13,23,29,71,2383] (prices [(4431871,1/1134558975)] (1/5056111050)) (1/5056111050) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n591 : Good 7 s591 := by
  apply replay (s := s591) 985525694 14978676391 31 [3,5,11,13,29,71,2383,5059,8941] (fun _ => (1/7489338195)) (1/7489338195) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n596 : Good 7 s596 := by
  apply replay (s := s596) 2147477504 72262665867 31 [3,5,7,13,23,29,59,131] (fun _ => (1/36131332933)) (1/36131332933) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n629 : Good 7 s629 := by
  apply replay (s := s629) 141819872 1745400773 31 [3,5,7,17,19,29,43,233] (prices [(290047,1/74252031),(33554167,1/536866671)] (1/872700386)) (1/872700386) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n753 : Good 7 s753 := by
  apply replay (s := s753) 299367392 4498798496 31 [3,5,7,17,19,233,661,1483] (prices [(127,1/2130706431)] (2/4498798495)) (2/4498798495) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n777 : Good 7 s777 := by
  apply replay (s := s777) 33548288 324168089 31 [3,5,7,19,31,41,47,83,233,397] (prices [(4194271,1/16777083),(4431871,1/70909935),(9355231,1/149683695)] (1/162084044)) (1/162084044) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n795 : Good 7 s795 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n796 : Good 7 s796 := by
  apply replay (s := s796) 1073733344 71572253546 31 [3,5,13,17,23,59,71,20897] (prices [(292351,1/19159515135)] (2/71572253545)) (2/71572253545) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n842 : Good 7 s842 := by
  apply replay (s := s842) 33554168 429946650 31 [3,5,7,11,13,31,47,101,229,233,937] (fun _ => (2/429946649)) (2/429946649) [s843,s844] rfl
  · decide +kernel
  · exact addChild n843 (addChild n844 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n845 : Good 7 s845 := by
  apply replay (s := s845) 4746494 331198816 31 [3,5,7,11,13,31,47,71,101,173,233,937] (prices [(131071,1/33554175)] (2/331198815)) (2/331198815) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n859 : Good 7 s859 := by
  exact enough (by decide +kernel)

private theorem n860 : Good 7 s860 := by
  exact enough (by decide +kernel)

private theorem n861 : Good 7 s861 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n863 : Good 7 s863 := by
  apply replay (s := s863) 67108352 824272942 31 [3,5,7,11,13,17,29,31,47,71,83,97,233,439,1447] (prices [(9355231,1/149683695)] (2/824272941)) (2/824272941) [s864] rfl
  · decide +kernel
  · exact addChild n864 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n868 : Good 7 s868 := by
  apply replay (s := s868) 16777184 386959593 31 [3,5,7,17,29,31,43,47,233,739,1447] (prices [(4194271,1/16777083)] (1/193479796)) (1/193479796) [s869,s870,s871] rfl
  · decide +kernel
  · exact addChild n869 (addChild n870 (addChild n871 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n873 : Good 7 s873 := by
  apply replay (s := s873) 16777184 305090715 31 [3,5,7,17,29,31,43,47,71,173,233,739,1447] (prices [(131071,1/33554175)] (1/152545357)) (1/152545357) [s874,s881] rfl
  · decide +kernel
  · exact addChild n874 (addChild n881 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n882 : Good 7 s882 := by
  apply replay (s := s882) 9355232 170286456 31 [3,5,7,29,31,43,71,83,233,1447] (prices [(131071,1/33554175),(524287,1/8388591)] (2/170286455)) (2/170286455) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n884 : Good 7 s884 := by
  apply replay (s := s884) 9492992 95730109 31 [3,5,7,11,29,31,43,83,233,1447] (prices [(524287,1/8388591),(4194271,1/16777083)] (1/47865054)) (1/47865054) [s885] rfl
  · decide +kernel
  · exact addChild n885 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n888 : Good 7 s888 := by
  apply replay (s := s888) 9355232 116288786 31 [3,5,7,11,17,29,31,47,173,233,1447] (prices [(524287,1/8388591),(4194271,1/16777083)] (2/116288785)) (2/116288785) [s889] rfl
  · decide +kernel
  · exact addChild n889 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n905 : Good 7 s905 := by
  apply replay (s := s905) 9355232 931264393 31 [3,5,7,13,17,29,31,47,67,173,233,739,937,1447] (prices [(4746493,1/303775551)] (1/465632196)) (1/465632196) [s906] rfl
  · decide +kernel
  · exact addChild n906 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n907 : Good 7 s907 := by
  apply replay (s := s907) 9355232 247571882 31 [3,5,7,13,29,31,83,233,937,1447] (fun _ => (2/247571881)) (2/247571881) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1080 : Good 7 s1080 := by
  exact enough (by decide +kernel)

private theorem n381 : Good 8 s381 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n423 : Good 8 s423 := by
  apply replay (s := s423) 94488534272 1002220479115 61 [3,5,7,11,13,17,23,29,31,37,43,79,97,127,223,257,337,431,479,1987,2351,2767,6361,13367,71719,179951] (fun _ => (1/501110239557)) (1/501110239557) [s424] rfl
  · decide +kernel
  · exact addChild n424 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n425 : Good 8 s425 := by
  apply replay (s := s425) 5021287172 572485822114 57 [3,5,7,11,13,17,23,31,53,79,127,131,223,431,2351,6361,13367,28627] (prices [(262111,1/274843303935)] (2/572485822113)) (2/572485822113) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n429 : Good 8 s429 := by
  exact enough (by decide +kernel)

private theorem n430 : Good 8 s430 := by
  exact enough (by decide +kernel)

private theorem n431 : Good 8 s431 := by
  exact enough (by decide +kernel)

private theorem n432 : Good 8 s432 := by
  exact enough (by decide +kernel)

private theorem n433 : Good 8 s433 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n434 : Good 8 s434 := by
  apply replay (s := s434) 18152947712 2515299381150 59 [3,5,7,11,13,17,19,23,31,41,47,53,71,97,127,131,137,149,163,223,431,1091,2351,3571,6361,13291,13367,18041,28627] (prices [(262111,1/274843303935)] (2/2515299381149)) (2/2515299381149) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n436 : Good 8 s436 := by
  apply replay (s := s436) 18152947712 1277879585332 59 [3,5,7,11,13,17,23,29,31,53,61,79,127,131,223,431,1511,2351,6361,8221,13367,28627,40357] (prices [(262111,1/274843303935),(1971051391,1/126147289023)] (2/1277879585331)) (2/1277879585331) [s437,s438,s439,s440] rfl
  · decide +kernel
  · exact addChild n437 (addChild n438 (addChild n439 (addChild n440 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n441 : Good 8 s441 := by
  apply replay (s := s441) 18152947712 1437553348264 59 [3,5,7,11,13,17,23,29,31,37,53,61,79,127,131,223,431,2351,6361,8221,9241,13367,28627,40357] (prices [(262111,1/274843303935),(1971051391,1/126147289023)] (2/1437553348263)) (2/1437553348263) [s442,s443,s444] rfl
  · decide +kernel
  · exact addChild n442 (addChild n443 (addChild n444 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n445 : Good 8 s445 := by
  apply replay (s := s445) 4537665632 164410981082 57 [3,5,7,11,13,17,23,31,53,127,131,223,431,653,2243,2351,6361,13367,28627] (prices [(541,1/9076473855)] (2/164410981081)) (2/164410981081) [s446] rfl
  · decide +kernel
  · exact addChild n446 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n447 : Good 8 s447 := by
  apply replay (s := s447) 4537665632 126542534077 57 [3,5,7,13,17,23,31,53,127,223,257,431,2351,6361,13367] (fun _ => (1/63271267038)) (1/63271267038) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n449 : Good 8 s449 := by
  apply replay (s := s449) 18152947712 685081569970 59 [3,5,7,11,13,17,19,23,29,31,53,61,79,97,127,131,137,163,223,277,431,1511,2351,3023,6361,7949,9241,13367,28627,161411] (prices [(73,41283217501/11933078576698825067430),(262111,1/274843303935)] (2/685081569969)) (2/685081569969) [s450,s451,s452,s453] rfl
  · decide +kernel
  · exact addChild n450 (addChild n451 (addChild n452 (addChild n453 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n455 : Good 8 s455 := by
  apply replay (s := s455) 18152947712 306882830245 59 [3,5,7,13,17,23,29,31,53,61,79,97,127,223,431,449,1511,2351,3023,6361,13367] (fun _ => (1/153441415122)) (1/153441415122) [s456] rfl
  · decide +kernel
  · exact addChild n456 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n457 : Good 8 s457 := by
  apply replay (s := s457) 4898908382 125680375972 57 [3,5,7,13,17,19,23,29,31,53,97,127,137,223,257,277,431,2351,6361,13367] (fun _ => (2/125680375971)) (2/125680375971) [s458] rfl
  · decide +kernel
  · exact addChild n458 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n459 : Good 8 s459 := by
  apply replay (s := s459) 4898908382 119574962714 57 [3,5,7,13,23,29,31,53,97,101,127,131,223,383,431,2351,3023,6361,13367] (prices [(541,1/9076473855)] (2/119574962713)) (2/119574962713) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n461 : Good 8 s461 := by
  apply replay (s := s461) 18152947712 345239655234 59 [3,5,7,11,13,17,23,31,37,53,61,79,97,127,223,431,449,2153,2351,3023,6361,9241,13367] (fun _ => (2/345239655233)) (2/345239655233) [s462] rfl
  · decide +kernel
  · exact addChild n462 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n463 : Good 8 s463 := by
  apply replay (s := s463) 4898908382 141389831110 57 [3,5,7,11,13,17,19,23,31,53,71,97,127,137,223,257,277,431,2351,6361,13367] (fun _ => (2/141389831109)) (2/141389831109) [s464] rfl
  · decide +kernel
  · exact addChild n464 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n465 : Good 8 s465 := by
  apply replay (s := s465) 4898908382 134521297301 57 [3,5,7,13,17,23,31,53,97,101,127,131,223,383,431,2351,3023,6361,13367] (prices [(541,1/9076473855)] (1/67260648650)) (1/67260648650) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n469 : Good 8 s469 := by
  exact enough (by decide +kernel)

private theorem n470 : Good 8 s470 := by
  exact enough (by decide +kernel)

private theorem n471 : Good 8 s471 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n473 : Good 8 s473 := by
  apply replay (s := s473) 4898908382 135420473105 57 [3,5,7,13,17,19,23,29,31,37,43,107,127,131,223,277,431,1987,2351,2767,6361,9241,13367,37831] (prices [(11,47625087887/1359970167289237003080)] (1/67710236552)) (1/67710236552) [s474,s475] rfl
  · decide +kernel
  · exact addChild n474 (addChild n475 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n476 : Good 8 s476 := by
  apply replay (s := s476) 2449165184 89822530331 56 [3,5,7,17,23,29,31,43,107,127,223,431,449,1987,2351,2767,6361,13367] (prices [(11,993044660/36081977502890430189)] (1/44911265165)) (1/44911265165) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n478 : Good 8 s478 := by
  apply replay (s := s478) 2449165184 102653969395 56 [3,5,7,17,23,31,43,107,127,223,307,431,449,1987,2351,2767,6361,9241,13367] (prices [(11,10413945344/343636706055141659835)] (1/51326984697)) (1/51326984697) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n481 : Good 8 s481 := by
  apply replay (s := s481) 4537665632 87985000998 57 [3,5,7,13,17,19,23,29,31,43,127,131,223,431,2351,6361,13367] (prices [(541,1/9076473855)] (2/87985000997)) (2/87985000997) [s482,s483,s485] rfl
  · decide +kernel
  · exact addChild n482 (addChild n483 (addChild n485 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n486 : Good 8 s486 := by
  apply replay (s := s486) 4537665632 98982836054 57 [3,5,7,11,13,17,19,23,31,43,127,131,223,307,431,2351,6361,9241,13367] (prices [(541,1/9076473855)] (2/98982836053)) (2/98982836053) [s487,s489] rfl
  · decide +kernel
  · exact addChild n487 (addChild n489 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n490 : Good 8 s490 := by
  apply replay (s := s490) 3942102782 60004754801 56 [3,5,7,13,17,23,31,43,127,131,223,431,2243,2351,6361,13367] (prices [(541,5546708917/13614075674626876200)] (1/30002377400)) (1/30002377400) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n492 : Good 8 s492 := by
  apply replay (s := s492) 4537665632 302233446013 57 [3,5,7,13,17,19,23,29,31,97,127,131,137,163,223,277,431,1511,2351,2699,3023,6361,9241,13367,28627,37831] (prices [(11,21542643630167204921/76524806201754936272057607690),(541,1/9076473855)] (1/151116723006)) (1/151116723006) [s493,s496] rfl
  · decide +kernel
  · exact addChild n493 (addChild n496 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n497 : Good 8 s497 := by
  apply replay (s := s497) 2449165184 72245983854 56 [3,5,7,13,17,23,29,31,127,223,431,449,2351,6361,13367] (prices [(11,28585285730067112664/109755091360466396630103972285),(541,1/9076473855)] (2/72245983853)) (2/72245983853) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n499 : Good 8 s499 := by
  apply replay (s := s499) 2449165184 243829608785 56 [3,5,7,11,13,17,23,31,97,127,223,307,431,449,2351,3023,6361,9241,13367] (prices [(11,51845608145309771711/185211271002460243941170067240),(541,1/9076473855)] (1/121914804392)) (1/121914804392) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n502 : Good 8 s502 := by
  apply replay (s := s502) 3942102782 48897545905 56 [3,5,7,13,17,19,23,29,31,43,127,131,223,431,1987,2351,2767,6361,9241,13367] (prices [(541,2464437793/6163353151109113320)] (1/24448772952)) (1/24448772952) [s503] rfl
  · decide +kernel
  · exact addChild n503 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n525 : Good 8 s525 := by
  apply replay (s := s525) 985525664 39304122358 31 [3,5,7,13,29,61,71,131,8941] (prices [(1048573,1/1073738751)] (2/39304122357)) (2/39304122357) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n532 : Good 8 s532 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n533 : Good 8 s533 := by
  apply replay (s := s533) 2449165184 51367020950 56 [3,5,7,13,23,29,31,59,127,131,223,431,677,1103,2351,6361,13367] (prices [(73,45946629769/139214673647417414910)] (2/51367020949)) (2/51367020949) [s534,s538,s541] rfl
  · decide +kernel
  · exact addChild n534 (addChild n538 (addChild n541 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n542 : Good 8 s542 := by
  apply replay (s := s542) 2449165184 57787799701 56 [3,5,7,13,23,29,31,59,127,131,223,431,677,1103,2351,6361,9241,13367] (prices [(73,436395071/1305135332522861025)] (1/28893899850)) (1/28893899850) [s543,s546] rfl
  · decide +kernel
  · exact addChild n543 (addChild n546 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n547 : Good 8 s547 := by
  apply replay (s := s547) 2449165184 49771518074 56 [3,5,7,13,17,23,29,31,59,127,131,223,431,2351,6361,13367,65437] (prices [(73,44351126893/134890548789049898070)] (2/49771518073)) (2/49771518073) [s548] rfl
  · decide +kernel
  · exact addChild n548 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n550 : Good 8 s550 := by
  apply replay (s := s550) 2147483648 317346402984 56 [3,5,7,11,13,17,23,31,127,131,223,431,761,2351,6361,9241,13367,28627] (prices [(4431871,1/1134558975)] (2/317346402983)) (2/317346402983) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n552 : Good 8 s552 := by
  apply replay (s := s552) 2147483648 20682923957 56 [3,5,7,13,23,29,31,127,223,431,761,2351,6361,9241,13367] (prices [(73,9116879387/12663974303747224998),(4431871,1/1134558975)] (1/10341461978)) (1/10341461978) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n560 : Good 8 s560 := by
  apply replay (s := s560) 2269117952 64564028506 56 [3,5,7,11,13,23,29,31,59,71,127,131,223,431,677,2351,6361,13367] (fun _ => (2/64564028505)) (2/64564028505) [s561,s564,s566] rfl
  · decide +kernel
  · exact addChild n561 (addChild n564 (addChild n566 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n567 : Good 8 s567 := by
  apply replay (s := s567) 2147483648 28373786166 56 [3,5,7,11,13,19,23,29,31,43,59,127,149,223,431,2351,2699,6361,13367] (prices [(4431871,1/1134558975)] (2/28373786165)) (2/28373786165) [s568] rfl
  · decide +kernel
  · exact addChild n568 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n569 : Good 8 s569 := by
  apply replay (s := s569) 2147483648 31526402590 56 [3,5,7,11,13,19,23,29,31,43,59,127,149,223,307,431,2351,2699,6361,9241,13367] (prices [(4431871,1/1134558975)] (2/31526402589)) (2/31526402589) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n571 : Good 8 s571 := by
  apply replay (s := s571) 2147483648 21490183796 56 [3,5,7,11,13,23,29,31,127,223,431,761,2351,6361,13367] (prices [(4431871,1/1134558975)] (2/21490183795)) (2/21490183795) [s572] rfl
  · decide +kernel
  · exact addChild n572 emptyChildren

private theorem n578 : Good 8 s578 := by
  exact enough (by decide +kernel)

private theorem n579 : Good 8 s579 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n580 : Good 8 s580 := by
  apply replay (s := s580) 2147483648 43245287923 56 [3,7,11,13,23,31,71,127,131,223,431,761,2351,6361,13367] (prices [(1971051391,1/1971051390)] (1/21622643961)) (1/21622643961) [s581] rfl
  · decide +kernel
  · exact addChild n581 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n583 : Good 8 s583 := by
  apply replay (s := s583) 2449165184 52877792305 56 [3,5,7,11,13,23,31,127,131,223,277,431,761,2351,6361,9241,13367] (fun _ => (1/26438896152)) (1/26438896152) [s584] rfl
  · decide +kernel
  · exact addChild n584 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n586 : Good 8 s586 := by
  apply replay (s := s586) 985525694 7819752400 31 [3,5,11,23,29,71,79,233] (prices [(4431871,1/1134558975)] (2/7819752399)) (2/7819752399) [s587] rfl
  · decide +kernel
  · exact addChild n587 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n590 : Good 8 s590 := by
  apply replay (s := s590) 985525694 10443577692 31 [3,5,7,13,29,71,233,5059,5197,8941] (fun _ => (2/10443577691)) (2/10443577691) [s591] rfl
  · decide +kernel
  · exact addChild n591 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n595 : Good 8 s595 := by
  apply replay (s := s595) 2147477504 18812276060 31 [3,5,7,13,29,59,71,233] (fun _ => (2/18812276059)) (2/18812276059) [s596] rfl
  · decide +kernel
  · exact addChild n596 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n628 : Good 8 s628 := by
  apply replay (s := s628) 141819872 1334731663 31 [3,5,7,17,19,29,43,79,233] (prices [(290047,1/74252031),(33554167,1/536866671)] (1/667365831)) (1/667365831) [s629] rfl
  · decide +kernel
  · exact addChild n629 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n630 : Good 8 s630 := by
  apply replay (s := s630) 42346862 1077515434 31 [3,5,7,11,17,19,29,43,233] (prices [(4431871,1/70909935),(33554167,1/536866671)] (2/1077515433)) (2/1077515433) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n752 : Good 8 s752 := by
  apply replay (s := s752) 299367392 3270207430 31 [3,5,7,11,17,19,31,83,233,397,661,1483] (fun _ => (2/3270207429)) (2/3270207429) [s753] rfl
  · decide +kernel
  · exact addChild n753 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n755 : Good 8 s755 := by
  apply replay (s := s755) 66572384 1295424200 31 [3,5,7,19,31,83,233] (prices [(9355231,1/149683695)] (2/1295424199)) (2/1295424199) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n776 : Good 8 s776 := by
  apply replay (s := s776) 33548288 261095666 31 [3,5,7,19,31,41,47,83,233,1381] (prices [(4194271,1/16777083),(4431871,1/70909935)] (2/261095665)) (2/261095665) [s777] rfl
  · decide +kernel
  · exact addChild n777 emptyChildren

private theorem n790 : Good 8 s790 := by
  exact enough (by decide +kernel)

private theorem n791 : Good 8 s791 := by
  exact enough (by decide +kernel)

private theorem n792 : Good 8 s792 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n794 : Good 8 s794 := by
  apply replay (s := s794) 1073733344 15337674379 31 [3,5,7,13,17,31,59,67,71,233,397,739,839,1483] (fun _ => (1/7668837189)) (1/7668837189) [s795,s796] rfl
  · decide +kernel
  · exact addChild n795 (addChild n796 emptyChildren)

private theorem n823 : Good 8 s823 := by
  exact enough (by decide +kernel)

private theorem n827 : Good 8 s827 := by
  exact enough (by decide +kernel)

private theorem n828 : Good 8 s828 := by
  exact enough (by decide +kernel)

private theorem n829 : Good 8 s829 := by
  exact enough (by decide +kernel)

private theorem n831 : Good 8 s831 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n832 : Good 8 s832 := by
  apply replay (s := s832) 67108352 1505046610 31 [3,5,7,31,67,233,739] (prices [(4746493,1/303775551),(67108351,1/268433403)] (2/1505046609)) (2/1505046609) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n841 : Good 8 s841 := by
  apply replay (s := s841) 4746494 120679969 31 [3,5,7,11,31,47,71,101,233,937] (prices [(131071,1/33554175)] (1/60339984)) (1/60339984) [s842,s845] rfl
  · decide +kernel
  · exact addChild n842 (addChild n845 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n846 : Good 8 s846 := by
  apply replay (s := s846) 4194272 77760767 31 [3,5,7,11,31,47,101,233,937] (prices [(18541,1/4746495),(4194271,1/16777083)] (1/38880383)) (1/38880383) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n848 : Good 8 s848 := by
  apply replay (s := s848) 4194272 210551959 31 [3,5,7,11,13,29,31,47,101,233,937] (prices [(2373247,1/2373246),(4194271,1/16777083)] (1/105275979)) (1/105275979) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n856 : Good 8 s856 := by
  exact enough (by decide +kernel)

private theorem n857 : Good 8 s857 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n858 : Good 8 s858 := by
  apply replay (s := s858) 33554168 5371500902 31 [3,5,7,11,13,17,29,31,37,43,47,67,97,229,233,739,1447] (prices [(18541,1/75943935),(1048573,1/1073738751)] (2/5371500901)) (2/5371500901) [s859,s860,s861] rfl
  · decide +kernel
  · exact addChild n859 (addChild n860 (addChild n861 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n862 : Good 8 s862 := by
  apply replay (s := s862) 9492992 259962281 31 [3,5,7,11,13,29,31,71,83,233,1447] (prices [(18541,1/75943935),(131071,1/33554175)] (1/129981140)) (1/129981140) [s863] rfl
  · decide +kernel
  · exact addChild n863 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n865 : Good 8 s865 := by
  apply replay (s := s865) 9492992 257367685 31 [3,5,7,11,13,17,29,31,71,233,439,739,1447] (prices [(131071,1/33554175)] (1/128683842)) (1/128683842) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n867 : Good 8 s867 := by
  apply replay (s := s867) 9355232 117030810 31 [3,5,7,17,29,31,41,43,47,71,233,1447] (prices [(131071,1/33554175),(524287,1/8388591)] (2/117030809)) (2/117030809) [s868,s873,s882] rfl
  · decide +kernel
  · exact addChild n868 (addChild n873 (addChild n882 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n883 : Good 8 s883 := by
  apply replay (s := s883) 9355232 76229188 31 [3,5,7,17,29,31,43,47,233,1447] (prices [(18541,1/4746495),(524287,1/8388591),(4194271,1/16777083)] (2/76229187)) (2/76229187) [s884] rfl
  · decide +kernel
  · exact addChild n884 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n887 : Good 8 s887 := by
  apply replay (s := s887) 4746494 72117161 31 [3,5,7,11,29,31,47,233,1447] (prices [(292351,1/4677615),(524287,1/8388591),(4194271,1/16777083)] (1/36058580)) (1/36058580) [s888] rfl
  · decide +kernel
  · exact addChild n888 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n890 : Good 8 s890 := by
  apply replay (s := s890) 4746494 68682313 31 [3,5,7,11,29,31,47,71,173,233,1447] (prices [(131071,1/33554175),(292351,1/4677615),(524287,1/8388591)] (1/34341156)) (1/34341156) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n904 : Good 8 s904 := by
  apply replay (s := s904) 9355232 140978320 31 [3,5,7,13,17,29,31,41,47,233,937,1447] (fun _ => (2/140978319)) (2/140978319) [s905,s907] rfl
  · decide +kernel
  · exact addChild n905 (addChild n907 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n969 : Good 8 s969 := by
  apply replay (s := s969) 2885156864 236163696544 56 [3,5,7,17,23,29,31,43,109,127,223,431,2351,6361,9241,13367,25097] (prices [(19,21206234176/116827540732677824235),(4194271,1/68718936063),(69703693,1/4461036351)] (2/236163696543)) (2/236163696543) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1059 : Good 8 s1059 := by
  apply replay (s := s1059) 2147483648 186632430731 56 [3,5,7,11,17,19,23,29,31,37,41,61,101,127,137,149,223,431,2351,6361,9241,13367,25097] (fun _ => (1/93316215365)) (1/93316215365) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1072 : Good 8 s1072 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1079 : Good 8 s1079 := by
  apply replay (s := s1079) 33548288 2552629518 31 [3,5,7,13,31,37,233,251,1051,1381,7247] (prices [(1048573,1/1073738751)] (2/2552629517)) (2/2552629517) [s1080] rfl
  · decide +kernel
  · exact addChild n1080 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1081 : Good 8 s1081 := by
  apply replay (s := s1081) 33548288 1223357571 31 [3,5,7,13,31,61,233,397,1051,1483] (fun _ => (1/611678785)) (1/611678785) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1170 : Good 8 s1170 := by
  apply replay (s := s1170) 6647624 172354266 31 [3,5,7,13,29,31,47,233] (prices [(3528991,1/14115963),(4194271,1/16777083)] (2/172354265)) (2/172354265) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n38 : Good 9 s38 := by
  apply replay (s := s38) 4194272 925153433 31 [3,5,7,13,31,41,47,137,163,223,233,761,937,5197] (prices [(4194271,1/16777083)] (1/462576716)) (1/462576716) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n204 : Good 9 s204 := by
  apply replay (s := s204) 33554168 888109571 31 [3,5,7,13,17,31,47,233,379] (prices [(9343,1/153075711)] (1/444054785)) (1/444054785) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n380 : Good 9 s380 := by
  apply replay (s := s380) 33554168 3646025357 31 [3,5,7,13,23,31,229,233,839] (prices [(1048573,1/1073738751)] (1/1823012678)) (1/1823012678) [s381] rfl
  · decide +kernel
  · exact addChild n381 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n382 : Good 9 s382 := by
  apply replay (s := s382) 33554168 1137114556 31 [3,5,7,11,13,17,31,233,839] (prices [(2451811,1/156915903),(33554167,1/536866671)] (2/1137114555)) (2/1137114555) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n412 : Good 9 s412 := by
  exact enough (by decide +kernel)

private theorem n413 : Good 9 s413 := by
  exact enough (by decide +kernel)

private theorem n414 : Good 9 s414 := by
  exact enough (by decide +kernel)

private theorem n415 : Good 9 s415 := by
  exact enough (by decide +kernel)

private theorem n416 : Good 9 s416 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n417 : Good 9 s417 := by
  apply replay (s := s417) 4537665632 320490721005 57 [3,5,7,13,17,23,31,43,61,79,113,127,223,257,431,1987,2351,2437,2767,6361,13367,93179] (prices [(11,113001093367/7570674618700865701770)] (1/160245360502)) (1/160245360502) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n419 : Good 9 s419 := by
  exact enough (by decide +kernel)

private theorem n420 : Good 9 s420 := by
  exact enough (by decide +kernel)

private theorem n421 : Good 9 s421 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n422 : Good 9 s422 := by
  apply replay (s := s422) 5021287172 172884749633 57 [3,5,7,11,13,17,19,23,29,31,43,97,127,131,223,337,431,479,1987,2351,2699,2767,3023,6361,9241,13367,28627] (prices [(541,1/9076473855)] (1/86442374816)) (1/86442374816) [s423,s425] rfl
  · decide +kernel
  · exact addChild n423 (addChild n425 emptyChildren)

private theorem n427 : Good 9 s427 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n428 : Good 9 s428 := by
  apply replay (s := s428) 18152947712 616624301799 59 [3,5,7,11,13,17,19,23,29,31,37,53,61,71,97,127,131,137,163,223,277,431,2351,3023,3571,4507,6361,13367,28627,161411] (prices [(262111,1/274843303935)] (1/308312150899)) (1/308312150899) [s429,s430,s431,s432,s433,s434] rfl
  · decide +kernel
  · exact addChild n429 (addChild n430 (addChild n431 (addChild n432 (addChild n433 (addChild n434 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n435 : Good 9 s435 := by
  apply replay (s := s435) 4537665632 80488650882 57 [3,5,7,11,13,17,23,31,71,127,131,223,431,2351,6361,13367] (prices [(541,1/9076473855)] (2/80488650881)) (2/80488650881) [s436,s441,s445,s447] rfl
  · decide +kernel
  · exact addChild n436 (addChild n441 (addChild n445 (addChild n447 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n448 : Good 9 s448 := by
  apply replay (s := s448) 4898908382 83542918219 57 [3,5,7,13,17,19,23,29,31,127,131,137,223,277,431,2351,3023,6361,13367] (prices [(541,1/9076473855)] (1/41771459109)) (1/41771459109) [s449,s455,s457,s459] rfl
  · decide +kernel
  · exact addChild n449 (addChild n455 (addChild n457 (addChild n459 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n460 : Good 9 s460 := by
  apply replay (s := s460) 4898908382 92825235096 57 [3,5,7,11,13,17,19,23,29,31,71,127,131,137,223,277,431,2351,3023,6361,9241,13367] (prices [(541,1/9076473855)] (2/92825235095)) (2/92825235095) [s461,s463,s465] rfl
  · decide +kernel
  · exact addChild n461 (addChild n463 (addChild n465 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n466 : Good 9 s466 := by
  apply replay (s := s466) 2449165184 67113471713 56 [3,5,7,11,13,17,23,31,127,223,431,449,2351,6361,13367] (prices [(541,1/9076473855)] (1/33556735856)) (1/33556735856) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n468 : Good 9 s468 := by
  apply replay (s := s468) 2449165184 120375935802 56 [3,5,7,11,13,17,19,23,29,31,37,43,71,89,107,127,131,223,277,307,431,2351,6361,13367,37831] (prices [(11,80205638471/2417768566251580855665)] (2/120375935801)) (2/120375935801) [s469,s470,s471] rfl
  · decide +kernel
  · exact addChild n469 (addChild n470 (addChild n471 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n472 : Good 9 s472 := by
  apply replay (s := s472) 2449165184 50127848643 56 [3,5,7,13,17,19,23,29,31,43,107,127,131,223,431,1987,2351,2767,6361,13367,37831] (prices [(73,22614470131/61392934445916354990)] (1/25063924321)) (1/25063924321) [s473,s476] rfl
  · decide +kernel
  · exact addChild n473 (addChild n476 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n477 : Good 9 s477 := by
  apply replay (s := s477) 2449165184 56393735569 56 [3,5,7,13,17,19,23,29,31,43,107,127,131,223,307,431,1987,2351,2767,6361,9241,13367,37831] (prices [(73,4291235599/11511155989732469160)] (1/28196867784)) (1/28196867784) [s478] rfl
  · decide +kernel
  · exact addChild n478 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n480 : Good 9 s480 := by
  apply replay (s := s480) 3942102782 43464769722 56 [3,5,7,13,17,19,23,31,43,71,127,131,223,307,431,2351,6361,13367] (prices [(541,38927104091/98614295839423194615)] (2/43464769721)) (2/43464769721) [s481,s486,s490] rfl
  · decide +kernel
  · exact addChild n481 (addChild n486 (addChild n490 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n491 : Good 9 s491 := by
  apply replay (s := s491) 2449165184 46779181378 56 [3,5,7,13,17,19,23,29,31,37,43,127,131,223,277,431,2351,2699,6361,13367,37831] (prices [(541,131593507/330635955660356655)] (2/46779181377)) (2/46779181377) [s492,s497] rfl
  · decide +kernel
  · exact addChild n492 (addChild n497 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n498 : Good 9 s498 := by
  apply replay (s := s498) 2449165184 51976796213 56 [3,5,7,11,13,17,19,23,29,31,37,43,89,127,131,223,277,307,431,2351,2699,6361,9241,13367,37831] (prices [(541,23719565291/58963330432176648390)] (1/25988398106)) (1/25988398106) [s499] rfl
  · decide +kernel
  · exact addChild n499 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n501 : Good 9 s501 := by
  apply replay (s := s501) 2147483648 28861010230 56 [3,5,7,13,17,19,23,29,31,43,127,223,431,2351,2767,6361,13367] (prices [(541,8107781533/21826935693868621545),(1971051391,1/1971051390)] (2/28861010229)) (2/28861010229) [s502] rfl
  · decide +kernel
  · exact addChild n502 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n504 : Good 9 s504 := by
  apply replay (s := s504) 2147483648 32468605298 56 [3,5,7,13,17,19,23,31,43,127,223,307,431,2351,2767,6361,9241,13367] (prices [(541,27930939667/73665837155116421055),(1971051391,1/1971051390)] (2/32468605297)) (2/32468605297) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n506 : Good 9 s506 := by
  apply replay (s := s506) 2147483648 105068870637 56 [3,5,7,13,17,19,23,29,31,127,223,431,2351,2699,2767,3023,6361,9241,13367] (prices [(11,21476292984653700379/79809581659647836481055642710),(73,90788763135943831/186798751192343371916083545),(541,1/9076473855),(262111,151280912/457622260593634485)] (1/52534435318)) (1/52534435318) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n514 : Good 9 s514 := by
  apply replay (s := s514) 912961304 11162381349 31 [3,5,7,11,13,31,43,71,107] (prices [(1048573,1/1073738751)] (1/5581190674)) (1/5581190674) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n524 : Good 9 s524 := by
  apply replay (s := s524) 985525664 9833320847 31 [3,5,7,13,29,71,8941] (prices [(1048573,1/1073738751)] (1/4916660423)) (1/4916660423) [s525] rfl
  · decide +kernel
  · exact addChild n525 emptyChildren

private theorem n530 : Good 9 s530 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n531 : Good 9 s531 := by
  apply replay (s := s531) 2269117952 32144718909 56 [3,5,7,11,13,23,29,31,59,71,79,127,223,233,431,2351,6361,13367] (prices [(73,14847776863/19681931583662665314)] (1/16072359454)) (1/16072359454) [s532,s533,s542,s547] rfl
  · decide +kernel
  · exact addChild n532 (addChild n533 (addChild n542 (addChild n547 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n549 : Good 9 s549 := by
  apply replay (s := s549) 2147483648 23744539400 56 [3,5,7,11,13,17,23,31,71,127,223,431,761,2351,6361,13367] (prices [(4431871,1/1134558975)] (2/23744539399)) (2/23744539399) [s550] rfl
  · decide +kernel
  · exact addChild n550 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n551 : Good 9 s551 := by
  apply replay (s := s551) 2147483648 15143661467 56 [3,5,7,13,23,31,127,223,431,761,2351,6361,13367] (prices [(73,6347248142/9272332097630569203),(4431871,1/1134558975)] (1/7571830733)) (1/7571830733) [s552] rfl
  · decide +kernel
  · exact addChild n552 emptyChildren

private theorem n557 : Good 9 s557 := by
  exact enough (by decide +kernel)

private theorem n558 : Good 9 s558 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n559 : Good 9 s559 := by
  apply replay (s := s559) 2147483648 21933741555 56 [3,5,7,11,13,19,23,29,31,43,59,71,79,127,149,223,233,307,431,2351,2699,6361,13367] (prices [(4431871,1/1134558975)] (1/10966870777)) (1/10966870777) [s560,s567,s569] rfl
  · decide +kernel
  · exact addChild n560 (addChild n567 (addChild n569 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n570 : Good 9 s570 := by
  apply replay (s := s570) 2147477504 52741752301 31 [3,5,7,11,13,71,131,761] (prices [(4431871,1/1134558975)] (1/26370876150)) (1/26370876150) [s571] rfl
  · decide +kernel
  · exact addChild n571 emptyChildren

private theorem n576 : Good 9 s576 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n577 : Good 9 s577 := by
  apply replay (s := s577) 2147483648 30379435163 56 [3,5,7,11,13,23,29,31,47,71,127,223,233,431,761,2351,5197,6361,13367] (prices [(73,13965134990/18601063711899232371)] (1/15189717581)) (1/15189717581) [s578,s579,s580,s583] rfl
  · decide +kernel
  · exact addChild n578 (addChild n579 (addChild n580 (addChild n583 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n585 : Good 9 s585 := by
  apply replay (s := s585) 536866808 5521807303 31 [3,7,11,71,79,233,5197] (prices [(4431871,1/1134558975),(492762847,1/492762846)] (1/2760903651)) (1/2760903651) [s586] rfl
  · decide +kernel
  · exact addChild n586 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n589 : Good 9 s589 := by
  apply replay (s := s589) 492762848 7433955283 31 [3,5,7,11,13,29,31,47,71,233,317,359,5059,5197,8941] (prices [(73,910483982/1221058990981995165)] (1/3716977641)) (1/3716977641) [s590] rfl
  · decide +kernel
  · exact addChild n590 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n594 : Good 9 s594 := by
  apply replay (s := s594) 536866808 10027750441 31 [3,5,7,13,29,47,71,233,761,5197] (prices [(1048573,1/1073738751)] (1/5013875220)) (1/5013875220) [s595] rfl
  · decide +kernel
  · exact addChild n595 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n627 : Good 9 s627 := by
  apply replay (s := s627) 42346862 713055271 31 [3,5,7,11,17,19,29,31,47,233] (prices [(290047,1/74252031),(4431871,1/70909935)] (1/356527635)) (1/356527635) [s628,s630] rfl
  · decide +kernel
  · exact addChild n628 (addChild n630 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n631 : Good 9 s631 := by
  apply replay (s := s631) 38273024 669219444 31 [3,5,7,17,19,29,229,233] (prices [(290047,1/74252031),(4431871,1/70909935)] (2/669219443)) (2/669219443) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n751 : Good 9 s751 := by
  apply replay (s := s751) 38273024 1042760938 31 [3,5,7,11,19,31,41,83,233,397] (prices [(73,246322937/52797093660163677),(9355231,1/149683695)] (2/1042760937)) (2/1042760937) [s752] rfl
  · decide +kernel
  · exact addChild n752 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n754 : Good 9 s754 := by
  apply replay (s := s754) 66572384 951487914 31 [3,5,7,11,19,31,83,233,1381] (prices [(9355231,1/149683695)] (2/951487913)) (2/951487913) [s755] rfl
  · decide +kernel
  · exact addChild n755 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n765 : Good 9 s765 := by
  apply replay (s := s765) 16777184 269118979 31 [3,5,7,19,31,43,83,233] (prices [(16381,1/16774143)] (1/134559489)) (1/134559489) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n775 : Good 9 s775 := by
  apply replay (s := s775) 16777184 187965243 31 [3,5,7,31,41,47,83,233] (prices [(16381,1/16774143),(4194271,1/16777083),(4431871,1/70909935)] (1/93982621)) (1/93982621) [s776] rfl
  · decide +kernel
  · exact addChild n776 emptyChildren

private theorem n788 : Good 9 s788 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n789 : Good 9 s789 := by
  apply replay (s := s789) 281421824 45914820968 31 [3,5,7,11,13,17,19,31,43,67,71,229,233,739,839,1381,7247,33773] (prices [(16381,27907122145/413410133719893400437),(292351,1/19159515135)] (2/45914820967)) (2/45914820967) [s790,s791,s792] rfl
  · decide +kernel
  · exact addChild n790 (addChild n791 (addChild n792 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n793 : Good 9 s793 := by
  apply replay (s := s793) 33554168 1234167403 31 [3,5,7,17,31,67,229,233,397,739,839,1483] (prices [(137413,1/140710911)] (1/617083701)) (1/617083701) [s794] rfl
  · decide +kernel
  · exact addChild n794 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n797 : Good 9 s797 := by
  apply replay (s := s797) 33554168 1233968529 31 [3,5,7,17,31,67,233,739,839,1381] (prices [(137413,1/140710911),(33554167,1/536866671)] (1/616984264)) (1/616984264) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n799 : Good 9 s799 := by
  apply replay (s := s799) 16777184 298191716 31 [3,5,7,17,19,31,83,233] (prices [(16381,1/16774143),(131071,1/33554175),(137413,1/140710911)] (2/298191715)) (2/298191715) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n820 : Good 9 s820 := by
  exact enough (by decide +kernel)

private theorem n821 : Good 9 s821 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n822 : Good 9 s822 := by
  apply replay (s := s822) 9492992 405028102 31 [3,5,7,11,13,31,71,83,233,937] (prices [(18541,1/75943935),(131071,1/33554175),(9355231,1/149683695)] (2/405028101)) (2/405028101) [s823] rfl
  · decide +kernel
  · exact addChild n823 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n824 : Good 9 s824 := by
  apply replay (s := s824) 9492992 397885755 31 [3,5,7,13,17,31,47,71,233,439,739,937] (prices [(131071,1/33554175)] (1/198942877)) (1/198942877) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n826 : Good 9 s826 := by
  apply replay (s := s826) 33554168 3359639061 31 [3,5,7,13,17,29,31,47,59,67,229,233,739,937] (fun _ => (1/1679819530)) (1/1679819530) [s827,s828,s829] rfl
  · decide +kernel
  · exact addChild n827 (addChild n828 (addChild n829 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n830 : Good 9 s830 := by
  apply replay (s := s830) 67108352 917278074 31 [3,5,7,11,17,29,31,47,67,71,173,233,739,937] (prices [(4746493,1/303775551)] (2/917278073)) (2/917278073) [s831,s832] rfl
  · decide +kernel
  · exact addChild n831 (addChild n832 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n833 : Good 9 s833 := by
  apply replay (s := s833) 9355232 246572400 31 [3,5,7,29,31,71,83,233,937] (prices [(131071,1/33554175)] (2/246572399)) (2/246572399) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n835 : Good 9 s835 := by
  apply replay (s := s835) 9355232 323187083 31 [3,5,7,29,31,83,233,937] (prices [(18541,1/4746495),(4194271,1/16777083),(9355231,1/149683695)] (1/161593541)) (1/161593541) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n840 : Good 9 s840 := by
  apply replay (s := s840) 4194272 53133658 31 [3,5,7,11,31,47,71,233,937] (prices [(18541,1/4746495)] (2/53133657)) (2/53133657) [s841,s846] rfl
  · decide +kernel
  · exact addChild n841 (addChild n846 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n847 : Good 9 s847 := by
  apply replay (s := s847) 4194272 49483465 31 [3,5,7,11,29,31,47,71,233,937] (prices [(2373247,1/2373246)] (1/24741732)) (1/24741732) [s848] rfl
  · decide +kernel
  · exact addChild n848 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n855 : Good 9 s855 := by
  apply replay (s := s855) 9492992 153397456 31 [3,5,7,11,13,17,29,31,37,41,47,71,233,739,1447] (prices [(18541,1/75943935),(131071,1/33554175)] (2/153397455)) (2/153397455) [s856,s857,s858,s862,s865] rfl
  · decide +kernel
  · exact addChild n856 (addChild n857 (addChild n858 (addChild n862 (addChild n865 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n866 : Good 9 s866 := by
  apply replay (s := s866) 4194272 52414084 31 [3,5,7,31,37,41,43,47,71,233,1447] (prices [(18541,1/4746495),(292351,1/4677615),(524287,1/8388591)] (2/52414083)) (2/52414083) [s867,s883] rfl
  · decide +kernel
  · exact addChild n867 (addChild n883 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n886 : Good 9 s886 := by
  apply replay (s := s886) 4746494 50436702 31 [3,5,7,11,31,41,47,71,233,1447] (prices [(292351,1/4677615),(524287,1/8388591)] (2/50436701)) (2/50436701) [s887,s890] rfl
  · decide +kernel
  · exact addChild n887 (addChild n890 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n893 : Good 9 s893 := by
  apply replay (s := s893) 2215904 69886637 31 [3,5,7,31,37,43,47,137,233,761] (prices [(18541,1/1186623),(131071,1/2097135),(292351,1/4677615)] (1/34943318)) (1/34943318) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n903 : Good 9 s903 := by
  apply replay (s := s903) 2373248 52267789 31 [3,5,7,31,37,41,47,233,937,1447] (prices [(18541,1/4746495),(292351,1/4677615)] (1/26133894)) (1/26133894) [s904] rfl
  · decide +kernel
  · exact addChild n904 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n968 : Good 9 s968 := by
  apply replay (s := s968) 2885156864 49006849050 56 [3,5,7,11,23,29,31,37,43,109,127,223,431,449,857,2351,6361,9241,13367,25097,36761] (prices [(19,38806381979/249946374964392658215),(69703693,1/4461036351)] (2/49006849049)) (2/49006849049) [s969] rfl
  · decide +kernel
  · exact addChild n969 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n992 : Good 9 s992 := by
  apply replay (s := s992) 4007624 182051203 31 [3,5,7,13,31,47,233,251] (prices [(2795521,1/2795520)] (1/91025601)) (1/91025601) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1058 : Good 9 s1058 := by
  apply replay (s := s1058) 2147483648 51471624469 56 [3,5,7,11,23,29,31,37,101,127,137,223,431,2351,6361,13367,25097] (fun _ => (1/25735812234)) (1/25735812234) [s1059] rfl
  · decide +kernel
  · exact addChild n1059 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1060 : Good 9 s1060 := by
  apply replay (s := s1060) 2147483648 58824598426 56 [3,5,7,11,23,31,37,41,101,127,137,223,431,2351,6361,9241,13367,25097] (fun _ => (2/58824598425)) (2/58824598425) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1071 : Good 9 s1071 := by
  apply replay (s := s1071) 33548288 1583924174 31 [3,5,7,13,19,31,113,233,251,1381] (fun _ => (2/1583924173)) (2/1583924173) [s1072] rfl
  · decide +kernel
  · exact addChild n1072 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1073 : Good 9 s1073 := by
  apply replay (s := s1073) 33548288 946060667 31 [3,5,7,13,19,31,233,397] (fun _ => (1/473030333)) (1/473030333) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1078 : Good 9 s1078 := by
  apply replay (s := s1078) 33548288 599134847 31 [3,5,7,13,31,61,233,251,1051,1381] (fun _ => (1/299567423)) (1/299567423) [s1079,s1081] rfl
  · decide +kernel
  · exact addChild n1079 (addChild n1081 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1094 : Good 9 s1094 := by
  apply replay (s := s1094) 23600378 305165490 31 [3,5,7,13,17,23,31,233] (prices [(1244953,1/79676991),(23600377,1/23600376)] (2/305165489)) (2/305165489) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1163 : Good 9 s1163 := by
  apply replay (s := s1163) 6647624 114138511 31 [3,5,7,29,31,47,233] (prices [(524287,1/8388591),(4194271,1/16777083)] (1/57069255)) (1/57069255) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1169 : Good 9 s1169 := by
  apply replay (s := s1169) 6647624 113154247 31 [3,5,7,11,23,31,47,233] (prices [(3528991,1/14115963),(4194271,1/16777083)] (1/56577123)) (1/56577123) [s1170] rfl
  · decide +kernel
  · exact addChild n1170 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n37 : Good 10 s37 := by
  apply replay (s := s37) 4194272 99455818 31 [3,5,7,31,47,71,137,163,233,761,937] (prices [(131071,1/33554175)] (2/99455817)) (2/99455817) [s38] rfl
  · decide +kernel
  · exact addChild n38 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n127 : Good 10 s127 := by
  apply replay (s := s127) 4431872 108081856 31 [3,5,7,29,31,47,233,881,1307,1447] (prices [(4194271,1/16777083)] (2/108081855)) (2/108081855) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n131 : Good 10 s131 := by
  apply replay (s := s131) 4431872 123430590 31 [3,5,7,31,47,137,233,761,881,1307] (prices [(524287,1/8388591),(4194271,1/16777083)] (2/123430589)) (2/123430589) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n203 : Good 10 s203 := by
  apply replay (s := s203) 33554168 505691871 31 [3,5,7,13,19,31,47,229,233,379] (prices [(9343,1/153075711)] (1/252845935)) (1/252845935) [s204] rfl
  · decide +kernel
  · exact addChild n204 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n299 : Good 10 s299 := by
  apply replay (s := s299) 9076342784 300247264182 58 [3,5,7,11,23,31,127,223,283,431,2351,6361,13367] (prices [(46137211,1/47244504063)] (2/300247264181)) (2/300247264181) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n379 : Good 10 s379 := by
  apply replay (s := s379) 33554168 577727295 31 [3,5,7,11,13,31,47,167,229,233,839] (prices [(2451811,1/156915903)] (1/288863647)) (1/288863647) [s380,s382] rfl
  · decide +kernel
  · exact addChild n380 (addChild n382 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n384 : Good 10 s384 := by
  apply replay (s := s384) 4431872 556000413 31 [3,5,7,13,31,47,233,839,881,2069] (prices [(11,102418207198251/2207392300362243028760),(103,131300699/2140435898077224),(4194271,1/16777083),(4431871,1/70909935)] (1/278000206)) (1/278000206) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n406 : Good 10 s406 := by
  exact enough (by decide +kernel)

private theorem n407 : Good 10 s407 := by
  exact enough (by decide +kernel)

private theorem n408 : Good 10 s408 := by
  exact enough (by decide +kernel)

private theorem n409 : Good 10 s409 := by
  exact enough (by decide +kernel)

private theorem n410 : Good 10 s410 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n411 : Good 10 s411 := by
  apply replay (s := s411) 4537665632 121364687514 57 [3,5,7,11,13,17,19,23,31,43,71,113,127,131,223,233,307,431,1987,2351,2437,2767,4451,4507,5197,6361,13367] (prices [(541,1/9076473855)] (2/121364687513)) (2/121364687513) [s412,s413,s414,s415,s416,s417] rfl
  · decide +kernel
  · exact addChild n412 (addChild n413 (addChild n414 (addChild n415 (addChild n416 (addChild n417 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n418 : Good 10 s418 := by
  apply replay (s := s418) 2147483648 55100191100 56 [3,5,7,13,17,19,23,29,31,43,71,127,131,223,431,479,1987,2351,2699,2767,4451,4507,6361,13367] (prices [(541,472546967/1168346931571795455)] (2/55100191099)) (2/55100191099) [s419,s420,s421,s422] rfl
  · decide +kernel
  · exact addChild n419 (addChild n420 (addChild n421 (addChild n422 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n426 : Good 10 s426 := by
  apply replay (s := s426) 2449165184 134420925892 56 [3,5,7,13,17,23,29,31,53,71,97,127,131,223,431,2351,4507,6361,13367] (prices [(73,14391335279/36584211127487714810),(541,43294420087/101659535894727971055)] (2/134420925891)) (2/134420925891) [s427,s428,s435,s448,s460,s466] rfl
  · decide +kernel
  · exact addChild n427 (addChild n428 (addChild n435 (addChild n448 (addChild n460 (addChild n466 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n467 : Good 10 s467 := by
  apply replay (s := s467) 2147483648 31655029614 56 [3,5,7,13,17,19,23,31,43,71,107,127,223,307,431,2351,2767,4451,6361,13367] (prices [(73,29205864431/38764198181669267283)] (2/31655029613)) (2/31655029613) [s468,s472,s477] rfl
  · decide +kernel
  · exact addChild n468 (addChild n472 (addChild n477 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n479 : Good 10 s479 := by
  apply replay (s := s479) 2147483648 31520794179 56 [3,5,7,11,13,17,19,23,29,31,71,127,223,307,431,2351,2699,4507,6361,13367] (prices [(11,5379486761046674257/23942975514044366088168054705),(73,90788763135943831/186798751192343371916083545),(541,1/9076473855),(262111,151280912/457622260593634485)] (1/15760397089)) (1/15760397089) [s480,s491,s498] rfl
  · decide +kernel
  · exact addChild n480 (addChild n491 (addChild n498 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n500 : Good 10 s500 := by
  apply replay (s := s500) 2147483648 21602757273 56 [3,5,7,13,17,19,23,31,43,71,127,223,307,431,2351,2767,6361,13367] (prices [(541,8532545821/24506522296596740340),(1971051391,1/1971051390)] (1/10801378636)) (1/10801378636) [s501,s504] rfl
  · decide +kernel
  · exact addChild n501 (addChild n504 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n505 : Good 10 s505 := by
  apply replay (s := s505) 2147483648 23768070359 56 [3,5,7,13,17,19,23,29,31,127,223,431,2351,2699,2767,6361,13367] (prices [(11,3682717803303139877/18054060547588202659056985755),(73,90788763135943831/186798751192343371916083545),(541,1/9076473855),(262111,151280912/457622260593634485)] (1/11884035179)) (1/11884035179) [s506] rfl
  · decide +kernel
  · exact addChild n506 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n507 : Good 10 s507 := by
  apply replay (s := s507) 2147483648 26408948483 56 [3,5,7,11,13,17,19,23,29,31,127,223,307,431,2351,2699,2767,6361,9241,13367] (prices [(11,4260703054167806993/20060053160002748312884784145),(73,90788763135943831/186798751192343371916083545),(541,1/9076473855),(262111,151280912/457622260593634485)] (1/13204474241)) (1/13204474241) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n509 : Good 10 s509 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n510 : Good 10 s510 := by
  apply replay (s := s510) 612366632 9740668298 31 [3,5,7,11,13,17,23,31,43,71,4507] (prices [(541,5203002667/22099947872263766055)] (2/9740668297)) (2/9740668297) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n512 : Good 10 s512 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n513 : Good 10 s513 := by
  apply replay (s := s513) 912961304 9617847824 31 [3,5,7,11,13,31,43,71,4507] (prices [(541,5080182193/21821288750498711745),(1048573,1/1073738751)] (2/9617847823)) (2/9617847823) [s514] rfl
  · decide +kernel
  · exact addChild n514 emptyChildren

private theorem n516 : Good 10 s516 := by
  exact enough (by decide +kernel)

private theorem n521 : Good 10 s521 := by
  exact enough (by decide +kernel)

private theorem n522 : Good 10 s522 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n523 : Good 10 s523 := by
  apply replay (s := s523) 738197504 22130206514 31 [3,5,7,11,13,17,19,29,43,61,71,233,457,5197,8941] (prices [(1048573,1/1073738751),(30797677,1/492762831)] (2/22130206513)) (2/22130206513) [s524] rfl
  · decide +kernel
  · exact addChild n524 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n526 : Good 10 s526 := by
  apply replay (s := s526) 195002324 4764817595 31 [3,5,11,13,17,71,233,5197,8941] (prices [(1048573,1/1073738751),(30797677,1/492762831)] (1/2382408797)) (1/2382408797) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n528 : Good 10 s528 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n529 : Good 10 s529 := by
  apply replay (s := s529) 2147477504 102992188472 31 [3,5,7,11,13,23,31,41,71,79,131,233,761,5197] (prices [(73,100543023289/126122441010577508361),(4431871,1/1134558975)] (2/102992188471)) (2/102992188471) [s530,s531,s549,s551] rfl
  · decide +kernel
  · exact addChild n530 (addChild n531 (addChild n549 (addChild n551 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n553 : Good 10 s553 := by
  apply replay (s := s553) 141819872 3650598098 31 [3,5,7,11,23,29,31,71,233,5197,8941] (prices [(73,255851812/109586963408379855),(1048573,1/1073738751)] (2/3650598097)) (2/3650598097) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n555 : Good 10 s555 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n556 : Good 10 s556 := by
  apply replay (s := s556) 738197504 34488987501 31 [3,5,7,11,13,17,19,23,29,31,41,43,47,71,79,131,149,233,269,761,2699,5197] (prices [(1048573,1/1073738751),(4431871,1/1134558975)] (1/17244493750)) (1/17244493750) [s557,s558,s559,s570] rfl
  · decide +kernel
  · exact addChild n557 (addChild n558 (addChild n559 (addChild n570 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n573 : Good 10 s573 := by
  apply replay (s := s573) 141819872 3825109265 31 [3,5,7,11,13,17,19,29,47,71,233,269,5197,8941] (prices [(11,1/369098751),(1048573,1/1073738751)] (1/1912554632)) (1/1912554632) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n575 : Good 10 s575 := by
  apply replay (s := s575) 492762848 4780184312 31 [3,5,7,11,31,41,47,71,79,233,5197] (prices [(73,401304703/672999209332338735),(4431871,1/1134558975),(67108351,1/268433403)] (2/4780184311)) (2/4780184311) [s576,s577,s585] rfl
  · decide +kernel
  · exact addChild n576 (addChild n577 (addChild n585 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n588 : Good 10 s588 := by
  apply replay (s := s588) 141819872 3217525556 31 [3,5,7,11,31,41,47,71,79,233,317,5059,5197,8941] (prices [(73,2724762709/792738524779764765),(4431871,1/1134558975)] (2/3217525555)) (2/3217525555) [s589] rfl
  · decide +kernel
  · exact addChild n589 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n593 : Good 10 s593 := by
  apply replay (s := s593) 141819872 3623146225 31 [3,5,7,13,31,41,47,71,79,233,5197] (prices [(1048573,1/1073738751),(4431871,1/1134558975),(67108351,1/268433403)] (1/1811573112)) (1/1811573112) [s594] rfl
  · decide +kernel
  · exact addChild n594 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n616 : Good 10 s616 := by
  apply replay (s := s616) 7699424 153196370 31 [3,5,7,13,31,41,47,137,233,479,761,881] (prices [(11,107059159/3534026523895245),(4194271,1/16777083),(4431871,1/70909935),(7699423,1/30797691)] (2/153196369)) (2/153196369) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n626 : Good 10 s626 := by
  apply replay (s := s626) 38273024 465662142 31 [3,5,7,17,19,29,31,47,229,233] (prices [(73,17692867/524056726912110),(290047,1/74252031),(4431871,1/70909935)] (2/465662141)) (2/465662141) [s627,s631] rfl
  · decide +kernel
  · exact addChild n627 (addChild n631 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n632 : Good 10 s632 := by
  apply replay (s := s632) 33554168 345717546 31 [3,5,7,17,29,31,47,233] (prices [(73,1/19136511),(290047,1/74252031),(4431871,1/70909935)] (2/345717545)) (2/345717545) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n666 : Good 10 s666 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n750 : Good 10 s750 := by
  apply replay (s := s750) 38273024 586790045 31 [3,5,7,13,19,31,41,53,83,233,937,1381] (prices [(127,5078524659897467/249137341500163544813754),(16381,216862991/22454116918949682),(9355231,1/149683695)] (1/293395022)) (1/293395022) [s751,s754] rfl
  · decide +kernel
  · exact addChild n751 (addChild n754 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n756 : Good 10 s756 := by
  apply replay (s := s756) 33548288 408311344 31 [3,5,7,11,31,41,83,109,233,397] (prices [(73,1/19136511),(9355231,1/149683695)] (2/408311343)) (2/408311343) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n764 : Good 10 s764 := by
  apply replay (s := s764) 16777184 192087998 31 [3,5,7,31,43,83,113,233] (prices [(16381,1/16774143)] (2/192087997)) (2/192087997) [s765] rfl
  · decide +kernel
  · exact addChild n765 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n774 : Good 10 s774 := by
  apply replay (s := s774) 9355232 125118341 31 [3,5,7,17,31,41,47,233,881] (prices [(16381,1/16774143),(524287,1/8388591),(4194271,1/16777083)] (1/62559170)) (1/62559170) [s775] rfl
  · decide +kernel
  · exact addChild n775 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n778 : Good 10 s778 := by
  apply replay (s := s778) 9355232 91231816 31 [3,5,7,31,41,83,233,457] (prices [(541,2637341/49551489387720),(16381,1/16774143),(524287,1/8388591),(4194271,1/16777083)] (2/91231815)) (2/91231815) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n786 : Good 10 s786 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n787 : Good 10 s787 := by
  apply replay (s := s787) 33554168 642897736 31 [3,5,7,17,31,47,67,229,233,739,839,1381] (prices [(137413,1/140710911)] (2/642897735)) (2/642897735) [s788,s789,s793,s797] rfl
  · decide +kernel
  · exact addChild n788 (addChild n789 (addChild n793 (addChild n797 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n798 : Good 10 s798 := by
  apply replay (s := s798) 16777184 206455194 31 [3,5,7,17,31,71,83,233] (prices [(16381,1/16774143),(131071,1/33554175)] (2/206455193)) (2/206455193) [s799] rfl
  · decide +kernel
  · exact addChild n799 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n815 : Good 10 s815 := by
  apply replay (s := s815) 4194272 184346826 31 [3,5,7,11,31,41,47,101,137,233,761,937] (prices [(2373247,1/2373246),(4194271,1/16777083)] (2/184346825)) (2/184346825) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n819 : Good 10 s819 := by
  apply replay (s := s819) 9492992 181060263 31 [3,5,7,11,17,31,37,47,71,233,739,937] (prices [(18541,1/75943935),(131071,1/33554175)] (1/90530131)) (1/90530131) [s820,s821,s822,s824] rfl
  · decide +kernel
  · exact addChild n820 (addChild n821 (addChild n822 (addChild n824 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n825 : Good 10 s825 := by
  apply replay (s := s825) 9355232 140653657 31 [3,5,7,17,29,31,47,71,233,937] (prices [(131071,1/33554175)] (1/70326828)) (1/70326828) [s826,s830,s833] rfl
  · decide +kernel
  · exact addChild n826 (addChild n830 (addChild n833 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n834 : Good 10 s834 := by
  apply replay (s := s834) 9355232 81059566 31 [3,5,7,17,29,31,47,233,937] (prices [(18541,1/4746495),(4194271,1/16777083)] (2/81059565)) (2/81059565) [s835] rfl
  · decide +kernel
  · exact addChild n835 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n839 : Good 10 s839 := by
  apply replay (s := s839) 2373248 32527890 31 [3,5,7,11,31,41,47,233,937] (prices [(18541,1/4746495),(131071,1/2097135)] (2/32527889)) (2/32527889) [s840,s847] rfl
  · decide +kernel
  · exact addChild n840 (addChild n847 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n849 : Good 10 s849 := by
  apply replay (s := s849) 2096894 70319618 31 [3,5,7,11,31,47,233,937] (prices [(18541,1/1186623),(131071,1/2097135),(524287,1/8388591)] (2/70319617)) (2/70319617) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n854 : Good 10 s854 := by
  apply replay (s := s854) 2373248 32937090 31 [3,5,7,13,17,29,31,37,41,47,233,1447] (prices [(18541,1/4746495),(131071,1/2097135),(292351,1/4677615),(524287,1/8388591)] (2/32937089)) (2/32937089) [s855,s866,s886] rfl
  · decide +kernel
  · exact addChild n855 (addChild n866 (addChild n886 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n892 : Good 10 s892 := by
  apply replay (s := s892) 2215904 18447217 31 [3,5,7,13,31,37,47,137,233] (prices [(18541,1/1186623),(131071,1/2097135),(292351,1/4677615)] (1/9223608)) (1/9223608) [s893] rfl
  · decide +kernel
  · exact addChild n893 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n902 : Good 10 s902 := by
  apply replay (s := s902) 1048574 21560965 31 [3,5,7,13,17,29,31,37,41,47,233,937,1447] (prices [(18541,1/1186623),(292351,1/4677615),(524287,1/8388591)] (1/10780482)) (1/10780482) [s903] rfl
  · decide +kernel
  · exact addChild n903 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n962 : Good 10 s962 := by
  apply replay (s := s962) 1073733344 7381697698 31 [3,5,19,23,73,25097] (prices [(1048573,1/1073738751)] (2/7381697697)) (2/7381697697) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n967 : Good 10 s967 := by
  apply replay (s := s967) 2147483648 28903816567 56 [3,5,7,11,23,29,31,43,109,127,223,431,2351,6361,13367,25097,36761] (prices [(19,346358324/2729929898877810015),(5503,1/1442578431),(69703693,1/4461036351)] (1/14451908283)) (1/14451908283) [s968] rfl
  · decide +kernel
  · exact addChild n968 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n970 : Good 10 s970 := by
  apply replay (s := s970) 2147483648 32516762334 56 [3,5,7,11,23,31,43,109,127,223,431,2351,6361,9241,13367,25097,36761] (prices [(19,22316295263/165843081700391437155),(5503,1/1442578431),(69703693,1/4461036351)] (2/32516762333)) (2/32516762333) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n980 : Good 10 s980 := by
  apply replay (s := s980) 67108352 845657679 31 [3,5,7,19,31,71,233,1583] (prices [(2795521,1/44728335),(67108351,1/268433403)] (1/422828839)) (1/422828839) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n991 : Good 10 s991 := by
  apply replay (s := s991) 4007624 40328506 31 [3,5,7,31,47,233] (prices [(2795521,1/2795520)] (2/40328505)) (2/40328505) [s992] rfl
  · decide +kernel
  · exact addChild n992 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1036 : Good 10 s1036 := by
  apply replay (s := s1036) 2147483648 509821540746 56 [3,5,7,17,19,23,31,43,59,73,83,127,223,431,677,1187,2351,6361,9241,13367,25097] (prices [(13183,15532407322035948050426/117933417536213570047500030364935),(34303,317997243779/48898079315766274439835),(4194271,1/68718936063)] (2/509821540745)) (2/509821540745) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1039 : Good 10 s1039 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1040 : Good 10 s1040 := by
  apply replay (s := s1040) 2147483648 499959211685 56 [3,5,7,11,17,19,23,31,43,59,73,79,83,127,223,431,1187,2351,6361,9241,13367,25097,32203] (prices [(13183,7620443885940083774663/57826017292683035947356898704846),(34303,154067457359/23976081073239718237686)] (1/249979605842)) (1/249979605842) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1053 : Good 10 s1053 := by
  exact enough (by decide +kernel)

private theorem n1054 : Good 10 s1054 := by
  exact enough (by decide +kernel)

private theorem n1055 : Good 10 s1055 := by
  exact enough (by decide +kernel)

private theorem n1056 : Good 10 s1056 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1057 : Good 10 s1057 := by
  apply replay (s := s1057) 2147483648 30550371149 56 [3,5,7,11,23,31,37,101,127,137,223,431,457,719,2351,6361,7247,13367,25097] (fun _ => (1/15275185574)) (1/15275185574) [s1058,s1060] rfl
  · decide +kernel
  · exact addChild n1058 (addChild n1060 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1061 : Good 10 s1061 := by
  apply replay (s := s1061) 2147477504 16172732197 31 [3,5,7,11,59,101,25097] (prices [(127,1/2130706431)] (1/8086366098)) (1/8086366098) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1070 : Good 10 s1070 := by
  apply replay (s := s1070) 33548288 523926272 31 [3,5,7,13,19,31,233,251,1381] (fun _ => (2/523926271)) (2/523926271) [s1071,s1073] rfl
  · decide +kernel
  · exact addChild n1071 (addChild n1073 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1074 : Good 10 s1074 := by
  apply replay (s := s1074) 22368224 1285161805 31 [3,5,7,13,31,113,233,251] (prices [(16381,1/16774143)] (1/642580902)) (1/642580902) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1077 : Good 10 s1077 := by
  apply replay (s := s1077) 11184128 270581099 31 [3,5,7,13,31,41,47,113,233,251,2731] (prices [(16381,1/16774143)] (1/135290549)) (1/135290549) [s1078] rfl
  · decide +kernel
  · exact addChild n1078 emptyChildren

private theorem n1092 : Good 10 s1092 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1093 : Good 10 s1093 := by
  apply replay (s := s1093) 23600378 248792444 31 [3,5,7,13,17,23,31,37,41,47,113,193,233] (prices [(1244953,1/79676991)] (2/248792443)) (2/248792443) [s1094] rfl
  · decide +kernel
  · exact addChild n1094 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1095 : Good 10 s1095 := by
  apply replay (s := s1095) 4534952 159954074 31 [3,5,7,13,23,31,37,47,89,113,233] (prices [(127,90250633/5574674565055560),(1244953,1/79676991)] (2/159954073)) (2/159954073) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1158 : Good 10 s1158 := by
  exact enough (by decide +kernel)

private theorem n1159 : Good 10 s1159 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1160 : Good 10 s1160 := by
  apply replay (s := s1160) 6647624 1537677687 31 [3,5,7,13,29,31,47,71,233,683,4691] (prices [(131071,1/33554175)] (1/768838843)) (1/768838843) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1162 : Good 10 s1162 := by
  apply replay (s := s1162) 6647624 87513065 31 [3,5,7,11,23,31,47,233] (prices [(524287,1/8388591),(4194271,1/16777083)] (1/43756532)) (1/43756532) [s1163] rfl
  · decide +kernel
  · exact addChild n1163 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1168 : Good 10 s1168 := by
  apply replay (s := s1168) 4194272 67576691 31 [3,5,7,23,31,47,71,233] (prices [(151,30464534/112306072782795),(131071,1/33554175),(3528991,1/14115963)] (1/33788345)) (1/33788345) [s1169] rfl
  · decide +kernel
  · exact addChild n1169 emptyChildren

private theorem n31 : Good 11 s31 := by
  exact enough (by decide +kernel)

private theorem n32 : Good 11 s32 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n33 : Good 11 s33 := by
  apply replay (s := s33) 4194272 136494146 31 [3,5,7,19,29,31,41,47,113,233,491,937,1447] (prices [(524287,1/8388591),(4194271,1/16777083)] (2/136494145)) (2/136494145) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n36 : Good 11 s36 := by
  apply replay (s := s36) 2646734 47962350 31 [3,5,7,13,29,31,47,137,233,761,937] (prices [(131071,1/2097135)] (2/47962349)) (2/47962349) [s37] rfl
  · decide +kernel
  · exact addChild n37 emptyChildren

private theorem n117 : Good 11 s117 := by
  exact enough (by decide +kernel)

private theorem n125 : Good 11 s125 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n126 : Good 11 s126 := by
  apply replay (s := s126) 4431872 63698111 31 [3,5,7,17,31,47,233,457,1307,1447] (prices [(4194271,1/16777083)] (1/31849055)) (1/31849055) [s127] rfl
  · decide +kernel
  · exact addChild n127 emptyChildren

private theorem n129 : Good 11 s129 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n130 : Good 11 s130 := by
  apply replay (s := s130) 4431872 72766039 31 [3,5,7,17,31,47,137,233,457,761,1307] (prices [(524287,1/8388591),(4194271,1/16777083)] (1/36383019)) (1/36383019) [s131] rfl
  · decide +kernel
  · exact addChild n131 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n134 : Good 11 s134 := by
  apply replay (s := s134) 1048574 14837751 31 [3,5,7,31,47,233,1307] (prices [(541,1/2215935),(131071,1/2097135),(1048447,1/1048446)] (1/7418875)) (1/7418875) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n138 : Good 11 s138 := by
  apply replay (s := s138) 1048574 20122614 31 [3,5,7,31,41,47,53,233,541,1447] (prices [(541,1/2215935),(131071,1/2097135)] (2/20122613)) (2/20122613) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n145 : Good 11 s145 := by
  apply replay (s := s145) 524222 13902337 19 [3,5,13,17,31,41,43] (prices [(123127,1/1970031),(131071,1/2097135)] (1/6951168)) (1/6951168) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n202 : Good 11 s202 := by
  apply replay (s := s202) 4194272 113772119 31 [3,5,7,13,19,31,47,71,233] (prices [(131071,1/33554175)] (1/56886059)) (1/56886059) [s203] rfl
  · decide +kernel
  · exact addChild n203 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n208 : Good 11 s208 := by
  apply replay (s := s208) 1783424 32201289 31 [3,5,7,13,31,47,233] (prices [(131071,1/2097135)] (1/16100644)) (1/16100644) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n293 : Good 11 s293 := by
  exact enough (by decide +kernel)

private theorem n294 : Good 11 s294 := by
  exact enough (by decide +kernel)

private theorem n296 : Good 11 s296 := by
  exact enough (by decide +kernel)

private theorem n297 : Good 11 s297 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n298 : Good 11 s298 := by
  apply replay (s := s298) 9076342784 142793102431 58 [3,5,7,11,23,31,127,223,431,2351,6361,13367] (prices [(46137211,1/47244504063)] (1/71396551215)) (1/71396551215) [s299] rfl
  · decide +kernel
  · exact addChild n299 emptyChildren

private theorem n303 : Good 11 s303 := by
  exact enough (by decide +kernel)

private theorem n304 : Good 11 s304 := by
  exact enough (by decide +kernel)

private theorem n305 : Good 11 s305 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n306 : Good 11 s306 := by
  apply replay (s := s306) 738197504 9937948039 31 [3,5,7,59,167] (prices [(1048447,1/4294438911),(2215903,1/2269084671)] (1/4968974019)) (1/4968974019) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n309 : Good 11 s309 := by
  exact enough (by decide +kernel)

private theorem n314 : Good 11 s314 := by
  exact enough (by decide +kernel)

private theorem n315 : Good 11 s315 := by
  exact enough (by decide +kernel)

private theorem n316 : Good 11 s316 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n317 : Good 11 s317 := by
  apply replay (s := s317) 738197504 9624733183 31 [3,5,7,19,167,33601] (prices [(1048573,1/1073738751),(2215903,1/2269084671)] (1/4812366591)) (1/4812366591) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n326 : Good 11 s326 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n327 : Good 11 s327 := by
  apply replay (s := s327) 18563072 3544911443 31 [3,5,7,13,31,233] (prices [(73,1/19136511),(1048573,1/1073738751),(18563071,1/74252283)] (1/1772455721)) (1/1772455721) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n328 : Good 11 s328 := by
  apply replay (s := s328) 38273024 374781735 31 [3,5,7,13,19,233] (prices [(11,164322262/4322845891430535),(103,1/27000831)] (1/187390867)) (1/187390867) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n378 : Good 11 s378 := by
  apply replay (s := s378) 4194272 117055839 31 [3,5,7,31,47,71,167,233] (prices [(131071,1/33554175),(2451811,1/9807243)] (1/58527919)) (1/58527919) [s379] rfl
  · decide +kernel
  · exact addChild n379 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n383 : Good 11 s383 := by
  apply replay (s := s383) 4431872 96062750 31 [3,5,7,11,31,47,79,233,457,2069] (prices [(11,3498395/25169983027128),(103,65265133/1479251827803192),(4194271,1/16777083)] (2/96062749)) (2/96062749) [s384] rfl
  · decide +kernel
  · exact addChild n384 emptyChildren

private theorem n401 : Good 11 s401 := by
  exact enough (by decide +kernel)

private theorem n402 : Good 11 s402 := by
  exact enough (by decide +kernel)

private theorem n403 : Good 11 s403 := by
  exact enough (by decide +kernel)

private theorem n404 : Good 11 s404 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n405 : Good 11 s405 := by
  apply replay (s := s405) 2147483648 19076211704 56 [3,5,7,11,13,17,19,23,29,31,41,47,67,71,127,223,233,269,307,317,431,2351,2699,2767,4451,4507,5197,6361,13367] (prices [(11,5311705767968913964/28980314843998381266440930535),(73,90788763135943831/186798751192343371916083545),(541,1/9076473855),(262111,151280912/457622260593634485)] (2/19076211703)) (2/19076211703) [s406,s407,s408,s409,s410,s411,s418,s426,s467,s479,s500,s505,s507] rfl
  · decide +kernel
  · exact addChild n406 (addChild n407 (addChild n408 (addChild n409 (addChild n410 (addChild n411 (addChild n418 (addChild n426 (addChild n467 (addChild n479 (addChild n500 (addChild n505 (addChild n507 emptyChildren))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n508 : Good 11 s508 := by
  apply replay (s := s508) 612366632 7653757410 31 [3,5,7,11,13,17,23,31,41,67,71,229,233,4507,5197] (prices [(73,5204592227/9372658078798666719),(1048573,1/1073738751)] (2/7653757409)) (2/7653757409) [s509,s510] rfl
  · decide +kernel
  · exact addChild n509 (addChild n510 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n511 : Good 11 s511 := by
  apply replay (s := s511) 738197504 7458416315 31 [3,5,7,11,13,17,19,23,31,41,47,71,229,233,269,2699,5197,40993] (prices [(541,3272727506/1702311367221870207),(1048573,1/1073738751)] (1/3729208157)) (1/3729208157) [s512,s513] rfl
  · decide +kernel
  · exact addChild n512 (addChild n513 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n515 : Good 11 s515 := by
  apply replay (s := s515) 92274422 3814232511 31 [3,5,7,11,13,31,41,47,67,71,229,233,4507,5197] (prices [(73,1413641887733051/590882156939448392985105),(210943,11988724/7194724542273405)] (1/1907116255)) (1/1907116255) [s516] rfl
  · decide +kernel
  · exact addChild n516 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n517 : Good 11 s517 := by
  apply replay (s := s517) 52625408 3039678133 31 [3,5,7,11,13,31,41,47,71,229,233,5197] (prices [(541,6950055/4534491021326222),(1048573,1/1073738751)] (1/1519839066)) (1/1519839066) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n519 : Good 11 s519 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n520 : Good 11 s520 := by
  apply replay (s := s520) 195002324 3206759654 31 [3,5,7,11,13,17,31,41,47,71,79,233,683,761,3583,5197,8941] (prices [(11,1/369098751),(1048573,1/1073738751),(4431871,1/1134558975),(30797677,1/492762831)] (2/3206759653)) (2/3206759653) [s521,s522,s523,s526] rfl
  · decide +kernel
  · exact addChild n521 (addChild n522 (addChild n523 (addChild n526 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n527 : Good 11 s527 := by
  apply replay (s := s527) 141819872 2221197191 31 [3,5,7,11,13,23,31,41,71,79,233,4987,5197,8941] (prices [(73,255851812/109586963408379855),(1048573,1/1073738751)] (1/1110598595)) (1/1110598595) [s528,s529,s553] rfl
  · decide +kernel
  · exact addChild n528 (addChild n529 (addChild n553 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n554 : Good 11 s554 := by
  apply replay (s := s554) 141819872 2391636574 31 [3,5,7,11,13,17,19,41,47,71,79,233,269,683,5197,8941] (prices [(11,115228646/12291201920607775),(1048573,1/1073738751),(4431871,1/1134558975)] (2/2391636573)) (2/2391636573) [s555,s556,s573] rfl
  · decide +kernel
  · exact addChild n555 (addChild n556 (addChild n573 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n574 : Good 11 s574 := by
  apply replay (s := s574) 92274422 5157042043 31 [3,5,7,11,13,31,41,47,71,233,4987,5197,8941] (prices [(73,259126622/70588853154376987),(4431871,1/70909935)] (1/2578521021)) (1/2578521021) [s575,s588] rfl
  · decide +kernel
  · exact addChild n575 (addChild n588 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n592 : Good 11 s592 := by
  apply replay (s := s592) 67108352 1541936634 31 [3,5,7,11,13,41,47,233,5197,8941] (prices [(4431871,1/70909935)] (2/1541936633)) (2/1541936633) [s593] rfl
  · decide +kernel
  · exact addChild n593 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n597 : Good 11 s597 := by
  apply replay (s := s597) 67108352 4493655514 31 [3,5,7,13,17,23,31,41,47,71,233,269,317,5197] (prices [(11,1/369098751),(73,1333630889/369051079921578333),(1048573,1/1073738751),(4431871,1/70909935),(67108351,1/268433403)] (2/4493655513)) (2/4493655513) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n603 : Good 11 s603 := by
  apply replay (s := s603) 4431872 87687762 31 [3,5,7,31,47,137,157,233,761,881] (prices [(524287,1/8388591),(4194271,1/16777083)] (2/87687761)) (2/87687761) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n615 : Good 11 s615 := by
  apply replay (s := s615) 7699424 102306342 31 [3,5,7,31,47,137,233,761,881] (prices [(11,91719635/541543577051373),(4194271,1/16777083)] (2/102306341)) (2/102306341) [s616] rfl
  · decide +kernel
  · exact addChild n616 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n625 : Good 11 s625 := by
  apply replay (s := s625) 33554168 274906642 31 [3,5,7,17,29,31,47,229,233,881,1447] (prices [(73,1/19136511),(290047,1/74252031),(4431871,1/70909935)] (2/274906641)) (2/274906641) [s626,s632] rfl
  · decide +kernel
  · exact addChild n626 (addChild n632 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n636 : Good 11 s636 := by
  apply replay (s := s636) 4431872 106384817 31 [3,5,7,11,29,31,47,233,881,983,1447] (prices [(73,1/19136511),(4194271,1/16777083)] (1/53192408)) (1/53192408) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n641 : Good 11 s641 := by
  apply replay (s := s641) 4431872 121493968 31 [3,5,7,11,31,47,137,233,761,881,983] (prices [(73,1/19136511),(524287,1/8388591),(4194271,1/16777083)] (2/121493967)) (2/121493967) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n648 : Good 11 s648 := by
  apply replay (s := s648) 1924862 25889245 31 [3,5,7,29,31,41,47,233,743,1447] (prices [(541,1/2215935),(131071,1/2097135)] (1/12944622)) (1/12944622) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n662 : Good 11 s662 := by
  exact enough (by decide +kernel)

private theorem n663 : Good 11 s663 := by
  exact enough (by decide +kernel)

private theorem n664 : Good 11 s664 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n665 : Good 11 s665 := by
  apply replay (s := s665) 141819872 7428905747 31 [3,5,7,11,17,29,37,43,59,71,79,233,839] (prices [(4431871,1/1134558975)] (1/3714452873)) (1/3714452873) [s666] rfl
  · decide +kernel
  · exact addChild n666 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n677 : Good 11 s677 := by
  apply replay (s := s677) 4431872 94374031 31 [3,5,7,29,31,47,233,881,1447] (fun _ => (1/47187015)) (1/47187015) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n703 : Good 11 s703 := by
  apply replay (s := s703) 33554168 1090558555 31 [3,5,7,11,17,31,47,233] (prices [(9343,1/153075711),(33554167,1/536866671)] (1/545279277)) (1/545279277) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n705 : Good 11 s705 := by
  apply replay (s := s705) 37125968 721161714 31 [3,5,7,17,31,233] (prices [(9343,1/153075711)] (2/721161713)) (2/721161713) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n743 : Good 11 s743 := by
  apply replay (s := s743) 2215904 24438264 31 [3,5,7,11,31,41,43,47,79,233,541] (prices [(127,22117721/28355007849273),(131071,1/2097135)] (2/24438263)) (2/24438263) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n748 : Good 11 s748 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n749 : Good 11 s749 := by
  apply replay (s := s749) 33548288 313057054 31 [3,5,7,13,31,41,53,83,113,233,541,937,1381] (prices [(73,1/19136511),(127,82161557/3473492286685041),(9355231,1/149683695)] (2/313057053)) (2/313057053) [s750,s756] rfl
  · decide +kernel
  · exact addChild n750 (addChild n756 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n757 : Good 11 s757 := by
  apply replay (s := s757) 16777184 228493698 31 [3,5,7,13,17,19,31,41,53,233,739,937,4217] (prices [(73,1/19136511),(16381,1/16774143)] (2/228493697)) (2/228493697) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n762 : Good 11 s762 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n763 : Good 11 s763 := by
  apply replay (s := s763) 9355232 126931771 31 [3,5,7,17,31,37,43,47,113,233] (prices [(16381,1/16774143),(524287,1/8388591)] (1/63465885)) (1/63465885) [s764] rfl
  · decide +kernel
  · exact addChild n764 emptyChildren

private theorem n772 : Good 11 s772 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n773 : Good 11 s773 := by
  apply replay (s := s773) 9355232 73349336 31 [3,5,7,17,31,41,47,233,457] (prices [(541,2637341/49551489387720),(16381,1/16774143),(524287,1/8388591),(4194271,1/16777083)] (2/73349335)) (2/73349335) [s774,s778] rfl
  · decide +kernel
  · exact addChild n774 (addChild n778 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n779 : Good 11 s779 := by
  apply replay (s := s779) 4431872 71669476 31 [3,5,7,31,41,47,71,233,881] (prices [(16381,1/16774143),(131071,1/33554175),(292351,1/4677615),(524287,1/8388591)] (2/71669475)) (2/71669475) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n785 : Good 11 s785 := by
  apply replay (s := s785) 9355232 133050081 31 [3,5,7,13,17,23,29,31,37,47,71,233] (prices [(16381,1/16774143),(131071,1/33554175),(524287,1/8388591)] (1/66525040)) (1/66525040) [s786,s787,s798] rfl
  · decide +kernel
  · exact addChild n786 (addChild n787 (addChild n798 emptyChildren))

private theorem n811 : Good 11 s811 := by
  exact enough (by decide +kernel)

private theorem n812 : Good 11 s812 := by
  exact enough (by decide +kernel)

private theorem n813 : Good 11 s813 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n814 : Good 11 s814 := by
  apply replay (s := s814) 4194272 43316895 31 [3,5,7,11,31,47,71,137,233,761,937] (prices [(2373247,1/2373246)] (1/21658447)) (1/21658447) [s815] rfl
  · decide +kernel
  · exact addChild n815 emptyChildren

private theorem n817 : Good 11 s817 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n818 : Good 11 s818 := by
  apply replay (s := s818) 4194272 52223097 31 [3,5,7,13,29,31,37,41,47,71,233,937] (prices [(18541,1/4746495),(292351,1/4677615)] (1/26111548)) (1/26111548) [s819,s825,s834] rfl
  · decide +kernel
  · exact addChild n819 (addChild n825 (addChild n834 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n836 : Good 11 s836 := by
  apply replay (s := s836) 2373248 232823317 31 [3,5,7,11,31,47,233,937,1531] (prices [(131071,1/2097135),(292351,1/4677615),(2373247,1/2373246)] (1/116411658)) (1/116411658) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n838 : Good 11 s838 := by
  apply replay (s := s838) 2096894 18320145 31 [3,5,7,13,31,41,47,233,937] (prices [(18541,1/1186623),(131071,1/2097135),(524287,1/8388591)] (1/9160072)) (1/9160072) [s839,s849] rfl
  · decide +kernel
  · exact addChild n839 (addChild n849 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n850 : Good 11 s850 := by
  apply replay (s := s850) 1048574 18319183 31 [3,5,7,31,41,47,233,937,1531] (prices [(18541,1/1186623),(131071,1/2097135)] (1/9159591)) (1/9159591) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n853 : Good 11 s853 := by
  apply replay (s := s853) 524288 11211543 31 [3,5,7,13,17,29,31,37,41,47,233] (prices [(69247,1/1107951),(131071,1/2097135),(292351,1/4677615),(524221,1/5605771)] (1/1186623)) (1/5605771) [s854] rfl
  · decide +kernel
  · exact addChild n854 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n891 : Good 11 s891 := by
  apply replay (s := s891) 1048574 12812207 31 [3,5,7,13,29,31,37,47,137,233] (prices [(18541,1/1186623),(69247,1/1107951),(131071,1/2097135),(292351,1/4677615)] (1/6406103)) (1/6406103) [s892] rfl
  · decide +kernel
  · exact addChild n892 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n895 : Good 11 s895 := by
  apply replay (s := s895) 524288 25890156 31 [3,5,7,11,13,17,29,31,41,47,233,1447] (prices [(18541,1/1186623),(69247,1/1107951),(131071,1/2097135),(524287,1/524286)] (2/25890155)) (2/25890155) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n901 : Good 11 s901 := by
  apply replay (s := s901) 524288 8497021 31 [3,5,7,13,17,29,31,37,41,47,233] (prices [(18541,1/1186623)] (1/4248510)) (1/4248510) [s902] rfl
  · decide +kernel
  · exact addChild n902 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n908 : Good 11 s908 := by
  apply replay (s := s908) 524288 29737548 31 [3,5,7,13,29,31,37,41,47,137,233,937] (prices [(18541,1/1186623),(292351,1/4677615),(524287,1/524286)] (2/29737547)) (2/29737547) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n946 : Good 11 s946 := by
  apply replay (s := s946) 67108352 674128501 31 [3,5,7,31,233,2609] (prices [(2795521,1/44728335),(64121983,1/256487931),(67108351,1/268433403)] (1/337064250)) (1/337064250) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n959 : Good 11 s959 := by
  exact enough (by decide +kernel)

private theorem n960 : Good 11 s960 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n961 : Good 11 s961 := by
  apply replay (s := s961) 1073733344 6169807243 31 [3,5,7,11,13,19,23,71,233,569] (prices [(1048573,1/1073738751)] (1/3084903621)) (1/3084903621) [s962] rfl
  · decide +kernel
  · exact addChild n962 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n963 : Good 11 s963 := by
  apply replay (s := s963) 139407392 5054902356 31 [3,5,7,11,17,31,71,233,263,347,419,509,6229,17957] (prices [(5503,1/1442578431),(1048573,1/1073738751),(33554167,1/536866671)] (2/5054902355)) (2/5054902355) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n965 : Good 11 s965 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n966 : Good 11 s966 := by
  apply replay (s := s966) 2147483648 21626731323 56 [3,5,7,11,13,17,23,31,43,67,71,109,127,223,229,233,419,431,509,2351,3821,6229,6361,9967,13367,17957,25097,36761] (prices [(19,5713132126/55150690170449641635),(5503,1/1442578431),(69703693,1/4461036351)] (1/10813365661)) (1/10813365661) [s967,s970] rfl
  · decide +kernel
  · exact addChild n967 (addChild n970 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n972 : Good 11 s972 := by
  apply replay (s := s972) 139407392 3169829630 31 [3,5,7,31,71,113,233,263,6229] (prices [(5503,1/1442578431),(1048573,1/1073738751)] (2/3169829629)) (2/3169829629) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n979 : Good 11 s979 := by
  apply replay (s := s979) 67108352 621789129 31 [3,5,7,11,19,31,71,233,1583] (prices [(2795521,1/44728335)] (1/310894564)) (1/310894564) [s980] rfl
  · decide +kernel
  · exact addChild n980 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n981 : Good 11 s981 := by
  apply replay (s := s981) 39845888 505434660 31 [3,5,7,19,71,233,2609] (prices [(131071,1/33554175),(2795521,1/44728335)] (2/505434659)) (2/505434659) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n990 : Good 11 s990 := by
  apply replay (s := s990) 2795522 27232983 31 [3,5,7,31,47,233] (prices [(500953,1/2003811)] (1/13616491)) (1/13616491) [s991] rfl
  · decide +kernel
  · exact addChild n991 emptyChildren

private theorem n1025 : Good 11 s1025 := by
  exact enough (by decide +kernel)

private theorem n1026 : Good 11 s1026 := by
  exact enough (by decide +kernel)

private theorem n1027 : Good 11 s1027 := by
  exact enough (by decide +kernel)

private theorem n1029 : Good 11 s1029 := by
  exact enough (by decide +kernel)

private theorem n1030 : Good 11 s1030 := by
  exact enough (by decide +kernel)

private theorem n1031 : Good 11 s1031 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1032 : Good 11 s1032 := by
  apply replay (s := s1032) 159354368 7521488764 31 [3,5,7,19,31,71,73,113,233,569,25097] (prices [(22368223,1/1431566271),(159354367,1/2549669871)] (2/7521488763)) (2/7521488763) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1034 : Good 11 s1034 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1035 : Good 11 s1035 := by
  apply replay (s := s1035) 2147483648 54760027142 56 [3,5,7,19,23,31,43,71,73,113,127,223,229,233,397,431,569,1187,1483,2351,2609,6361,13367,25097] (prices [(13183,40289100775/396214160278786249803)] (2/54760027141)) (2/54760027141) [s1036] rfl
  · decide +kernel
  · exact addChild n1036 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1038 : Good 11 s1038 := by
  apply replay (s := s1038) 2147483648 54371220881 56 [3,5,7,11,17,19,23,31,71,73,113,127,223,233,431,457,569,1187,1381,2351,2609,6361,7247,13367,25097] (prices [(13183,19950147257/196700483446000430520)] (1/27185610440)) (1/27185610440) [s1039,s1040] rfl
  · decide +kernel
  · exact addChild n1039 (addChild n1040 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1052 : Good 11 s1052 := by
  apply replay (s := s1052) 2147477504 13610249873 31 [3,5,7,11,13,17,19,31,47,59,71,113,131,233,457,1051,1381,1733,7247,25097] (prices [(127,1/2130706431)] (1/6805124936)) (1/6805124936) [s1053,s1054,s1055,s1056,s1057,s1061] rfl
  · decide +kernel
  · exact addChild n1053 (addChild n1054 (addChild n1055 (addChild n1056 (addChild n1057 (addChild n1061 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1062 : Good 11 s1062 := by
  apply replay (s := s1062) 3348482 219027346 31 [3,5,7,13,17,23,31,47,233] (prices [(16381,1/16774143)] (2/219027345)) (2/219027345) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1067 : Good 11 s1067 := by
  exact enough (by decide +kernel)

private theorem n1068 : Good 11 s1068 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1069 : Good 11 s1069 := by
  apply replay (s := s1069) 22368224 276881107 31 [3,5,7,13,31,47,233,251] (prices [(16381,1/16774143)] (1/138440553)) (1/138440553) [s1070,s1074] rfl
  · decide +kernel
  · exact addChild n1070 (addChild n1074 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1076 : Good 11 s1076 := by
  apply replay (s := s1076) 4007624 100665815 31 [3,5,7,31,47,113,233] (prices [(43,44740844/281464786917141),(16381,1/16774143),(500953,1/32060991)] (1/50332907)) (1/50332907) [s1077] rfl
  · decide +kernel
  · exact addChild n1077 emptyChildren

private theorem n1087 : Good 11 s1087 := by
  exact enough (by decide +kernel)

private theorem n1088 : Good 11 s1088 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1089 : Good 11 s1089 := by
  apply replay (s := s1089) 2195384 338556069 31 [3,5,7,19,31,47,233,1051] (prices [(524287,1/8388591),(699007,1/11184111)] (1/169278034)) (1/169278034) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1091 : Good 11 s1091 := by
  apply replay (s := s1091) 4534952 91049336 31 [3,5,7,13,29,31,37,41,47,233] (prices [(43,67448959/1074399270274980),(127,5973493/46904155974585)] (2/91049335)) (2/91049335) [s1092,s1093,s1095] rfl
  · decide +kernel
  · exact addChild n1092 (addChild n1093 (addChild n1095 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1096 : Good 11 s1096 := by
  apply replay (s := s1096) 2195384 152465440 31 [3,5,7,13,31,41,47,53,233] (prices [(127,311239458391/1837473463896806400),(13183,2348103/5487485258675)] (2/152465439)) (2/152465439) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1098 : Good 11 s1098 := by
  apply replay (s := s1098) 2195384 42666793 31 [3,5,7,31,37,41,47,233] (prices [(127,13057154381/64276122677222400),(13183,907901/2303473433100),(524287,1/8388591)] (1/21333396)) (1/21333396) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1157 : Good 11 s1157 := by
  apply replay (s := s1157) 6647624 182886850 31 [3,5,7,11,13,19,23,29,31,37,47,71,233] (prices [(131071,1/33554175)] (2/182886849)) (2/182886849) [s1158,s1159,s1160] rfl
  · decide +kernel
  · exact addChild n1158 (addChild n1159 (addChild n1160 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1161 : Good 11 s1161 := by
  apply replay (s := s1161) 4194272 57513003 31 [3,5,7,23,31,47,71,233] (prices [(151,25432690/95581174345311),(524287,1/8388591)] (1/28756501)) (1/28756501) [s1162] rfl
  · decide +kernel
  · exact addChild n1162 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1167 : Good 11 s1167 := by
  apply replay (s := s1167) 3528992 365594392 31 [3,5,7,13,17,23,31,47,233] (prices [(151,119648923/405055552781367),(110281,1/28231935),(131071,1/2097135)] (2/365594391)) (2/365594391) [s1168] rfl
  · decide +kernel
  · exact addChild n1168 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1171 : Good 11 s1171 := by
  apply replay (s := s1171) 3528992 37424603 31 [3,5,7,23,29,31,47,233] (prices [(151,15388490/62196151899111),(131071,1/2097135),(3528991,1/14115963)] (1/18712301)) (1/18712301) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1183 : Good 11 s1183 := by
  apply replay (s := s1183) 882254 37450733 31 [3,5,7,13,17,23,31,41,47,233,1447] (prices [(151,15401555/62239577489826),(131071,1/2097135),(524287,1/524286)] (1/18725366)) (1/18725366) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n30 : Good 12 s30 := by
  apply replay (s := s30) 4194272 75262499 31 [3,5,7,13,17,19,29,31,41,47,71,233,379,491,937,1447] (prices [(131071,1/33554175),(524287,1/8388591)] (1/37631249)) (1/37631249) [s31,s32,s33] rfl
  · decide +kernel
  · exact addChild n31 (addChild n32 (addChild n33 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n35 : Good 12 s35 := by
  apply replay (s := s35) 1323368 26929024 31 [3,5,7,13,19,31,41,47,137,233,379,491,937] (prices [(131071,1/2097135)] (2/26929023)) (2/26929023) [s36] rfl
  · decide +kernel
  · exact addChild n36 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n107 : Good 12 s107 := by
  apply replay (s := s107) 4431872 99739791 31 [3,5,7,13,31,47,233,467,881] (fun _ => (1/49869895)) (1/49869895) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n115 : Good 12 s115 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n116 : Good 12 s116 := by
  apply replay (s := s116) 2215904 82931586 31 [3,5,7,11,31,47,53,233,541] (prices [(524287,1/8388591)] (2/82931585)) (2/82931585) [s117] rfl
  · decide +kernel
  · exact addChild n117 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n118 : Good 12 s118 := by
  apply replay (s := s118) 2215904 78186545 31 [3,5,7,29,31,43,47,53,233,541] (prices [(524287,1/8388591)] (1/39093272)) (1/39093272) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n120 : Good 12 s120 := by
  apply replay (s := s120) 2215904 78166532 31 [3,5,7,11,31,43,47,53,233,541,1531] (fun _ => (2/78166531)) (2/78166531) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n124 : Good 12 s124 := by
  apply replay (s := s124) 4194272 44422608 31 [3,5,7,13,17,31,41,43,47,71,233,1307,1447] (prices [(541,1/2215935)] (2/44422607)) (2/44422607) [s125,s126] rfl
  · decide +kernel
  · exact addChild n125 (addChild n126 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n128 : Good 12 s128 := by
  apply replay (s := s128) 4194272 50753226 31 [3,5,7,13,31,43,47,71,137,233,761,1307] (prices [(541,1/2215935),(524287,1/8388591)] (2/50753225)) (2/50753225) [s129,s130] rfl
  · decide +kernel
  · exact addChild n129 (addChild n130 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n133 : Good 12 s133 := by
  apply replay (s := s133) 1048574 10960406 31 [3,5,7,13,31,47,233,1307] (prices [(541,1/2215935),(131071,1/2097135),(1048447,1/1048446)] (2/10960405)) (2/10960405) [s134] rfl
  · decide +kernel
  · exact addChild n134 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n137 : Good 12 s137 := by
  apply replay (s := s137) 1048574 13598562 31 [3,5,7,13,17,31,41,43,47,53,233] (prices [(541,1/2215935),(131071,1/2097135)] (2/13598561)) (2/13598561) [s138] rfl
  · decide +kernel
  · exact addChild n138 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n144 : Good 12 s144 := by
  apply replay (s := s144) 524222 3699687 19 [3,5,11,13,41,43] (fun _ => (1/1849843)) (1/1849843) [s145] rfl
  · decide +kernel
  · exact addChild n145 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n201 : Good 12 s201 := by
  apply replay (s := s201) 1783424 40306260 31 [3,5,7,19,31,47,109,233,331] (prices [(131071,1/2097135)] (2/40306259)) (2/40306259) [s202] rfl
  · decide +kernel
  · exact addChild n202 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n205 : Good 12 s205 := by
  apply replay (s := s205) 1783424 27748965 31 [3,5,7,13,19,31,47,233] (prices [(131071,1/2097135),(524287,1/8388591)] (1/13874482)) (1/13874482) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n207 : Good 12 s207 := by
  apply replay (s := s207) 1783424 21242614 31 [3,5,7,31,47,233] (prices [(131071,1/2097135)] (2/21242613)) (2/21242613) [s208] rfl
  · decide +kernel
  · exact addChild n208 emptyChildren

private theorem n289 : Good 12 s289 := by
  exact enough (by decide +kernel)

private theorem n290 : Good 12 s290 := by
  exact enough (by decide +kernel)

private theorem n291 : Good 12 s291 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n292 : Good 12 s292 := by
  apply replay (s := s292) 2147483648 277847207826 56 [3,5,7,11,13,23,31,97,127,149,223,233,317,431,2351,6361,13367] (prices [(69247,1/4538171391)] (2/277847207825)) (2/277847207825) [s293,s294] rfl
  · decide +kernel
  · exact addChild n293 (addChild n294 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n295 : Good 12 s295 := by
  apply replay (s := s295) 8588877824 91876909161 57 [3,5,7,11,13,23,31,97,127,223,233,317,431,2351,6361,13367] (prices [(69247,1/4538171391)] (1/45938454580)) (1/45938454580) [s296,s297,s298] rfl
  · decide +kernel
  · exact addChild n296 (addChild n297 (addChild n298 emptyChildren))

private theorem n301 : Good 12 s301 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n302 : Good 12 s302 := by
  apply replay (s := s302) 738197504 7177271713 31 [3,5,7,17,19,29,31,43,47,59,101,149,167,233,743,1709,2029] (prices [(11,24362733/22642025429710960),(2215903,1/2269084671)] (1/3588635856)) (1/3588635856) [s303,s304,s305,s306] rfl
  · decide +kernel
  · exact addChild n303 (addChild n304 (addChild n305 (addChild n306 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n308 : Good 12 s308 := by
  apply replay (s := s308) 16777184 736865997 31 [3,5,7,11,13,31,43,47,97,149,233,251,743] (prices [(11,322301353/16996420270021710)] (1/368432998)) (1/368432998) [s309] rfl
  · decide +kernel
  · exact addChild n309 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n313 : Good 12 s313 := by
  apply replay (s := s313) 738197504 7012460502 31 [3,5,7,11,13,17,19,29,31,43,47,167,233,743,1531,1709,2029,6089,31883,33601] (prices [(1048573,1/1073738751),(2215903,1/2269084671)] (2/7012460501)) (2/7012460501) [s314,s315,s316,s317] rfl
  · decide +kernel
  · exact addChild n314 (addChild n315 (addChild n316 (addChild n317 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n318 : Good 12 s318 := by
  apply replay (s := s318) 5766464 106060379 31 [3,5,7,11,31,47,233,1867] (prices [(1924861,1/30797775)] (1/53030189)) (1/53030189) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n325 : Good 12 s325 := by
  apply replay (s := s325) 38273024 301075938 31 [3,5,7,11,13,19,31,41,43,47,233,743,2069] (prices [(11,254938727/6945401865657885),(103,1/27000831)] (2/301075937)) (2/301075937) [s326,s327,s328] rfl
  · decide +kernel
  · exact addChild n326 (addChild n327 (addChild n328 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n329 : Good 12 s329 := by
  apply replay (s := s329) 3289088 124953449 31 [3,5,7,11,19,31,47,233] (prices [(103,13836071/111402871331640)] (1/62476724)) (1/62476724) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n331 : Good 12 s331 := by
  apply replay (s := s331) 3289088 114484944 31 [3,5,7,11,19,29,31,43,47,233] (prices [(103,1/27000831)] (2/114484943)) (2/114484943) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n354 : Good 12 s354 := by
  exact enough (by decide +kernel)

private theorem n355 : Good 12 s355 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n357 : Good 12 s357 := by
  apply replay (s := s357) 141819872 11558638559 31 [3,5,7,13,19,29,47,71,233,269,839,33601] (prices [(11,1/369098751),(67108351,1/268433403)] (1/5779319279)) (1/5779319279) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n370 : Good 12 s370 := by
  exact enough (by decide +kernel)

private theorem n371 : Good 12 s371 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n373 : Good 12 s373 := by
  apply replay (s := s373) 4431872 789370244 31 [3,5,7,29,31,47,233,839,881] (prices [(290047,1/74252031),(4194271,1/16777083),(4431871,1/70909935)] (2/789370243)) (2/789370243) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n377 : Good 12 s377 := by
  apply replay (s := s377) 4194272 190984380 31 [3,5,7,13,19,31,47,61,71,233,743,2069] (prices [(11,161572526211003/3032929030952332890680),(103,160186763/2940931783220232),(541,1/2215935),(131071,1/33554175)] (2/190984379)) (2/190984379) [s378,s383] rfl
  · decide +kernel
  · exact addChild n378 (addChild n383 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n385 : Good 12 s385 := by
  apply replay (s := s385) 2451812 135327017 31 [3,5,7,13,29,31,47,167,233] (prices [(131071,1/2097135),(2451811,1/9807243)] (1/67663508)) (1/67663508) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n394 : Good 12 s394 := by
  apply replay (s := s394) 4194272 51352625 31 [3,5,7,31,47,157,233,1447] (prices [(541,1/2215935),(4194271,1/16777083)] (1/25676312)) (1/25676312) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n398 : Good 12 s398 := by
  exact enough (by decide +kernel)

private theorem n399 : Good 12 s399 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n400 : Good 12 s400 := by
  apply replay (s := s400) 52625408 1399187787 31 [3,5,7,11,13,17,23,31,41,47,61,67,79,137,157,229,233,457,479,761,5197] (prices [(11,63591760/4566773546627163),(73,453212470/172366938879449739)] (1/699593893)) (1/699593893) [s401,s402,s403,s404,s405,s508,s511,s515,s517] rfl
  · decide +kernel
  · exact addChild n401 (addChild n402 (addChild n403 (addChild n404 (addChild n405 (addChild n508 (addChild n511 (addChild n515 (addChild n517 emptyChildren))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n518 : Good 12 s518 := by
  apply replay (s := s518) 67108352 1001254222 31 [3,5,7,11,13,17,23,31,41,47,61,71,137,157,233,269,317,479,683,761,881,4987,5197] (prices [(11,1/369098751),(73,169497125/82230146584912161),(4431871,1/70909935)] (2/1001254221)) (2/1001254221) [s519,s520,s527,s554,s574,s592,s597] rfl
  · decide +kernel
  · exact addChild n519 (addChild n520 (addChild n527 (addChild n554 (addChild n574 (addChild n592 (addChild n597 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n598 : Good 12 s598 := by
  apply replay (s := s598) 9281492 245638949 31 [3,5,7,13,19,31,41,43,71,233,457,761] (prices [(73,1/19136511),(131071,1/33554175)] (1/122819474)) (1/122819474) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n600 : Good 12 s600 := by
  apply replay (s := s600) 4194272 85290574 31 [3,5,7,11,29,31,47,137,157,233,761] (prices [(524287,1/8388591),(4194271,1/16777083)] (2/85290573)) (2/85290573) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n602 : Good 12 s602 := by
  apply replay (s := s602) 4431872 58668044 31 [3,5,7,31,47,137,157,233,457,761] (prices [(524287,1/8388591),(4194271,1/16777083)] (2/58668043)) (2/58668043) [s603] rfl
  · decide +kernel
  · exact addChild n603 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n614 : Good 12 s614 := by
  apply replay (s := s614) 4431872 64869690 31 [3,5,7,31,47,79,137,233,457,479,761] (prices [(240607,1/3849711),(4194271,1/16777083)] (2/64869689)) (2/64869689) [s615] rfl
  · decide +kernel
  · exact addChild n615 emptyChildren

private theorem n622 : Good 12 s622 := by
  exact enough (by decide +kernel)

private theorem n623 : Good 12 s623 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n624 : Good 12 s624 := by
  apply replay (s := s624) 4431872 107775405 31 [3,5,7,17,29,31,47,233,457,1447] (prices [(73,1/19136511),(524287,1/8388591),(4194271,1/16777083)] (1/53887702)) (1/53887702) [s625] rfl
  · decide +kernel
  · exact addChild n625 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n633 : Good 12 s633 := by
  apply replay (s := s633) 4431872 104187205 31 [3,5,7,29,31,47,71,233,881,1447] (prices [(73,1/19136511),(131071,1/33554175),(524287,1/8388591)] (1/52093602)) (1/52093602) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n635 : Good 12 s635 := by
  apply replay (s := s635) 4431872 63104846 31 [3,5,7,17,31,47,233,457,983,1447] (prices [(73,1/19136511),(4194271,1/16777083)] (2/63104845)) (2/63104845) [s636] rfl
  · decide +kernel
  · exact addChild n636 emptyChildren

private theorem n639 : Good 12 s639 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n640 : Good 12 s640 := by
  apply replay (s := s640) 4431872 72088612 31 [3,5,7,17,31,47,137,233,457,761,983] (prices [(73,1/19136511),(524287,1/8388591),(4194271,1/16777083)] (2/72088611)) (2/72088611) [s641] rfl
  · decide +kernel
  · exact addChild n641 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n647 : Good 12 s647 := by
  apply replay (s := s647) 1924862 19374588 31 [3,5,7,31,41,47,233,743,1447] (prices [(541,1/2215935),(131071,1/2097135)] (2/19374587)) (2/19374587) [s648] rfl
  · decide +kernel
  · exact addChild n648 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n654 : Good 12 s654 := by
  apply replay (s := s654) 1048574 14809374 31 [3,5,7,31,41,47,233,983] (prices [(541,1/2215935),(131071,1/2097135),(1048447,1/1048446)] (2/14809373)) (2/14809373) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n660 : Good 12 s660 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n661 : Good 12 s661 := by
  apply replay (s := s661) 37125968 1263956812 31 [3,5,7,17,19,23,29,31,43,47,149,157,233,269,839,881,1447] (prices [(11,1/369098751),(4431871,1/70909935)] (2/1263956811)) (2/1263956811) [s662,s663,s664,s665] rfl
  · decide +kernel
  · exact addChild n662 (addChild n663 (addChild n664 (addChild n665 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n667 : Good 12 s667 := by
  apply replay (s := s667) 9281492 1872363057 31 [3,5,7,11,13,17,19,29,31,43,233,457,839,1447,1699] (prices [(524287,1/8388591)] (1/936181528)) (1/936181528) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n675 : Good 12 s675 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n676 : Good 12 s676 := by
  apply replay (s := s676) 4431872 58675319 31 [3,5,7,23,31,41,47,233,457,1447] (fun _ => (1/29337659)) (1/29337659) [s677] rfl
  · decide +kernel
  · exact addChild n677 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n681 : Good 12 s681 := by
  apply replay (s := s681) 1048574 134575121 31 [3,5,7,11,13,23,31,41,47,137,233,761,983] (prices [(541,1/2215935)] (1/67287560)) (1/67287560) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n701 : Good 12 s701 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n702 : Good 12 s702 := by
  apply replay (s := s702) 33554168 523456109 31 [3,5,7,31,47,157,229,233] (prices [(9343,1/153075711)] (1/261728054)) (1/261728054) [s703] rfl
  · decide +kernel
  · exact addChild n703 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n704 : Good 12 s704 := by
  apply replay (s := s704) 37125968 510688941 31 [3,5,7,17,31,47,233,8629] (prices [(11,33485312/2684936490261675),(9343,1/153075711)] (1/255344470)) (1/255344470) [s705] rfl
  · decide +kernel
  · exact addChild n705 emptyChildren

private theorem n739 : Good 12 s739 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n740 : Good 12 s740 := by
  apply replay (s := s740) 2215904 31204593 31 [3,5,7,19,31,37,41,43,47,113,233,541] (prices [(131071,1/2097135),(292351,1/4677615)] (1/15602296)) (1/15602296) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n742 : Good 12 s742 := by
  apply replay (s := s742) 2215904 19627883 31 [3,5,7,11,31,41,47,79,233,523,541] (prices [(127,8653670/11386831138011),(131071,1/2097135)] (1/9813941)) (1/9813941) [s743] rfl
  · decide +kernel
  · exact addChild n743 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n747 : Good 12 s747 := by
  apply replay (s := s747) 16777184 170456279 31 [3,5,7,13,17,19,31,37,41,47,53,113,233,523,541,739,937,4217] (prices [(73,1/19136511),(16381,1/16774143)] (1/85228139)) (1/85228139) [s748,s749,s757] rfl
  · decide +kernel
  · exact addChild n748 (addChild n749 (addChild n757 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n761 : Good 12 s761 := by
  apply replay (s := s761) 2215904 52191190 31 [3,5,7,11,13,17,19,23,31,37,47,113,233] (prices [(16381,1/16774143),(292351,1/4677615),(524287,1/8388591)] (2/52191189)) (2/52191189) [s762,s763] rfl
  · decide +kernel
  · exact addChild n762 (addChild n763 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n771 : Good 12 s771 := by
  apply replay (s := s771) 4431872 51036304 31 [3,5,7,13,31,37,41,47,71,233,457] (prices [(541,2637341/49551489387720),(16381,1/16774143),(292351,1/4677615),(524287,1/8388591)] (2/51036303)) (2/51036303) [s772,s773,s779] rfl
  · decide +kernel
  · exact addChild n772 (addChild n773 (addChild n779 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n784 : Good 12 s784 := by
  apply replay (s := s784) 524288 15851545 31 [3,5,7,13,19,23,29,31,37,47,233] (prices [(131071,1/2097135),(292351,1/4677615)] (1/7925772)) (1/7925772) [s785] rfl
  · decide +kernel
  · exact addChild n785 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n800 : Good 12 s800 := by
  apply replay (s := s800) 524288 10749303 31 [3,5,7,13,23,29,31,47,233] (prices [(131071,1/2097135),(524287,1/524286)] (1/5374651)) (1/5374651) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n810 : Good 12 s810 := by
  apply replay (s := s810) 2373248 28470054 31 [3,5,7,11,13,29,31,41,47,137,233,937] (prices [(18541,1/4746495),(131071,1/2097135)] (2/28470053)) (2/28470053) [s811,s812,s813,s814] rfl
  · decide +kernel
  · exact addChild n811 (addChild n812 (addChild n813 (addChild n814 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n816 : Good 12 s816 := by
  apply replay (s := s816) 2373248 21551835 31 [3,5,7,13,29,31,37,41,47,233,937,1531] (prices [(18541,1/4746495),(131071,1/2097135),(292351,1/4677615)] (1/10775917)) (1/10775917) [s817,s818,s836] rfl
  · decide +kernel
  · exact addChild n817 (addChild n818 (addChild n836 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n837 : Good 12 s837 := by
  apply replay (s := s837) 1048574 12750315 31 [3,5,7,13,29,31,41,47,233] (prices [(18541,1/1186623),(131071,1/2097135)] (1/6375157)) (1/6375157) [s838,s850] rfl
  · decide +kernel
  · exact addChild n838 (addChild n850 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n852 : Good 12 s852 := by
  apply replay (s := s852) 524288 6959129 31 [3,5,7,13,29,31,37,47,233] (prices [(18541,1/1186623),(69247,1/1107951),(131071,1/2097135)] (1/3479564)) (1/3479564) [s853,s891] rfl
  · decide +kernel
  · exact addChild n853 (addChild n891 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n894 : Good 12 s894 := by
  apply replay (s := s894) 524288 5349796 31 [3,5,7,13,17,29,31,41,47,233] (prices [(18541,1/1186623),(69247,1/1107951),(131071,1/2097135)] (2/5349795)) (2/5349795) [s895] rfl
  · decide +kernel
  · exact addChild n895 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n897 : Good 12 s897 := by
  apply replay (s := s897) 524288 5766037 31 [3,5,7,13,29,31,37,47,233] (prices [(18541,1/1186623),(69247,1/1107951),(131071,1/2097135),(292351,1/2883018),(524287,1/524286)] (1/524223)) (1/2883018) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n900 : Good 12 s900 := by
  apply replay (s := s900) 524288 5516500 31 [3,5,7,13,29,31,37,41,47,233] (prices [(18541,1/1186623)] (2/5516499)) (2/5516499) [s901,s908] rfl
  · decide +kernel
  · exact addChild n901 (addChild n908 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n909 : Good 12 s909 := by
  apply replay (s := s909) 524222 12947458 19 [3,5,7,17,29,41,47] (prices [(18541,1/1186623)] (2/12947457)) (2/12947457) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n942 : Good 12 s942 := by
  exact enough (by decide +kernel)

private theorem n943 : Good 12 s943 := by
  exact enough (by decide +kernel)

private theorem n944 : Good 12 s944 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n945 : Good 12 s945 := by
  apply replay (s := s945) 67108352 505023507 31 [3,5,7,11,233,2609] (prices [(2795521,1/44728335)] (1/252511753)) (1/252511753) [s946] rfl
  · decide +kernel
  · exact addChild n946 emptyChildren

private theorem n948 : Good 12 s948 := by
  exact enough (by decide +kernel)

private theorem n956 : Good 12 s956 := by
  exact enough (by decide +kernel)

private theorem n957 : Good 12 s957 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n958 : Good 12 s958 := by
  apply replay (s := s958) 139407392 2982832599 31 [3,5,7,11,13,17,19,31,37,47,59,71,131,163,233,419,509,569,1033,2609,3821,4999,6229,17957] (prices [(127,242308096/344129076915863211),(5503,1/1442578431),(1048573,1/1073738751),(33554167,1/536866671)] (1/1491416299)) (1/1491416299) [s959,s960,s961,s963] rfl
  · decide +kernel
  · exact addChild n959 (addChild n960 (addChild n961 (addChild n963 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n964 : Good 12 s964 := by
  apply replay (s := s964) 69703694 2469744880 31 [3,5,7,11,13,17,31,71,229,233,419,509,3821,6229,9967,17957] (prices [(1048573,1/1073738751)] (2/2469744879)) (2/2469744879) [s965,s966] rfl
  · decide +kernel
  · exact addChild n965 (addChild n966 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n971 : Good 12 s971 := by
  apply replay (s := s971) 139407392 2273623470 31 [3,5,7,11,13,19,31,59,71,113,131,229,233,569,1033,2609,6229] (prices [(1048573,1/1073738751)] (2/2273623469)) (2/2273623469) [s972] rfl
  · decide +kernel
  · exact addChild n972 emptyChildren

private theorem n976 : Good 12 s976 := by
  exact enough (by decide +kernel)

private theorem n977 : Good 12 s977 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n978 : Good 12 s978 := by
  apply replay (s := s978) 39845888 383742759 31 [3,5,7,17,19,31,233,2609,3821] (prices [(131071,1/33554175),(2795521,1/44728335)] (1/191871379)) (1/191871379) [s979,s981] rfl
  · decide +kernel
  · exact addChild n979 (addChild n981 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n983 : Good 12 s983 := by
  apply replay (s := s983) 16777184 536838152 31 [3,5,7,19,31,71,233,2609] (prices [(19,515981929/5598207827662761),(1397761,1/22364175),(4194271,1/16777083)] (2/536838151)) (2/536838151) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n989 : Good 12 s989 := by
  apply replay (s := s989) 2195384 19266511 31 [3,5,7,31,47,233] (prices [(500953,1/2003811),(1397761,1/1397760)] (1/9633255)) (1/9633255) [s990] rfl
  · decide +kernel
  · exact addChild n990 emptyChildren

private theorem n1018 : Good 12 s1018 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1019 : Good 12 s1019 := by
  apply replay (s := s1019) 67108352 2525671156 31 [3,5,7,19,31,61,71,233,569,2609] (prices [(67108351,1/268433403)] (2/2525671155)) (2/2525671155) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1021 : Good 12 s1021 := by
  apply replay (s := s1021) 67108352 1223372808 31 [3,5,7,13,19,23,31,139,233,2609] (prices [(13393927,1/214302831),(67108351,1/268433403)] (2/1223372807)) (2/1223372807) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1024 : Good 12 s1024 := by
  apply replay (s := s1024) 33554168 13658333133 31 [3,5,7,11,31,43,71,73,229,233,293,457,1381,1583,7247,25097] (fun _ => (1/6829166566)) (1/6829166566) [s1025,s1026,s1027] rfl
  · decide +kernel
  · exact addChild n1025 (addChild n1026 (addChild n1027 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1028 : Good 12 s1028 := by
  apply replay (s := s1028) 159354368 3660102318 31 [3,5,7,11,13,17,19,31,71,113,229,233,457,509,569,743,1381,2609,3821,7247,9967] (prices [(22368223,1/1431566271)] (2/3660102317)) (2/3660102317) [s1029,s1030,s1031,s1032] rfl
  · decide +kernel
  · exact addChild n1029 (addChild n1030 (addChild n1031 (addChild n1032 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1033 : Good 12 s1033 := by
  apply replay (s := s1033) 39845888 1548757659 31 [3,5,7,13,17,19,31,71,229,233,397,509,1483,2609,3821,8237,9967] (fun _ => (1/774378829)) (1/774378829) [s1034,s1035] rfl
  · decide +kernel
  · exact addChild n1034 (addChild n1035 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1037 : Good 12 s1037 := by
  apply replay (s := s1037) 39845888 1548444490 31 [3,5,7,13,17,19,31,71,233,1381,2609,3821,8237] (prices [(19,154343347/13708410546154943),(33554167,1/536866671)] (2/1548444489)) (2/1548444489) [s1038] rfl
  · decide +kernel
  · exact addChild n1038 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1041 : Good 12 s1041 := by
  apply replay (s := s1041) 39845888 1309833173 31 [3,5,7,19,71,113,229,233,1381,2609] (fun _ => (1/654916586)) (1/654916586) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1051 : Good 12 s1051 := by
  apply replay (s := s1051) 3348482 87252395 31 [3,5,7,13,29,31,47,113,233,1733] (prices [(127,36929234/292163027139711),(16381,1/16774143)] (1/43626197)) (1/43626197) [s1052,s1062] rfl
  · decide +kernel
  · exact addChild n1052 (addChild n1062 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1063 : Good 12 s1063 := by
  apply replay (s := s1063) 2195384 41814101 31 [3,5,7,31,47,233,1733] (prices [(127,1923281/3500341939200),(16381,1/16774143),(524287,1/8388591)] (1/20907050)) (1/20907050) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1066 : Good 12 s1066 := by
  apply replay (s := s1066) 4007624 93101840 31 [3,5,7,13,31,47,173,233] (prices [(274423,2/93101839),(500953,1/32060991),(524287,1/8388591),(699007,1/11184111)] (1/16774143)) (2/93101839) [s1067,s1068,s1069] rfl
  · decide +kernel
  · exact addChild n1067 (addChild n1068 (addChild n1069 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1075 : Good 12 s1075 := by
  apply replay (s := s1075) 2195384 140703813 31 [3,5,7,13,31,47,113,233] (prices [(43,125186980708589/761727499657450904120),(127,17750093/1225942464689160),(16381,1/16774143),(500953,1/2003811)] (1/70351906)) (1/70351906) [s1076] rfl
  · decide +kernel
  · exact addChild n1076 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1082 : Good 12 s1082 := by
  apply replay (s := s1082) 2195384 29607039 31 [3,5,7,31,47,113,233] (prices [(43,9211456/82782210869697),(500953,1/2003811),(524287,1/8388591)] (1/14803519)) (1/14803519) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1086 : Good 12 s1086 := by
  apply replay (s := s1086) 2195384 45713290 31 [3,5,7,13,29,31,47,173,233] (prices [(524287,1/8388591),(699007,1/11184111)] (2/45713289)) (2/45713289) [s1087,s1088,s1089] rfl
  · decide +kernel
  · exact addChild n1087 (addChild n1088 (addChild n1089 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1090 : Good 12 s1090 := by
  apply replay (s := s1090) 2195384 32191490 31 [3,5,7,11,29,31,41,47,233] (prices [(127,593104725887/2715743648669004800),(13183,27656539/72993396520275)] (2/32191489)) (2/32191489) [s1091,s1096] rfl
  · decide +kernel
  · exact addChild n1091 (addChild n1096 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1097 : Good 12 s1097 := by
  apply replay (s := s1097) 2195384 28715046 31 [3,5,7,29,31,37,41,47,233] (prices [(127,109454952927/484492662517068800),(13183,4836019/13022129332275),(524287,1/8388591)] (2/28715045)) (2/28715045) [s1098] rfl
  · decide +kernel
  · exact addChild n1098 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1100 : Good 12 s1100 := by
  apply replay (s := s1100) 1048574 84599497 31 [3,5,7,11,13,23,29,31,47,107,173,233,1747] (prices [(19,1/19922943),(16381,1/16774143),(274423,1/1097691),(699007,1/11184111)] (1/42299748)) (1/42299748) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1104 : Good 12 s1104 := by
  apply replay (s := s1104) 1244954 16044945 31 [3,5,7,29,31,37,47,173,233] (prices [(274423,1/1097691)] (1/8022472)) (1/8022472) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1138 : Good 12 s1138 := by
  apply replay (s := s1138) 1048574 27451878 31 [3,5,7,13,31,41,47,71,233] (prices [(131071,1/2097135)] (2/27451877)) (2/27451877) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1151 : Good 12 s1151 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1152 : Good 12 s1152 := by
  apply replay (s := s1152) 6647624 1324839199 31 [3,5,7,29,31,41,47,71,137,233,683,761,4691,5197] (prices [(131071,1/33554175)] (1/662419599)) (1/662419599) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1156 : Good 12 s1156 := by
  apply replay (s := s1156) 2096894 34118328 31 [3,5,7,13,23,29,31,37,47,233] (prices [(151,27470705/113402870584197),(131071,1/2097135),(524287,1/8388591)] (2/34118327)) (2/34118327) [s1157,s1161] rfl
  · decide +kernel
  · exact addChild n1157 (addChild n1161 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1164 : Good 12 s1164 := by
  apply replay (s := s1164) 1048574 34114993 31 [3,5,7,23,31,37,47,233,1531] (prices [(151,1525965/6299543648584),(131071,1/2097135)] (1/17057496)) (1/17057496) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1166 : Good 12 s1166 := by
  apply replay (s := s1166) 3528992 29581809 31 [3,5,7,17,23,31,47,233] (prices [(151,11467093/49162169415144),(131071,1/2097135)] (1/14790904)) (1/14790904) [s1167,s1171] rfl
  · decide +kernel
  · exact addChild n1167 (addChild n1171 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1172 : Good 12 s1172 := by
  apply replay (s := s1172) 2096894 21870326 31 [3,5,7,23,31,47,233] (prices [(151,15222703/72692826808575),(110281,1/1764495),(131071,1/2097135),(524287,1/8388591)] (2/21870325)) (2/21870325) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1182 : Good 12 s1182 := by
  apply replay (s := s1182) 882254 9221548 31 [3,5,7,13,17,23,31,41,43,47,233] (prices [(131071,1/2097135),(524287,1/524286)] (2/9221547)) (2/9221547) [s1183] rfl
  · decide +kernel
  · exact addChild n1183 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n29 : Good 13 s29 := by
  apply replay (s := s29) 524288 43053594 31 [3,5,7,13,17,31,41,47,233,379,937,1447] (prices [(43,3793657/2589802779729),(131071,1/2097135)] (2/43053593)) (2/43053593) [s30] rfl
  · decide +kernel
  · exact addChild n30 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n34 : Good 13 s34 := by
  apply replay (s := s34) 1048574 49199263 31 [3,5,7,13,31,41,47,137,233,379,761,937] (prices [(43,2659772/1808573070997),(131071,1/2097135),(524287,1/8388591)] (1/24599631)) (1/24599631) [s35] rfl
  · decide +kernel
  · exact addChild n35 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n60 : Good 13 s60 := by
  apply replay (s := s60) 1280792 63497764 31 [3,5,7,11,23,31,47,233,337] (prices [(1280791,1/20492655)] (2/63497763)) (2/63497763) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n101 : Good 13 s101 := by
  exact enough (by decide +kernel)

private theorem n102 : Good 13 s102 := by
  exact enough (by decide +kernel)

private theorem n103 : Good 13 s103 := by
  exact enough (by decide +kernel)

private theorem n104 : Good 13 s104 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n106 : Good 13 s106 := by
  apply replay (s := s106) 4431872 56988621 31 [3,5,7,13,17,31,47,233,457,467] (fun _ => (1/28494310)) (1/28494310) [s107] rfl
  · decide +kernel
  · exact addChild n107 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n114 : Good 13 s114 := by
  apply replay (s := s114) 2215904 38935168 31 [3,5,7,11,29,31,47,53,233,541] (prices [(524287,1/8388591)] (2/38935167)) (2/38935167) [s115,s116,s118] rfl
  · decide +kernel
  · exact addChild n115 (addChild n116 (addChild n118 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n119 : Good 13 s119 := by
  apply replay (s := s119) 2215904 38930205 31 [3,5,7,11,31,47,53,233,541,1531] (fun _ => (1/19465102)) (1/19465102) [s120] rfl
  · decide +kernel
  · exact addChild n120 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n123 : Good 13 s123 := by
  apply replay (s := s123) 524288 12984728 31 [3,5,7,11,13,31,43,47,137,233,587,1307] (prices [(541,1/2215935),(131071,1/2097135)] (2/12984727)) (2/12984727) [s124,s128] rfl
  · decide +kernel
  · exact addChild n124 (addChild n128 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n132 : Good 13 s132 := by
  apply replay (s := s132) 1048448 8689443 31 [3,5,7,13,31,43,47,233,1307] (prices [(541,1/2215935),(131071,1/2097135),(524287,1/524286)] (1/4344721)) (1/4344721) [s133] rfl
  · decide +kernel
  · exact addChild n133 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n136 : Good 13 s136 := by
  apply replay (s := s136) 524288 7218236 31 [3,5,7,13,17,31,41,43,47,53,233] (prices [(541,1/2215935),(131071,1/2097135)] (2/7218235)) (2/7218235) [s137] rfl
  · decide +kernel
  · exact addChild n137 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n143 : Good 13 s143 := by
  apply replay (s := s143) 262112 2636458 19 [3,5,7,11,13,41,43] (prices [(8191,1/524223)] (2/2636457)) (2/2636457) [s144] rfl
  · decide +kernel
  · exact addChild n144 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n200 : Good 13 s200 := by
  apply replay (s := s200) 1783424 19209378 31 [3,5,7,13,19,31,47,233,331] (prices [(131071,1/2097135),(524287,1/8388591)] (2/19209377)) (2/19209377) [s201,s205] rfl
  · decide +kernel
  · exact addChild n201 (addChild n205 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n206 : Good 13 s206 := by
  apply replay (s := s206) 1644368 17732329 31 [3,5,7,23,31,47,233,331,743] (prices [(13933,1/891711),(131071,1/2097135)] (1/8866164)) (1/8866164) [s207] rfl
  · decide +kernel
  · exact addChild n207 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n221 : Good 13 s221 := by
  apply replay (s := s221) 146408 1706008 19 [3,5,11,13,19,23,331] (prices [(34303,1/137211)] (2/1706007)) (2/1706007) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n258 : Good 13 s258 := by
  apply replay (s := s258) 2147483648 38322367653 56 [3,5,7,11,23,31,127,223,431,2351,4603,6361,9241,13367,33601] (prices [(69247,1/4538171391)] (1/19161183826)) (1/19161183826) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n265 : Good 13 s265 := by
  exact enough (by decide +kernel)

private theorem n283 : Good 13 s283 := by
  exact enough (by decide +kernel)

private theorem n284 : Good 13 s284 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n288 : Good 13 s288 := by
  apply replay (s := s288) 46137212 1590836628 31 [3,5,7,11,13,29,31,47,83,97,233,251,373,743] (prices [(11,1/369098751)] (2/1590836627)) (2/1590836627) [s289,s290,s291,s292,s295] rfl
  · decide +kernel
  · exact addChild n289 (addChild n290 (addChild n291 (addChild n292 (addChild n295 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n300 : Good 13 s300 := by
  apply replay (s := s300) 2215904 76727533 31 [3,5,7,11,29,31,47,83,97,233,743] (prices [(524287,1/8388591),(1924861,1/30797775)] (1/38363766)) (1/38363766) [s301,s302] rfl
  · decide +kernel
  · exact addChild n301 (addChild n302 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n307 : Good 13 s307 := by
  apply replay (s := s307) 2215904 70171004 31 [3,5,7,11,31,47,83,97,233,743] (prices [(524287,1/8388591)] (2/70171003)) (2/70171003) [s308] rfl
  · decide +kernel
  · exact addChild n308 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n310 : Good 13 s310 := by
  apply replay (s := s310) 2215904 66743675 31 [3,5,7,29,31,43,47,97,233,743] (prices [(524287,1/8388591)] (1/33371837)) (1/33371837) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n312 : Good 13 s312 := by
  apply replay (s := s312) 5766464 76708260 31 [3,5,7,11,29,31,47,83,97,233,743,1531] (prices [(1924861,1/30797775)] (2/76708259)) (2/76708259) [s313,s318] rfl
  · decide +kernel
  · exact addChild n313 (addChild n318 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n319 : Good 13 s319 := by
  apply replay (s := s319) 2215904 66729091 31 [3,5,7,31,43,47,97,233,743,1531] (prices [(11,10160438/32065896814965)] (1/33364545)) (1/33364545) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n321 : Good 13 s321 := by
  apply replay (s := s321) 2215904 36509019 31 [3,5,7,29,31,43,47,233,743,1531] (prices [(11,1182406/4048612787583),(524287,1/8388591)] (1/18254509)) (1/18254509) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n324 : Good 13 s324 := by
  apply replay (s := s324) 3289088 68476750 31 [3,5,7,11,13,19,31,41,47,83,97,233,743,2069] (prices [(73,1/19136511),(103,6023541/54267367070840)] (2/68476749)) (2/68476749) [s325,s329] rfl
  · decide +kernel
  · exact addChild n325 (addChild n329 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n330 : Good 13 s330 := by
  apply replay (s := s330) 3289088 65600375 31 [3,5,7,11,13,19,29,31,41,43,47,233,743,2069] (prices [(11,5906432/83536385985195),(73,1/19136511),(103,1/27000831)] (1/32800187)) (1/32800187) [s331] rfl
  · decide +kernel
  · exact addChild n331 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n333 : Good 13 s333 := by
  apply replay (s := s333) 2215904 36814350 31 [3,5,7,11,19,31,41,43,47,233,743] (prices [(11,33525263/60542779947507),(524287,1/8388591)] (2/36814349)) (2/36814349) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n345 : Good 13 s345 := by
  exact enough (by decide +kernel)

private theorem n346 : Good 13 s346 := by
  exact enough (by decide +kernel)

private theorem n347 : Good 13 s347 := by
  exact enough (by decide +kernel)

private theorem n348 : Good 13 s348 := by
  exact enough (by decide +kernel)

private theorem n349 : Good 13 s349 := by
  exact enough (by decide +kernel)

private theorem n351 : Good 13 s351 := by
  exact enough (by decide +kernel)

private theorem n352 : Good 13 s352 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n353 : Good 13 s353 := by
  apply replay (s := s353) 141819872 6482689648 31 [3,5,7,11,13,19,71,79,233,839,8941] (prices [(8191,481720503/773314688967188480),(4431871,1/1134558975)] (2/6482689647)) (2/6482689647) [s354,s355] rfl
  · decide +kernel
  · exact addChild n354 (addChild n355 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n356 : Good 13 s356 := by
  apply replay (s := s356) 141819872 6883479653 31 [3,5,7,17,19,31,47,71,79,233,269,839,33601] (prices [(11,115228646/12291201920607775),(4431871,1/1134558975),(67108351,1/268433403)] (1/3441739826)) (1/3441739826) [s357] rfl
  · decide +kernel
  · exact addChild n357 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n369 : Good 13 s369 := by
  apply replay (s := s369) 4431872 291229274 31 [3,5,7,11,13,31,47,71,233,457] (prices [(131071,1/33554175),(290047,1/74252031)] (2/291229273)) (2/291229273) [s370,s371] rfl
  · decide +kernel
  · exact addChild n370 (addChild n371 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n372 : Good 13 s372 := by
  apply replay (s := s372) 4431872 97586632 31 [3,5,7,29,31,47,233,457] (prices [(4194271,1/16777083)] (2/97586631)) (2/97586631) [s373] rfl
  · decide +kernel
  · exact addChild n373 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n376 : Good 13 s376 := by
  apply replay (s := s376) 2451812 114043428 31 [3,5,7,19,23,29,31,47,233,569,743,2069] (prices [(11,109275991959459/1811067598034251358840),(103,83245811/1756132836035016),(541,1/2215935),(131071,1/2097135)] (2/114043427)) (2/114043427) [s377,s385] rfl
  · decide +kernel
  · exact addChild n377 (addChild n385 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n386 : Good 13 s386 := by
  apply replay (s := s386) 2096894 27099626 31 [3,5,7,19,31,47,233,743,2069] (prices [(11,285285201952/981557738388919125),(541,1/2215935),(131071,1/2097135),(524287,1/8388591)] (2/27099625)) (2/27099625) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n391 : Good 13 s391 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n392 : Good 13 s392 := by
  apply replay (s := s392) 1737692 138772808 31 [3,5,7,11,29,31,41,47,157,233,1447] (prices [(131071,1/2097135)] (2/138772807)) (2/138772807) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n393 : Good 13 s393 := by
  apply replay (s := s393) 4194272 38044212 31 [3,5,7,31,41,47,71,157,233,1447] (prices [(541,1/2215935)] (2/38044211)) (2/38044211) [s394] rfl
  · decide +kernel
  · exact addChild n394 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n395 : Good 13 s395 := by
  apply replay (s := s395) 4194272 40584520 31 [3,5,7,31,47,157,233,1447] (prices [(11,10434343/62780801208885),(73,1/19136511),(541,1/2215935),(4194271,1/16777083)] (2/40584519)) (2/40584519) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n397 : Good 13 s397 := by
  apply replay (s := s397) 9281492 166308238 31 [3,5,7,11,13,17,31,41,47,61,71,79,137,157,233,457,479,743,761] (prices [(11,8344358237617/202597794030638947122),(73,1/19136511),(131071,1/33554175),(210943,415297/32742225863802)] (2/166308237)) (2/166308237) [s398,s399,s400,s518,s598] rfl
  · decide +kernel
  · exact addChild n398 (addChild n399 (addChild n400 (addChild n518 (addChild n598 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n599 : Good 13 s599 := by
  apply replay (s := s599) 4194272 53947228 31 [3,5,7,13,29,31,47,71,137,157,233,761] (prices [(524287,1/8388591)] (2/53947227)) (2/53947227) [s600] rfl
  · decide +kernel
  · exact addChild n600 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n601 : Good 13 s601 := by
  apply replay (s := s601) 4194272 43467753 31 [3,5,7,31,47,71,137,157,233,761] (prices [(541,1/2215935),(524287,1/8388591)] (1/21733876)) (1/21733876) [s602] rfl
  · decide +kernel
  · exact addChild n602 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n604 : Good 13 s604 := by
  apply replay (s := s604) 4194272 45646463 31 [3,5,7,31,47,137,157,233,761] (prices [(11,1069558/6230399714535),(73,1/19136511),(541,1/2215935),(524287,1/8388591),(4194271,1/16777083)] (1/22823231)) (1/22823231) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n607 : Good 13 s607 := by
  apply replay (s := s607) 1048574 14368018 31 [3,5,7,11,31,41,47,233,743] (prices [(11,344542309564/614728916662363695),(541,1/2215935),(131071,1/2097135),(1048447,1/1048446)] (2/14368017)) (2/14368017) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n611 : Good 13 s611 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n613 : Good 13 s613 := by
  apply replay (s := s613) 4194272 140344139 31 [3,5,7,13,31,41,47,61,71,137,233,479,743,761] (prices [(11,47103464/1618771741793745),(541,1/2215935),(131071,1/33554175),(240607,1/3849711)] (1/70172069)) (1/70172069) [s614] rfl
  · decide +kernel
  · exact addChild n614 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n621 : Good 13 s621 := by
  apply replay (s := s621) 4431872 65620835 31 [3,5,7,13,17,31,41,47,71,233,457,1447] (prices [(73,1/19136511),(524287,1/8388591)] (1/32810417)) (1/32810417) [s622,s623,s624,s633] rfl
  · decide +kernel
  · exact addChild n622 (addChild n623 (addChild n624 (addChild n633 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n634 : Good 13 s634 := by
  apply replay (s := s634) 4194272 44133254 31 [3,5,7,13,17,31,41,47,71,233,983,1447] (prices [(73,1/19136511),(541,1/2215935)] (2/44133253)) (2/44133253) [s635] rfl
  · decide +kernel
  · exact addChild n635 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n638 : Good 13 s638 := by
  apply replay (s := s638) 4194272 50422736 31 [3,5,7,13,31,41,47,71,137,233,761,983] (prices [(73,1/19136511),(541,1/2215935),(524287,1/8388591)] (2/50422735)) (2/50422735) [s639,s640] rfl
  · decide +kernel
  · exact addChild n639 (addChild n640 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n642 : Good 13 s642 := by
  apply replay (s := s642) 1048574 25584028 31 [3,5,7,13,31,41,47,137,233] (prices [(541,1/2215935),(131071,1/2097135)] (2/25584027)) (2/25584027) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n646 : Good 13 s646 := by
  apply replay (s := s646) 1048574 13252782 31 [3,5,7,13,17,31,41,47,233,743] (prices [(541,1/2215935),(131071,1/2097135),(962431,1/962430)] (2/13252781)) (2/13252781) [s647] rfl
  · decide +kernel
  · exact addChild n647 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n653 : Good 13 s653 := by
  apply replay (s := s653) 1048574 10944914 31 [3,5,7,13,31,41,47,233,983] (prices [(541,1/2215935),(131071,1/2097135),(1048447,1/1048446)] (2/10944913)) (2/10944913) [s654] rfl
  · decide +kernel
  · exact addChild n654 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n659 : Good 13 s659 := by
  apply replay (s := s659) 9281492 466408975 31 [3,5,7,11,17,23,29,31,41,47,79,157,233,457,743,839,1447] (prices [(11,73890542/896504977715769),(524287,1/8388591)] (1/233204487)) (1/233204487) [s660,s661,s667] rfl
  · decide +kernel
  · exact addChild n660 (addChild n661 (addChild n667 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n669 : Good 13 s669 := by
  apply replay (s := s669) 1048574 33025148 31 [3,5,7,11,13,23,31,47,137,157,233,743] (prices [(11,23743657/153261285814515),(541,1/2215935)] (2/33025147)) (2/33025147) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n674 : Good 13 s674 := by
  apply replay (s := s674) 1048574 22578045 31 [3,5,7,17,23,31,41,47,233,1447] (prices [(541,1/2215935),(524287,1/8388591)] (1/11289022)) (1/11289022) [s675,s676] rfl
  · decide +kernel
  · exact addChild n675 (addChild n676 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n678 : Good 13 s678 := by
  apply replay (s := s678) 580094 17304346 31 [3,5,7,17,23,31,41,47,233,983,1447] (prices [(541,1/2215935)] (2/17304345)) (2/17304345) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n680 : Good 13 s680 := by
  apply replay (s := s680) 1048574 20185607 31 [3,5,7,13,23,31,47,137,233,983] (prices [(541,1/2215935),(524287,1/8388591)] (1/10092803)) (1/10092803) [s681] rfl
  · decide +kernel
  · exact addChild n681 emptyChildren

private theorem n698 : Good 13 s698 := by
  exact enough (by decide +kernel)

private theorem n699 : Good 13 s699 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n700 : Good 13 s700 := by
  apply replay (s := s700) 33554168 355917396 31 [3,5,7,19,23,31,47,157,229,233,347,937] (prices [(11,318791429/6606888552789285),(9343,1/153075711)] (2/355917395)) (2/355917395) [s701,s702,s704] rfl
  · decide +kernel
  · exact addChild n701 (addChild n702 (addChild n704 emptyChildren))

private theorem n707 : Good 13 s707 := by
  exact enough (by decide +kernel)

private theorem n708 : Good 13 s708 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n710 : Good 13 s710 := by
  apply replay (s := s710) 1048574 18047820 31 [3,5,7,19,31,41,47,233,331,569,937] (prices [(11,6773645903822/6346498214705307695),(9343,10349189/69471740393985),(131071,1/2097135)] (2/18047819)) (2/18047819) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n715 : Good 13 s715 := by
  apply replay (s := s715) 580094 6706287 31 [3,5,7,13,31,47,233,331,983] (prices [(69247,1/1107951),(131071,1/2097135),(524287,1/524286)] (1/3353143)) (1/3353143) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n736 : Good 13 s736 := by
  exact enough (by decide +kernel)

private theorem n737 : Good 13 s737 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n738 : Good 13 s738 := by
  apply replay (s := s738) 2215904 23079430 31 [3,5,7,13,17,19,31,37,41,47,113,233,241,523,541] (prices [(131071,1/2097135),(292351,1/4677615)] (2/23079429)) (2/23079429) [s739,s740] rfl
  · decide +kernel
  · exact addChild n739 (addChild n740 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n741 : Good 13 s741 := by
  apply replay (s := s741) 1048574 13861804 31 [3,5,7,13,17,31,41,47,79,233,523] (prices [(127,3847087/5361149342871),(69247,1/1107951),(131071,1/2097135)] (2/13861803)) (2/13861803) [s742] rfl
  · decide +kernel
  · exact addChild n742 emptyChildren

private theorem n745 : Good 13 s745 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n746 : Good 13 s746 := by
  apply replay (s := s746) 524288 16339775 31 [3,5,7,13,17,19,31,37,41,47,113,233,241,523] (prices [(292351,1/4677615)] (1/8169887)) (1/8169887) [s747] rfl
  · decide +kernel
  · exact addChild n747 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n758 : Good 13 s758 := by
  apply replay (s := s758) 524288 10943321 31 [3,5,7,17,31,41,47,79,233,523] (prices [(127,4311389/6348608419860),(524287,1/524286)] (1/5471660)) (1/5471660) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n760 : Good 13 s760 := by
  apply replay (s := s760) 524288 13090180 31 [3,5,7,13,17,19,23,31,37,47,113,233] (prices [(69247,1/1107951),(292351,1/4677615)] (2/13090179)) (2/13090179) [s761] rfl
  · decide +kernel
  · exact addChild n761 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n766 : Good 13 s766 := by
  apply replay (s := s766) 524288 28660520 31 [3,5,7,11,17,23,31,47,233] (prices [(127,26339977/33253969040649),(69247,1/1107951),(524287,1/524286)] (2/28660519)) (2/28660519) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n770 : Good 13 s770 := by
  apply replay (s := s770) 524288 13005820 31 [3,5,7,13,19,31,37,47,233] (prices [(541,1/2215935),(131071,1/2097135),(292351,1/4677615)] (2/13005819)) (2/13005819) [s771] rfl
  · decide +kernel
  · exact addChild n771 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n780 : Good 13 s780 := by
  apply replay (s := s780) 524288 9514098 31 [3,5,7,13,31,47,53,233] (prices [(541,1/2215935),(131071,1/2097135),(524287,1/524286)] (2/9514097)) (2/9514097) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n783 : Good 13 s783 := by
  apply replay (s := s783) 524288 6218339 31 [3,5,7,11,13,19,23,29,31,47,233] (prices [(131071,1/2097135)] (1/3109169)) (1/3109169) [s784,s800] rfl
  · decide +kernel
  · exact addChild n784 (addChild n800 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n801 : Good 13 s801 := by
  apply replay (s := s801) 292352 3934019 19 [3,5,13,19,29,37,41,233] (fun _ => (1/1967009)) (1/1967009) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n803 : Good 13 s803 := by
  apply replay (s := s803) 292352 4217075 19 [3,5,7,13,17,19,23,37,233] (prices [(131071,1/2097135)] (1/2108537)) (1/2108537) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n809 : Good 13 s809 := by
  apply replay (s := s809) 524288 6938222 31 [3,5,7,11,13,23,29,31,41,47,233] (prices [(8191,1/524223),(18541,1/1186623),(131071,1/2097135)] (2/6938221)) (2/6938221) [s810,s816,s837] rfl
  · decide +kernel
  · exact addChild n810 (addChild n816 (addChild n837 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n851 : Good 13 s851 := by
  apply replay (s := s851) 524222 12426209 19 [3,5,7,11,13,29,47,137] (prices [(18541,1/1186623),(69247,1/1107951),(131071,1/2097135)] (1/6213104)) (1/6213104) [s852,s894] rfl
  · decide +kernel
  · exact addChild n852 (addChild n894 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n896 : Good 13 s896 := by
  apply replay (s := s896) 524288 3957258 31 [3,5,7,13,29,31,37,47,233] (prices [(8191,1/524223),(18541,1/1186623),(69247,1/1107951)] (2/3957257)) (2/3957257) [s897] rfl
  · decide +kernel
  · exact addChild n897 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n899 : Good 13 s899 := by
  apply replay (s := s899) 524222 3386484 19 [3,5,13,29,41,47] (prices [(18541,1/1186623)] (2/3386483)) (2/3386483) [s900,s909] rfl
  · decide +kernel
  · exact addChild n900 (addChild n909 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n910 : Good 13 s910 := by
  apply replay (s := s910) 292352 9726183 19 [3,5,13,29,37,41] (prices [(18541,1/1186623),(138493,1/4863091),(292351,1/4677615)] (1/524223)) (1/4863091) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n912 : Good 13 s912 := by
  apply replay (s := s912) 292352 2369908 19 [3,5,13,29,37] (prices [(69247,1/1107951),(262111,1/262110)] (2/2369907)) (2/2369907) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n941 : Good 13 s941 := by
  apply replay (s := s941) 64121984 400008267 31 [3,5,7,31,47,71,83,233,2609] (prices [(131071,1/33554175),(2795521,1/44728335)] (1/200004133)) (1/200004133) [s942,s943,s944,s945] rfl
  · decide +kernel
  · exact addChild n942 (addChild n943 (addChild n944 (addChild n945 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n947 : Good 13 s947 := by
  apply replay (s := s947) 4194272 163765285 31 [3,5,7,31,47,71,83,233,251,2609] (prices [(131071,1/33554175),(1397761,1/22364175)] (1/81882642)) (1/81882642) [s948] rfl
  · decide +kernel
  · exact addChild n948 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n949 : Good 13 s949 := by
  apply replay (s := s949) 4194272 154405962 31 [3,5,7,31,47,83,233,2609] (prices [(500953,1/32060991),(1397761,1/22364175),(4194271,1/16777083)] (2/154405961)) (2/154405961) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n953 : Good 13 s953 := by
  exact enough (by decide +kernel)

private theorem n954 : Good 13 s954 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n955 : Good 13 s955 := by
  apply replay (s := s955) 39845888 1002475280 31 [3,5,7,11,13,17,29,31,43,47,59,71,83,107,113,229,233,241,439,1033,2609,3821,4999,6229,9967] (prices [(19,1105916/246820574883915),(127,863067889/69876231092455905)] (2/1002475279)) (2/1002475279) [s956,s957,s958,s964,s971] rfl
  · decide +kernel
  · exact addChild n956 (addChild n957 (addChild n958 (addChild n964 (addChild n971 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n973 : Good 13 s973 := by
  apply replay (s := s973) 13393928 191709896 31 [3,5,7,13,19,31,71,233,2609] (prices [(19,170853673/1999172064858345),(131071,1/33554175)] (2/191709895)) (2/191709895) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n975 : Good 13 s975 := by
  apply replay (s := s975) 16777184 1953110135 31 [3,5,7,13,19,31,47,71,83,107,233,569,1747,2609] (prices [(19,966126956/10183624636288437),(131071,1/33554175),(2795521,1/44728335)] (1/976555067)) (1/976555067) [s976,s977,s978] rfl
  · decide +kernel
  · exact addChild n976 (addChild n977 (addChild n978 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n982 : Good 13 s982 := by
  apply replay (s := s982) 16777184 141274963 31 [3,5,7,13,31,47,83,107,233,2609] (prices [(19,6689930/81846165847599),(1397761,1/22364175),(4194271,1/16777083)] (1/70637481)) (1/70637481) [s983] rfl
  · decide +kernel
  · exact addChild n983 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n988 : Good 13 s988 := by
  apply replay (s := s988) 1397762 15401308 31 [3,5,7,31,47,233] (prices [(274423,1/1097691),(500953,1/2003811)] (2/15401307)) (2/15401307) [s989] rfl
  · decide +kernel
  · exact addChild n989 emptyChildren

private theorem n1012 : Good 13 s1012 := by
  exact enough (by decide +kernel)

private theorem n1013 : Good 13 s1013 := by
  exact enough (by decide +kernel)

private theorem n1014 : Good 13 s1014 := by
  exact enough (by decide +kernel)

private theorem n1015 : Good 13 s1015 := by
  exact enough (by decide +kernel)

private theorem n1016 : Good 13 s1016 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1017 : Good 13 s1017 := by
  apply replay (s := s1017) 67108352 1217011285 31 [3,5,7,11,19,31,61,71,233,2609,8941] (fun _ => (1/608505642)) (1/608505642) [s1018,s1019] rfl
  · decide +kernel
  · exact addChild n1018 (addChild n1019 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1020 : Good 13 s1020 := by
  apply replay (s := s1020) 67108352 804399736 31 [3,5,7,11,13,19,23,31,41,53,71,139,233,607,1213,2609] (prices [(13393927,1/214302831)] (2/804399735)) (2/804399735) [s1021] rfl
  · decide +kernel
  · exact addChild n1021 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1023 : Good 13 s1023 := by
  apply replay (s := s1023) 39845888 718972750 31 [3,5,7,13,17,31,47,71,83,107,229,233,1381,1747,2609,3821,8237] (prices [(19,186539461/19095241098028689)] (2/718972749)) (2/718972749) [s1024,s1028,s1033,s1037,s1041] rfl
  · decide +kernel
  · exact addChild n1024 (addChild n1028 (addChild n1033 (addChild n1037 (addChild n1041 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1042 : Good 13 s1042 := by
  apply replay (s := s1042) 20856224 142213982 31 [3,5,7,31,233] (prices [(16381,1/16774143),(131071,1/33554175),(699007,1/11184111)] (2/142213981)) (2/142213981) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n1045 : Good 13 s1045 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1046 : Good 13 s1046 := by
  apply replay (s := s1046) 2195384 68854094 31 [3,5,7,31,47,233] (prices [(16381,1/16774143)] (2/68854093)) (2/68854093) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1050 : Good 13 s1050 := by
  apply replay (s := s1050) 2195384 28326289 31 [3,5,7,17,29,31,47,233,1733] (prices [(127,173457/329340308480),(524287,1/8388591)] (1/14163144)) (1/14163144) [s1051,s1063] rfl
  · decide +kernel
  · exact addChild n1051 (addChild n1063 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1065 : Good 13 s1065 := by
  apply replay (s := s1065) 2195384 22141889 31 [3,5,7,17,31,47,113,233] (prices [(500953,1/2003811),(524287,1/8388591)] (1/11070944)) (1/11070944) [s1066,s1075,s1082] rfl
  · decide +kernel
  · exact addChild n1066 (addChild n1075 (addChild n1082 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1083 : Good 13 s1083 := by
  apply replay (s := s1083) 699008 13138992 31 [3,5,7,31,47,173,233] (prices [(274423,1/1097691),(500953,1/2003811)] (2/13138991)) (2/13138991) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1085 : Good 13 s1085 := by
  apply replay (s := s1085) 1244954 18212951 31 [3,5,7,11,17,29,31,47,233] (prices [(127,46722931/175598155457536),(13183,7816/23598519315),(274423,1/1097691),(524287,1/8388591)] (1/9106475)) (1/9106475) [s1086,s1090,s1097] rfl
  · decide +kernel
  · exact addChild n1086 (addChild n1090 (addChild n1097 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1099 : Good 13 s1099 := by
  apply replay (s := s1099) 1048574 16862533 31 [3,5,7,11,13,23,29,31,47,107,173,233] (prices [(274423,1/1097691),(524287,1/8388591)] (1/8431266)) (1/8431266) [s1100] rfl
  · decide +kernel
  · exact addChild n1100 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1101 : Good 13 s1101 := by
  apply replay (s := s1101) 1048574 15794767 31 [3,5,7,11,13,17,23,29,31,47,113,233] (prices [(19,1516984/8809349096691),(127,188473363289/666240313498905600),(13183,1876636/5969039505975),(274423,1/1097691)] (1/7897383)) (1/7897383) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1103 : Good 13 s1103 := by
  apply replay (s := s1103) 1244954 11223392 31 [3,5,7,29,31,47,173,233] (prices [(274423,1/1097691)] (2/11223391)) (2/11223391) [s1104] rfl
  · decide +kernel
  · exact addChild n1104 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1108 : Good 13 s1108 := by
  apply replay (s := s1108) 699008 8706626 31 [3,5,7,31,47,83,173,233] (prices [(500953,1/2003811),(524287,1/524286)] (2/8706625)) (2/8706625) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1111 : Good 13 s1111 := by
  apply replay (s := s1111) 699008 23811495 31 [3,5,7,29,31,47,83,173,233] (prices [(524287,1/524286),(622477,1/622476),(699007,1/11184111)] (1/11905747)) (1/11905747) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1134 : Good 13 s1134 := by
  apply replay (s := s1134) 1048574 30616871 31 [3,5,7,13,31,47,71,179,233,1973] (prices [(131071,1/2097135),(283111,1/4529775)] (1/15308435)) (1/15308435) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1137 : Good 13 s1137 := by
  apply replay (s := s1137) 1048574 15704693 31 [3,5,7,13,31,47,71,233] (prices [(131071,1/2097135)] (1/7852346)) (1/7852346) [s1138] rfl
  · decide +kernel
  · exact addChild n1138 emptyChildren

private theorem n1148 : Good 13 s1148 := by
  exact enough (by decide +kernel)

private theorem n1149 : Good 13 s1149 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1150 : Good 13 s1150 := by
  apply replay (s := s1150) 6647624 160283969 31 [3,5,7,11,13,19,23,31,37,41,47,71,137,233,761,2053] (prices [(131071,1/33554175)] (1/80141984)) (1/80141984) [s1151,s1152] rfl
  · decide +kernel
  · exact addChild n1151 (addChild n1152 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1153 : Good 13 s1153 := by
  apply replay (s := s1153) 3528992 32757316 31 [3,7,23,31,47,137,233] (prices [(151,2901077/12097680436385),(131071,1/2097135),(3528991,1/14115963)] (2/32757315)) (2/32757315) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1155 : Good 13 s1155 := by
  apply replay (s := s1155) 1048574 18813083 31 [3,5,7,13,23,31,37,47,233,1531] (prices [(151,6082730/31265564447751),(131071,1/2097135),(524287,1/8388591)] (1/9406541)) (1/9406541) [s1156,s1164] rfl
  · decide +kernel
  · exact addChild n1156 (addChild n1164 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1165 : Good 13 s1165 := by
  apply replay (s := s1165) 2096894 17347128 31 [3,5,7,13,23,31,47,233] (prices [(151,10699505/57658571540997),(110281,1/1764495),(131071,1/2097135),(524287,1/8388591)] (2/17347127)) (2/17347127) [s1166,s1172] rfl
  · decide +kernel
  · exact addChild n1166 (addChild n1172 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1173 : Good 13 s1173 := by
  apply replay (s := s1173) 1048574 17346266 31 [3,5,7,23,31,47,233,1531] (prices [(151,10698643/57655706415915),(110281,1/1764495),(131071,1/2097135)] (2/17346265)) (2/17346265) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1177 : Good 13 s1177 := by
  apply replay (s := s1177) 524288 20324022 31 [3,5,7,17,23,31,41,43,47,233,1447] (prices [(151,13676399/67553204564031),(110281,1/441123),(524287,1/524286)] (2/20324021)) (2/20324021) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1181 : Good 13 s1181 := by
  apply replay (s := s1181) 524288 5604478 31 [3,5,7,13,17,23,31,41,43,47,233] (prices [(131071,1/2097135),(441127,1/441126)] (2/5604477)) (2/5604477) [s1182] rfl
  · decide +kernel
  · exact addChild n1182 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1184 : Good 13 s1184 := by
  apply replay (s := s1184) 524288 6404871 31 [3,5,7,13,23,31,43,47,233] (prices [(131071,1/2097135),(441127,1/441126),(524287,1/524286)] (1/3202435)) (1/3202435) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n28 : Good 14 s28 := by
  apply replay (s := s28) 524288 8052633 31 [3,5,7,11,13,31,41,47,233,379] (prices [(43,3364633/2664144849828),(131071,1/2097135)] (1/4026316)) (1/4026316) [s29,s34] rfl
  · decide +kernel
  · exact addChild n29 (addChild n34 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n39 : Good 14 s39 := by
  apply replay (s := s39) 524288 19187062 31 [3,5,7,13,31,41,47,233,379,937] (prices [(43,1984855/1410639120407),(8191,1/524223),(131071,1/2097135),(524287,1/524286)] (2/19187061)) (2/19187061) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n41 : Good 14 s41 := by
  apply replay (s := s41) 524222 3623439 19 [3,5,7,13,17,379] (prices [(43,1150036/1198783663077),(69247,1/1107951)] (1/1811719)) (1/1811719) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n59 : Good 14 s59 := by
  apply replay (s := s59) 1280792 25543192 31 [3,5,7,23,31,47,233,337] (fun _ => (2/25543191)) (2/25543191) [s60] rfl
  · decide +kernel
  · exact addChild n60 emptyChildren

private theorem n85 : Good 14 s85 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n86 : Good 14 s86 := by
  apply replay (s := s86) 3940352 77249921 31 [3,5,7,17,31,43,47,101,233,283] (prices [(16381,1/16774143),(524287,1/8388591)] (1/38624960)) (1/38624960) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n95 : Good 14 s95 := by
  exact enough (by decide +kernel)

private theorem n96 : Good 14 s96 := by
  exact enough (by decide +kernel)

private theorem n97 : Good 14 s97 := by
  exact enough (by decide +kernel)

private theorem n98 : Good 14 s98 := by
  exact enough (by decide +kernel)

private theorem n99 : Good 14 s99 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n100 : Good 14 s100 := by
  apply replay (s := s100) 16777184 703408565 31 [3,5,7,11,13,17,31,41,43,47,59,89,229,233,457,467,953,1531] (prices [(61561,1/252153855)] (1/351704282)) (1/351704282) [s101,s102,s103,s104] rfl
  · decide +kernel
  · exact addChild n101 (addChild n102 (addChild n103 (addChild n104 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n105 : Good 14 s105 := by
  apply replay (s := s105) 2096894 29900836 31 [3,5,7,13,31,47,59,233] (prices [(541,1/2215935)] (2/29900835)) (2/29900835) [s106] rfl
  · decide +kernel
  · exact addChild n106 emptyChildren

private theorem n109 : Good 14 s109 := by
  exact enough (by decide +kernel)

private theorem n110 : Good 14 s110 := by
  exact enough (by decide +kernel)

private theorem n111 : Good 14 s111 := by
  exact enough (by decide +kernel)

private theorem n112 : Good 14 s112 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n113 : Good 14 s113 := by
  apply replay (s := s113) 1048574 18891143 31 [3,5,7,31,43,47,53,233,541,1531] (prices [(69247,1/1107951),(524287,1/8388591)] (1/9445571)) (1/9445571) [s114,s119] rfl
  · decide +kernel
  · exact addChild n114 (addChild n119 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n122 : Good 14 s122 := by
  apply replay (s := s122) 524288 5375827 31 [3,5,7,11,13,31,43,47,233,587] (prices [(541,1/2215935),(8191,1/524223),(131071,1/2097135)] (1/2687913)) (1/2687913) [s123,s132] rfl
  · decide +kernel
  · exact addChild n123 (addChild n132 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n135 : Good 14 s135 := by
  apply replay (s := s135) 524222 15540798 19 [3,5,7,11,13,31,43,53,137] (prices [(541,1/2215935),(131071,1/2097135)] (2/15540797)) (2/15540797) [s136] rfl
  · decide +kernel
  · exact addChild n136 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n142 : Good 14 s142 := by
  apply replay (s := s142) 138494 1707666 19 [3,5,7,11,13,43] (prices [(8191,1/131055)] (2/1707665)) (2/1707665) [s143] rfl
  · decide +kernel
  · exact addChild n143 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n146 : Good 14 s146 := by
  apply replay (s := s146) 138494 1435086 19 [3,5,7,41,43] (prices [(8191,1/131055)] (2/1435085)) (2/1435085) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n148 : Good 14 s148 := by
  apply replay (s := s148) 138494 1635751 19 [3,5,11,13,41,43] (prices [(8191,1/131055),(15391,1/246255)] (1/817875)) (1/817875) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n199 : Good 14 s199 := by
  apply replay (s := s199) 1048574 37389690 31 [3,5,7,13,19,31,43,47,233,331] (prices [(9343,2/37389689),(13933,1/891711),(16381,1/16774143),(131071,1/2097135),(524287,1/8388591)] (35745323/30741166671087)) (2/37389689) [s200,s206] rfl
  · decide +kernel
  · exact addChild n200 (addChild n206 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n220 : Good 14 s220 := by
  apply replay (s := s220) 146408 1279903 19 [3,5,11,13,19,271,331] (prices [(34303,1/137211)] (1/639951)) (1/639951) [s221] rfl
  · decide +kernel
  · exact addChild n221 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n257 : Good 14 s257 := by
  apply replay (s := s257) 2147483648 21755430830 56 [3,5,7,11,19,23,31,43,97,127,223,233,431,1699,2351,2633,4603,6361,13367,33601] (prices [(69247,1/4538171391)] (2/21755430829)) (2/21755430829) [s258] rfl
  · decide +kernel
  · exact addChild n258 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n264 : Good 14 s264 := by
  apply replay (s := s264) 7699424 263135456 31 [3,5,7,23,31,43,47,233,1867] (fun _ => (2/263135455)) (2/263135455) [s265] rfl
  · decide +kernel
  · exact addChild n265 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n266 : Good 14 s266 := by
  apply replay (s := s266) 7699424 216536525 31 [3,5,7,11,31,43,47,233,1531] (prices [(7699423,1/30797691)] (1/108268262)) (1/108268262) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n272 : Good 14 s272 := by
  exact enough (by decide +kernel)

private theorem n273 : Good 14 s273 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n274 : Good 14 s274 := by
  apply replay (s := s274) 677551424 1239275272 31 [3] (fun _ => (2/1239275271)) (2/1239275271) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n276 : Good 14 s276 := by
  apply replay (s := s276) 3289088 98243074 31 [3,5,7,19,31,43,47,137,233,761] (prices [(103,1/27000831)] (2/98243073)) (2/98243073) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n281 : Good 14 s281 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n282 : Good 14 s282 := by
  apply replay (s := s282) 42346862 3901392015 31 [3,5,7,11,29,31,41,43,47,53,233,15919] (prices [(73,1303652332/1262185513177105725),(290047,1/74252031)] (1/1950696007)) (1/1950696007) [s283,s284] rfl
  · decide +kernel
  · exact addChild n283 (addChild n284 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n287 : Good 14 s287 := by
  apply replay (s := s287) 2215904 35872524 31 [3,5,7,11,29,31,47,83,97,233,743] (prices [(524287,1/8388591)] (2/35872523)) (2/35872523) [s288,s300,s307,s310] rfl
  · decide +kernel
  · exact addChild n288 (addChild n300 (addChild n307 (addChild n310 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n311 : Good 14 s311 := by
  apply replay (s := s311) 2215904 35868310 31 [3,5,7,11,31,47,97,233,743,1531] (prices [(11,10033949/34472206808793)] (2/35868309)) (2/35868309) [s312,s319] rfl
  · decide +kernel
  · exact addChild n312 (addChild n319 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n320 : Good 14 s320 := by
  apply replay (s := s320) 2215904 24823578 31 [3,5,7,29,31,47,97,233,743,1531] (prices [(11,19057115/71572106737287),(524287,1/8388591)] (2/24823577)) (2/24823577) [s321] rfl
  · decide +kernel
  · exact addChild n321 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n323 : Good 14 s323 := by
  apply replay (s := s323) 2215904 37699025 31 [3,5,7,11,13,19,29,31,41,47,97,233,569,743] (prices [(11,17204969/30998833013016),(103,732317/8402688335580)] (1/18849512)) (1/18849512) [s324,s330] rfl
  · decide +kernel
  · exact addChild n324 (addChild n330 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n332 : Good 14 s332 := by
  apply replay (s := s332) 2215904 26010924 31 [3,5,7,13,19,31,41,47,97,233,743] (prices [(11,22721837/42776081343189),(524287,1/8388591)] (2/26010923)) (2/26010923) [s333] rfl
  · decide +kernel
  · exact addChild n333 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n337 : Good 14 s337 := by
  apply replay (s := s337) 1924862 12693001 31 [3,5,7,29,31,47,233,743] (prices [(69247,1/1107951),(1048447,1/1048446)] (1/6346500)) (1/6346500) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n341 : Good 14 s341 := by
  exact enough (by decide +kernel)

private theorem n342 : Good 14 s342 := by
  exact enough (by decide +kernel)

private theorem n343 : Good 14 s343 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n344 : Good 14 s344 := by
  apply replay (s := s344) 37125968 2045805281 31 [3,5,7,11,13,17,19,31,47,79,157,179,229,233,269,457,839,953,1531] (prices [(11,1/369098751),(541,566421989/466935263016818640)] (1/1022902640)) (1/1022902640) [s345,s346,s347,s348,s349] rfl
  · decide +kernel
  · exact addChild n345 (addChild n346 (addChild n347 (addChild n348 (addChild n349 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n350 : Good 14 s350 := by
  apply replay (s := s350) 67108352 1237075726 31 [3,5,7,11,17,19,31,47,61,71,157,233,269,683,839,881,1531,8941] (prices [(11,1/369098751),(4431871,1/70909935)] (2/1237075725)) (2/1237075725) [s351,s352,s353,s356] rfl
  · decide +kernel
  · exact addChild n351 (addChild n352 (addChild n353 (addChild n356 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n358 : Good 14 s358 := by
  apply replay (s := s358) 5766464 413926318 31 [3,5,7,11,31,47,71,157,233,457,839,1867] (prices [(131071,1/33554175)] (2/413926317)) (2/413926317) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n359 : Good 14 s359 := by
  apply replay (s := s359) 9281492 232974066 31 [3,5,7,11,19,31,43,71,233,457,953,1531] (prices [(131071,1/33554175)] (2/232974065)) (2/232974065) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n361 : Good 14 s361 := by
  exact enough (by decide +kernel)

private theorem n362 : Good 14 s362 := by
  exact enough (by decide +kernel)

private theorem n363 : Good 14 s363 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n364 : Good 14 s364 := by
  apply replay (s := s364) 2451812 38682412 31 [3,5,7,31,47,137,167,233,761] (prices [(131071,1/2097135),(2451811,1/9807243)] (2/38682411)) (2/38682411) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n366 : Good 14 s366 := by
  exact enough (by decide +kernel)

private theorem n367 : Good 14 s367 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n368 : Good 14 s368 := by
  apply replay (s := s368) 4194272 175857011 31 [3,5,7,13,23,29,31,47,71,233] (prices [(541,1/2215935),(131071,1/33554175),(290047,1/74252031)] (1/87928505)) (1/87928505) [s369,s372] rfl
  · decide +kernel
  · exact addChild n369 (addChild n372 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n375 : Good 14 s375 := by
  apply replay (s := s375) 2096894 21053276 31 [3,5,7,13,19,23,31,47,233,569,743,2069] (prices [(11,205470963412/762556861752882975),(541,1/2215935),(131071,1/2097135),(524287,1/8388591)] (2/21053275)) (2/21053275) [s376,s386] rfl
  · decide +kernel
  · exact addChild n376 (addChild n386 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n387 : Good 14 s387 := by
  apply replay (s := s387) 1048574 21052148 31 [3,5,7,19,23,31,47,233,569,743,2069] (prices [(11,13540826219449573/65263785755980925664135),(103,1138263607980497/7251531750664547296015),(541,1/2215935),(8191,3031605380035004/21754595251993641888045),(131071,1/2097135)] (2/21052147)) (2/21052147) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n390 : Good 14 s390 := by
  apply replay (s := s390) 4194272 32679268 31 [3,5,7,11,13,17,31,41,47,61,71,89,157,233,743,1447] (prices [(11,2599753/16850682770435),(541,1/2215935)] (2/32679267)) (2/32679267) [s391,s392,s393,s395] rfl
  · decide +kernel
  · exact addChild n391 (addChild n392 (addChild n393 (addChild n395 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n396 : Good 14 s396 := by
  apply replay (s := s396) 4194272 36756965 31 [3,5,7,11,13,31,41,47,61,71,89,137,157,233,743,761] (prices [(11,13737737/85289848449090),(541,1/2215935),(524287,1/8388591)] (1/18378482)) (1/18378482) [s397,s599,s601,s604] rfl
  · decide +kernel
  · exact addChild n397 (addChild n599 (addChild n601 (addChild n604 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n606 : Good 14 s606 := by
  apply replay (s := s606) 1048574 11014216 31 [3,5,7,11,13,31,41,47,233,743] (prices [(11,48829025752/94247611968114405),(541,1/2215935),(131071,1/2097135),(1048447,1/1048446)] (2/11014215)) (2/11014215) [s607] rfl
  · decide +kernel
  · exact addChild n607 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n610 : Good 14 s610 := by
  apply replay (s := s610) 524288 19353310 31 [3,5,7,13,17,31,41,47,233,743,1447] (prices [(541,1/2215935),(131071,1/2097135),(240607,1/3849711)] (2/19353309)) (2/19353309) [s611] rfl
  · decide +kernel
  · exact addChild n611 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n612 : Good 14 s612 := by
  apply replay (s := s612) 1048574 22115132 31 [3,5,7,13,31,47,137,233,743] (prices [(541,1/2215935),(131071,1/2097135),(240607,1/3849711),(524287,1/8388591)] (2/22115131)) (2/22115131) [s613] rfl
  · decide +kernel
  · exact addChild n613 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n620 : Good 14 s620 := by
  apply replay (s := s620) 580094 13905941 31 [3,5,7,13,17,31,41,47,233] (prices [(541,1/2215935),(131071,1/2097135)] (1/6952970)) (1/6952970) [s621,s634] rfl
  · decide +kernel
  · exact addChild n621 (addChild n634 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n637 : Good 14 s637 := by
  apply replay (s := s637) 1048574 15890988 31 [3,5,7,13,31,41,47,137,233] (prices [(541,1/2215935),(131071,1/2097135)] (2/15890987)) (2/15890987) [s638,s642] rfl
  · decide +kernel
  · exact addChild n638 (addChild n642 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n643 : Good 14 s643 := by
  apply replay (s := s643) 580094 12959891 31 [3,5,7,13,31,41,47,137,233,983] (prices [(541,1/2215935),(131071,1/2097135)] (1/6479945)) (1/6479945) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n645 : Good 14 s645 := by
  apply replay (s := s645) 962432 33273642 31 [3,5,7,11,13,17,19,31,41,47,89,233,569,743,1447] (prices [(11,2731465397636/4270791707444891205),(541,1/2215935),(131071,1/2097135),(524287,1/524286)] (2/33273641)) (2/33273641) [s646] rfl
  · decide +kernel
  · exact addChild n646 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n652 : Good 14 s652 := by
  apply replay (s := s652) 1048448 8679703 31 [3,5,7,13,31,41,47,233,983] (prices [(541,1/2215935),(131071,1/2097135),(524287,1/524286)] (1/4339851)) (1/4339851) [s653] rfl
  · decide +kernel
  · exact addChild n653 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n658 : Good 14 s658 := by
  apply replay (s := s658) 524288 16169023 31 [3,5,7,11,17,23,31,41,47,233,743] (prices [(541,1/2215935)] (1/8084511)) (1/8084511) [s659] rfl
  · decide +kernel
  · exact addChild n659 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n668 : Good 14 s668 := by
  apply replay (s := s668) 1048574 18476833 31 [3,5,7,11,13,23,31,47,137,233,743] (prices [(541,1/2215935),(524287,1/8388591)] (1/9238416)) (1/9238416) [s669] rfl
  · decide +kernel
  · exact addChild n669 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n673 : Good 14 s673 := by
  apply replay (s := s673) 580094 8676729 31 [3,5,7,17,23,31,41,47,233] (prices [(541,1/2215935)] (1/4338364)) (1/4338364) [s674,s678] rfl
  · decide +kernel
  · exact addChild n674 (addChild n678 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n679 : Good 14 s679 := by
  apply replay (s := s679) 580094 10122148 31 [3,5,7,13,23,31,47,137,233] (prices [(541,1/2215935),(524287,1/524286)] (2/10122147)) (2/10122147) [s680] rfl
  · decide +kernel
  · exact addChild n680 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n685 : Good 14 s685 := by
  apply replay (s := s685) 580094 6307369 31 [3,5,7,23,31,47,233,983] (prices [(541,1/2215935),(8191,1/524223),(524287,1/524286)] (1/3153684)) (1/3153684) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n697 : Good 14 s697 := by
  apply replay (s := s697) 4194272 103932263 31 [3,5,7,11,13,19,23,31,41,47,61,71,157,233,331,743,937] (prices [(11,47325386/241161562607595),(131071,1/33554175)] (1/51966131)) (1/51966131) [s698,s699,s700] rfl
  · decide +kernel
  · exact addChild n698 (addChild n699 (addChild n700 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n706 : Good 14 s706 := by
  apply replay (s := s706) 580094 18408847 31 [3,5,7,13,31,41,47,233,331,937] (prices [(131071,1/2097135)] (1/9204423)) (1/9204423) [s707,s708] rfl
  · decide +kernel
  · exact addChild n707 (addChild n708 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n709 : Good 14 s709 := by
  apply replay (s := s709) 1048574 12618264 31 [3,5,7,13,19,31,41,47,233,331,569] (prices [(11,10973897/10374521328129),(131071,1/2097135)] (2/12618263)) (2/12618263) [s710] rfl
  · decide +kernel
  · exact addChild n710 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n712 : Good 14 s712 := by
  apply replay (s := s712) 524288 7079713 31 [3,5,7,11,13,31,47,233,331] (prices [(11,905891/970136475216),(69247,1/1107951),(131071,1/2097135),(524287,1/524286)] (1/3539856)) (1/3539856) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n714 : Good 14 s714 := by
  apply replay (s := s714) 580094 5041170 31 [3,5,7,13,31,47,233,331] (prices [(69247,1/1107951),(131071,1/2097135),(524287,1/524286)] (2/5041169)) (2/5041169) [s715] rfl
  · decide +kernel
  · exact addChild n715 emptyChildren

private theorem n734 : Good 14 s734 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n735 : Good 14 s735 := by
  apply replay (s := s735) 524288 7761455 31 [3,5,7,11,13,17,19,31,41,47,233,241,523] (prices [(127,2720456/4502694997017),(69247,1/1107951),(131071,1/2097135)] (1/3880727)) (1/3880727) [s736,s737,s738,s741] rfl
  · decide +kernel
  · exact addChild n736 (addChild n737 (addChild n738 (addChild n741 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n744 : Good 14 s744 := by
  apply replay (s := s744) 524288 6292091 31 [3,5,7,13,17,19,31,41,47,233,241,523] (prices [(127,40526/74495199555)] (1/3146045)) (1/3146045) [s745,s746,s758] rfl
  · decide +kernel
  · exact addChild n745 (addChild n746 (addChild n758 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n759 : Good 14 s759 := by
  apply replay (s := s759) 524288 5743086 31 [3,5,7,17,19,23,31,47,233] (prices [(127,3422543/6663534976035),(69247,1/1107951)] (2/5743085)) (2/5743085) [s760,s766] rfl
  · decide +kernel
  · exact addChild n760 (addChild n766 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n767 : Good 14 s767 := by
  apply replay (s := s767) 292352 3738308 19 [3,5,13,17,19,37,41,233,241,523] (prices [(69247,1/1107951)] (2/3738307)) (2/3738307) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n769 : Good 14 s769 := by
  apply replay (s := s769) 524288 5726789 31 [3,5,7,11,13,19,31,47,53,233] (prices [(541,1/2215935),(131071,1/2097135)] (1/2863394)) (1/2863394) [s770,s780] rfl
  · decide +kernel
  · exact addChild n770 (addChild n780 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n782 : Good 14 s782 := by
  apply replay (s := s782) 292352 2841542 19 [3,5,11,13,19,29,41,47,233] (fun _ => (2/2841541)) (2/2841541) [s783,s801] rfl
  · decide +kernel
  · exact addChild n783 (addChild n801 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n802 : Good 14 s802 := by
  apply replay (s := s802) 292352 3099394 19 [3,5,7,11,13,17,19,23,47,53,233] (fun _ => (2/3099393)) (2/3099393) [s803] rfl
  · decide +kernel
  · exact addChild n803 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n805 : Good 14 s805 := by
  apply replay (s := s805) 149504 18102463 19 [3,5,7,17,19,23,29,233] (prices [(571,1/146175)] (1/9051231)) (1/9051231) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n808 : Good 14 s808 := by
  apply replay (s := s808) 292352 2853646 19 [3,5,11,13,23,29,47] (prices [(8191,1/524223),(18541,1/1186623),(69247,1/1107951)] (2/2853645)) (2/2853645) [s809,s851,s896] rfl
  · decide +kernel
  · exact addChild n809 (addChild n851 (addChild n896 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n898 : Good 14 s898 := by
  apply replay (s := s898) 292352 2367074 19 [3,5,23,29,41,47] (prices [(8191,1/524223)] (2/2367073)) (2/2367073) [s899,s910] rfl
  · decide +kernel
  · exact addChild n899 (addChild n910 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n911 : Good 14 s911 := by
  apply replay (s := s911) 292352 1865764 19 [3,5,29,47] (prices [(262111,1/262110)] (2/1865763)) (2/1865763) [s912] rfl
  · decide +kernel
  · exact addChild n912 emptyChildren

private theorem n939 : Good 14 s939 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n940 : Good 14 s940 := by
  apply replay (s := s940) 4194272 69329959 31 [3,5,7,31,47,71,83,233] (prices [(131071,1/33554175),(500953,1/32060991),(1397761,1/22364175)] (1/34664979)) (1/34664979) [s941,s947,s949] rfl
  · decide +kernel
  · exact addChild n941 (addChild n947 (addChild n949 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n950 : Good 14 s950 := by
  apply replay (s := s950) 4007624 38948686 31 [3,5,7,31,43,47,83,113,233,251] (prices [(131071,1/2097135)] (2/38948685)) (2/38948685) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n952 : Good 14 s952 := by
  apply replay (s := s952) 13393928 158837017 31 [3,5,7,11,13,29,31,41,43,47,71,83,107,113,233,439,1747,2609] (prices [(19,258560102081635165801/3759192320257876938102115200),(127,5636053/186181111305600),(34303,9774187300409/360486412185090563200),(131071,1/33554175)] (1/79418508)) (1/79418508) [s953,s954,s955,s973] rfl
  · decide +kernel
  · exact addChild n953 (addChild n954 (addChild n955 (addChild n973 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n974 : Good 14 s974 := by
  apply replay (s := s974) 4194272 76693567 31 [3,5,7,11,13,29,31,47,71,83,107,233,1747,2609] (prices [(19,9306224/133294836538971),(131071,1/33554175),(524287,1/8388591),(1397761,1/22364175)] (1/38346783)) (1/38346783) [s975,s982] rfl
  · decide +kernel
  · exact addChild n975 (addChild n982 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n984 : Good 14 s984 := by
  apply replay (s := s984) 3348482 42628352 31 [3,5,7,13,23,31,47,83,233] (prices [(19,1/19922943),(131071,1/2097135),(524287,1/8388591)] (2/42628351)) (2/42628351) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n987 : Good 14 s987 := by
  apply replay (s := s987) 1048574 10848649 31 [3,5,7,17,31,43,47,233] (prices [(127,393787/315912629760),(274423,1/1097691),(500953,1/2003811)] (1/5424324)) (1/5424324) [s988] rfl
  · decide +kernel
  · exact addChild n988 emptyChildren

private theorem n1006 : Good 14 s1006 := by
  exact enough (by decide +kernel)

private theorem n1007 : Good 14 s1007 := by
  exact enough (by decide +kernel)

private theorem n1008 : Good 14 s1008 := by
  exact enough (by decide +kernel)

private theorem n1009 : Good 14 s1009 := by
  exact enough (by decide +kernel)

private theorem n1010 : Good 14 s1010 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1011 : Good 14 s1011 := by
  apply replay (s := s1011) 13393928 1015474140 31 [3,5,7,11,13,17,19,23,29,31,41,43,47,53,71,73,83,113,139,233,607,1213,2609] (prices [(43,725237213/147364046267928357),(127,980622293/17695574154705297),(131071,1/33554175)] (2/1015474139)) (2/1015474139) [s1012,s1013,s1014,s1015,s1016,s1017,s1020] rfl
  · decide +kernel
  · exact addChild n1012 (addChild n1013 (addChild n1014 (addChild n1015 (addChild n1016 (addChild n1017 (addChild n1020 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1022 : Good 14 s1022 := by
  apply replay (s := s1022) 20856224 136028828 31 [3,5,7,11,13,23,29,31,41,47,71,83,107,173,233,1747,2609] (prices [(19,1/19922943),(16381,1/16774143),(131071,1/33554175),(699007,1/11184111)] (2/136028827)) (2/136028827) [s1023,s1042] rfl
  · decide +kernel
  · exact addChild n1023 (addChild n1042 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1044 : Good 14 s1044 := by
  apply replay (s := s1044) 2195384 33662292 31 [3,5,7,19,29,31,47,181,233] (prices [(16381,1/16774143)] (2/33662291)) (2/33662291) [s1045,s1046] rfl
  · decide +kernel
  · exact addChild n1045 (addChild n1046 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1047 : Good 14 s1047 := by
  apply replay (s := s1047) 524288 39956555 31 [3,5,7,29,31,47,83,233] (prices [(16381,1/16774143),(524287,1/524286)] (1/19978277)) (1/19978277) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1049 : Good 14 s1049 := by
  apply replay (s := s1049) 524288 10543879 31 [3,5,7,17,19,29,31,47,233,1733] (prices [(127,1199233/2942163717120),(274423,1/1097691)] (1/5271939)) (1/5271939) [s1050] rfl
  · decide +kernel
  · exact addChild n1050 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1064 : Good 14 s1064 := by
  apply replay (s := s1064) 699008 9424117 31 [3,5,7,17,19,31,47,113,233] (prices [(274423,1/1097691),(500953,1/2003811)] (1/4712058)) (1/4712058) [s1065,s1083] rfl
  · decide +kernel
  · exact addChild n1065 (addChild n1083 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1084 : Good 14 s1084 := by
  apply replay (s := s1084) 1048574 11833641 31 [3,5,7,11,13,17,23,29,31,47,233] (prices [(127,1159740009/3565398103321600),(13183,104267/383321183700),(274423,1/1097691)] (1/5916820)) (1/5916820) [s1085,s1099,s1101] rfl
  · decide +kernel
  · exact addChild n1085 (addChild n1099 (addChild n1101 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1102 : Good 14 s1102 := by
  apply replay (s := s1102) 699008 8529131 31 [3,5,7,11,17,29,31,47,233] (prices [(127,103613/285596212224),(274423,1/1097691),(622477,1/622476)] (1/4264565)) (1/4264565) [s1103] rfl
  · decide +kernel
  · exact addChild n1103 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1107 : Good 14 s1107 := by
  apply replay (s := s1107) 699008 7338750 31 [3,5,7,11,17,31,47,83,233] (prices [(500953,1/2003811),(524287,1/524286)] (2/7338749)) (2/7338749) [s1108] rfl
  · decide +kernel
  · exact addChild n1108 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1110 : Good 14 s1110 := by
  apply replay (s := s1110) 699008 6849049 31 [3,5,7,11,17,29,31,47,83,233] (prices [(127,48619/159263196160),(524287,1/524286),(622477,1/622476)] (1/3424524)) (1/3424524) [s1111] rfl
  · decide +kernel
  · exact addChild n1111 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1118 : Good 14 s1118 := by
  apply replay (s := s1118) 131072 5928816 19 [3,5,7,11,13,19,89,233,317] (prices [(19,5510513/1240017586065),(34303,1/137211),(52321,1/837135),(131071,1/2097135)] (2/5928815)) (2/5928815) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1130 : Good 14 s1130 := by
  apply replay (s := s1130) 882248 9812705 31 [3,5,7,31,37,47,71,233] (prices [(524287,1/524286)] (1/4906352)) (1/4906352) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1133 : Good 14 s1133 := by
  apply replay (s := s1133) 1048574 16691819 31 [3,5,7,13,31,47,71,137,179,233,1973] (prices [(131071,1/2097135),(283111,1/4529775)] (1/8345909)) (1/8345909) [s1134] rfl
  · decide +kernel
  · exact addChild n1134 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1136 : Good 14 s1136 := by
  apply replay (s := s1136) 882254 10410188 31 [3,5,7,13,31,47,71,233] (prices [(131071,1/2097135),(524287,1/524286)] (2/10410187)) (2/10410187) [s1137] rfl
  · decide +kernel
  · exact addChild n1137 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1147 : Good 14 s1147 := by
  apply replay (s := s1147) 3528992 25890823 31 [3,5,7,11,13,17,23,31,43,47,137,233] (prices [(151,3207200/14342699827107),(131071,1/2097135)] (1/12945411)) (1/12945411) [s1148,s1149,s1150,s1153] rfl
  · decide +kernel
  · exact addChild n1148 (addChild n1149 (addChild n1150 (addChild n1153 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1154 : Good 14 s1154 := by
  apply replay (s := s1154) 1048574 12271273 31 [3,5,7,13,23,31,43,47,233] (prices [(110281,1/1764495),(131071,1/2097135)] (1/6135636)) (1/6135636) [s1155,s1165,s1173] rfl
  · decide +kernel
  · exact addChild n1155 (addChild n1165 (addChild n1173 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1174 : Good 14 s1174 := by
  apply replay (s := s1174) 882248 8677275 31 [3,5,7,13,23,31,37,47,233] (prices [(8191,1/524223),(131071,1/2097135)] (1/4338637)) (1/4338637) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1176 : Good 14 s1176 := by
  apply replay (s := s1176) 524288 4241099 31 [3,5,7,17,31,41,43,47,233] (prices [(110281,1/441123)] (1/2120549)) (1/2120549) [s1177] rfl
  · decide +kernel
  · exact addChild n1177 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1180 : Good 14 s1180 := by
  apply replay (s := s1180) 524288 4293118 31 [3,5,7,13,31,43,47,233] (prices [(131071,1/2097135),(441127,1/441126)] (2/4293117)) (2/4293117) [s1181,s1184] rfl
  · decide +kernel
  · exact addChild n1181 (addChild n1184 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1185 : Good 14 s1185 := by
  apply replay (s := s1185) 524222 14097896 19 [3,5,7,13,17,31,41,43,811,1973] (prices [(151,16460/19948758921),(823,1/842751),(131071,1/2097135)] (2/14097895)) (2/14097895) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n19 : Good 15 s19 := by
  apply replay (s := s19) 131072 3733506 19 [3,5,7,11,13,23] (prices [(69247,1/69246)] (2/3733505)) (2/3733505) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n27 : Good 15 s27 := by
  apply replay (s := s27) 524288 4288401 31 [3,5,7,11,13,31,41,47,233,379] (prices [(43,1482517/1418780688600),(8191,1/524223),(131071,1/2097135)] (1/2144200)) (1/2144200) [s28,s39] rfl
  · decide +kernel
  · exact addChild n28 (addChild n39 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n40 : Good 15 s40 := by
  apply replay (s := s40) 524222 3025875 19 [3,5,7,11,13,379] (prices [(43,851254/1001084692971),(69247,1/1107951)] (1/1512937)) (1/1512937) [s41] rfl
  · decide +kernel
  · exact addChild n41 emptyChildren

private theorem n52 : Good 15 s52 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n55 : Good 15 s55 := by
  apply replay (s := s55) 1048574 22391963 31 [3,5,7,11,31,41,47,59,233,523] (fun _ => (1/11195981)) (1/11195981) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n58 : Good 15 s58 := by
  apply replay (s := s58) 1144622 14647500 31 [3,5,7,19,31,47,233] (prices [(37,703511/493693953795)] (2/14647499)) (2/14647499) [s59] rfl
  · decide +kernel
  · exact addChild n59 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n61 : Good 15 s61 := by
  apply replay (s := s61) 1144622 14096710 31 [3,5,7,23,31,47,233,337] (prices [(37,1423991/1003051328895)] (2/14096709)) (2/14096709) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n73 : Good 15 s73 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n74 : Good 15 s74 := by
  apply replay (s := s74) 5953952 132571331 31 [3,5,7,11,29,31,47,127,233,3673] (prices [(5953951,1/23815803)] (1/66285665)) (1/66285665) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n81 : Good 15 s81 := by
  exact enough (by decide +kernel)

private theorem n82 : Good 15 s82 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n84 : Good 15 s84 := by
  apply replay (s := s84) 3940352 54505737 31 [3,5,7,11,17,31,43,47,233,509,751] (prices [(13,19372165/214771758606204),(16381,1/16774143),(524287,1/8388591)] (1/27252868)) (1/27252868) [s85,s86] rfl
  · decide +kernel
  · exact addChild n85 (addChild n86 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n88 : Good 15 s88 := by
  apply replay (s := s88) 1048574 50510379 31 [3,5,7,11,17,31,47,59,233,509] (prices [(37,813476/540474808545),(43,4915472/17587363974075),(4327,1/17723391),(16381,1/16774143),(1048573,1/25255189)] (78180118619/497149834061388725)) (1/25255189) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n94 : Good 15 s94 := by
  apply replay (s := s94) 1048448 15328754 31 [3,5,7,11,13,31,43,47,59,233] (prices [(541,1/2215935)] (2/15328753)) (2/15328753) [s95,s96,s97,s98,s99,s100,s105] rfl
  · decide +kernel
  · exact addChild n95 (addChild n96 (addChild n97 (addChild n98 (addChild n99 (addChild n100 (addChild n105 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n108 : Good 15 s108 := by
  apply replay (s := s108) 524288 7978585 31 [3,5,7,31,43,47,53,233] (prices [(8191,1/524223),(69247,1/1107951)] (1/3989292)) (1/3989292) [s109,s110,s111,s112,s113] rfl
  · decide +kernel
  · exact addChild n109 (addChild n110 (addChild n111 (addChild n112 (addChild n113 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n121 : Good 15 s121 := by
  apply replay (s := s121) 262112 3310774 19 [3,5,7,11,13,43] (prices [(8191,1/524223)] (2/3310773)) (2/3310773) [s122,s135] rfl
  · decide +kernel
  · exact addChild n122 (addChild n135 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n139 : Good 15 s139 := by
  apply replay (s := s139) 246248 16973160 19 [3,5,7,11,31,43,587,1307] (prices [(541,1/2215935),(8191,1/131055)] (2/16973159)) (2/16973159) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n141 : Good 15 s141 := by
  apply replay (s := s141) 138494 1066665 19 [3,5,7,43] (prices [(8191,1/131055)] (1/533332)) (1/533332) [s142,s146] rfl
  · decide +kernel
  · exact addChild n142 (addChild n146 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n147 : Good 15 s147 := by
  apply replay (s := s147) 138494 1223038 19 [3,5,11,13,43] (prices [(8191,1/131055),(15391,1/246255)] (2/1223037)) (2/1223037) [s148] rfl
  · decide +kernel
  · exact addChild n148 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n152 : Good 15 s152 := by
  apply replay (s := s152) 131072 3687359 19 [3,5,11,13,19,23,43,47,233] (prices [(13,2312554465/616317733817742),(37,1640069/375391481190),(69247,1/69246)] (1/1843679)) (1/1843679) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n198 : Good 15 s198 := by
  apply replay (s := s198) 524288 6840235 31 [3,5,7,11,13,19,31,47,229,233,331] (prices [(11,1019912/410848394859),(13933,1/891711),(131071,1/2097135)] (1/3420117)) (1/3420117) [s199] rfl
  · decide +kernel
  · exact addChild n199 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n219 : Good 15 s219 := by
  apply replay (s := s219) 131072 857756 19 [3,5,7,17,19,41] (prices [(18301,1/73203),(34303,1/137211)] (2/857755)) (2/857755) [s220] rfl
  · decide +kernel
  · exact addChild n220 emptyChildren

private theorem n250 : Good 15 s250 := by
  exact enough (by decide +kernel)

private theorem n251 : Good 15 s251 := by
  exact enough (by decide +kernel)

private theorem n252 : Good 15 s252 := by
  exact enough (by decide +kernel)

private theorem n253 : Good 15 s253 := by
  exact enough (by decide +kernel)

private theorem n254 : Good 15 s254 := by
  exact enough (by decide +kernel)

private theorem n255 : Good 15 s255 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n256 : Good 15 s256 := by
  apply replay (s := s256) 38273024 1090630308 31 [3,5,7,11,13,17,19,31,43,97,233,1531,2633] (fun _ => (2/1090630307)) (2/1090630307) [s257] rfl
  · decide +kernel
  · exact addChild n257 emptyChildren

private theorem n260 : Good 15 s260 := by
  exact enough (by decide +kernel)

private theorem n261 : Good 15 s261 := by
  exact enough (by decide +kernel)

private theorem n262 : Good 15 s262 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n263 : Good 15 s263 := by
  apply replay (s := s263) 7699424 111763236 31 [3,5,7,11,31,43,47,233,743,1531] (prices [(11,101176529/591602255276955)] (2/111763235)) (2/111763235) [s264,s266] rfl
  · decide +kernel
  · exact addChild n264 (addChild n266 emptyChildren)

private theorem n268 : Good 15 s268 := by
  exact enough (by decide +kernel)

private theorem n269 : Good 15 s269 := by
  exact enough (by decide +kernel)

private theorem n270 : Good 15 s270 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n271 : Good 15 s271 := by
  apply replay (s := s271) 677551424 1385746366 31 [3,5,7,11,13,17,31,41,47,83,97,137,233,251,373,479,743,761,5197] (prices [(11,1/369098751)] (2/1385746365)) (2/1385746365) [s272,s273,s274] rfl
  · decide +kernel
  · exact addChild n272 (addChild n273 (addChild n274 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n275 : Good 15 s275 := by
  apply replay (s := s275) 3289088 57433486 31 [3,5,7,11,13,19,31,41,43,47,137,233,479,743,761,2069] (prices [(11,5906432/83536385985195),(73,1/19136511),(103,1/27000831)] (2/57433485)) (2/57433485) [s276] rfl
  · decide +kernel
  · exact addChild n276 emptyChildren

private theorem n278 : Good 15 s278 := by
  exact enough (by decide +kernel)

private theorem n279 : Good 15 s279 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n280 : Good 15 s280 := by
  apply replay (s := s280) 2215904 63244205 31 [3,5,7,11,13,29,31,41,47,233] (prices [(73,1/19136511)] (1/31622102)) (1/31622102) [s281,s282] rfl
  · decide +kernel
  · exact addChild n281 (addChild n282 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n286 : Good 15 s286 := by
  apply replay (s := s286) 1924862 18139726 31 [3,5,7,31,47,233,743,1531] (prices [(11,458269/1937074720425),(69247,1/1107951),(524287,1/8388591)] (2/18139725)) (2/18139725) [s287,s311,s320] rfl
  · decide +kernel
  · exact addChild n287 (addChild n311 (addChild n320 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n322 : Good 15 s322 := by
  apply replay (s := s322) 2096894 19853969 31 [3,5,7,19,31,41,47,233,569,743] (prices [(11,8282441/16325352048312),(69247,1/1107951),(524287,1/8388591)] (1/9926984)) (1/9926984) [s323,s332] rfl
  · decide +kernel
  · exact addChild n323 (addChild n332 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n334 : Good 15 s334 := by
  apply replay (s := s334) 1048574 59558518 31 [3,5,7,19,31,41,47,59,233,569,743,1531] (prices [(11,1943552/3496757245497),(73,1/19136511),(103,17603045/66997197097749),(69247,1/1107951)] (2/59558517)) (2/59558517) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n336 : Good 15 s336 := by
  apply replay (s := s336) 1924862 10405742 31 [3,7,31,47,233,743] (prices [(69247,1/1107951),(1048447,1/1048446)] (2/10405741)) (2/10405741) [s337] rfl
  · decide +kernel
  · exact addChild n337 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n340 : Good 15 s340 := by
  apply replay (s := s340) 9281492 155055229 31 [3,5,7,11,13,17,23,31,47,61,71,79,157,233,383,457,743,953,1531] (prices [(11,19654877/479714593570854),(131071,1/33554175)] (1/77527614)) (1/77527614) [s341,s342,s343,s344,s350,s358,s359] rfl
  · decide +kernel
  · exact addChild n341 (addChild n342 (addChild n343 (addChild n344 (addChild n350 (addChild n358 (addChild n359 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n360 : Good 15 s360 := by
  apply replay (s := s360) 2451812 101402090 31 [3,5,7,11,13,19,23,31,47,137,233,479,569,743,761,2069] (prices [(11,2721181417429/43522073621743015240),(103,1908229/42201927008376),(541,1/2215935),(131071,1/2097135)] (2/101402089)) (2/101402089) [s361,s362,s363,s364] rfl
  · decide +kernel
  · exact addChild n361 (addChild n362 (addChild n363 (addChild n364 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n365 : Good 15 s365 := by
  apply replay (s := s365) 1048448 22568034 31 [3,5,7,13,23,31,47,233,1531] (prices [(541,1/2215935),(131071,1/2097135)] (2/22568033)) (2/22568033) [s366,s367,s368] rfl
  · decide +kernel
  · exact addChild n366 (addChild n367 (addChild n368 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n374 : Good 15 s374 := by
  apply replay (s := s374) 1048574 14557344 31 [3,5,7,13,19,23,31,47,233,569,743,2069] (prices [(11,13540826219449573/65263785755980925664135),(103,1138263607980497/7251531750664547296015),(541,1/2215935),(8191,3031605380035004/21754595251993641888045),(131071,1/2097135)] (2/14557343)) (2/14557343) [s375,s387] rfl
  · decide +kernel
  · exact addChild n375 (addChild n387 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n389 : Good 15 s389 := by
  apply replay (s := s389) 524288 12773007 31 [3,5,7,11,13,31,37,41,47,89,137,233,743] (prices [(11,445192685413/819730670652241515),(541,1/2215935),(131071,1/2097135)] (1/6386503)) (1/6386503) [s390,s396] rfl
  · decide +kernel
  · exact addChild n390 (addChild n396 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n605 : Good 15 s605 := by
  apply replay (s := s605) 1048448 8929606 31 [3,5,7,11,13,31,41,47,89,233,743] (prices [(11,36348326708/76409798344097535),(541,1/2215935),(131071,1/2097135),(524287,1/524286)] (2/8929605)) (2/8929605) [s606] rfl
  · decide +kernel
  · exact addChild n606 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n609 : Good 15 s609 := by
  apply replay (s := s609) 524288 9418574 31 [3,5,7,11,13,19,31,47,137,233,743] (prices [(541,1/2215935),(131071,1/2097135),(240607,1/3849711)] (2/9418573)) (2/9418573) [s610,s612] rfl
  · decide +kernel
  · exact addChild n610 (addChild n612 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n617 : Good 15 s617 := by
  apply replay (s := s617) 524288 21337611 31 [3,5,7,13,31,47,233,743] (prices [(541,1/2215935),(8191,1/524223),(131071,1/2097135),(240607,1/3849711),(524287,1/524286)] (1/10668805)) (1/10668805) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n619 : Good 15 s619 := by
  apply replay (s := s619) 580094 7910510 31 [3,5,7,13,31,37,41,47,233] (prices [(541,1/2215935),(131071,1/2097135)] (2/7910509)) (2/7910509) [s620,s637,s643] rfl
  · decide +kernel
  · exact addChild n620 (addChild n637 (addChild n643 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n644 : Good 15 s644 := by
  apply replay (s := s644) 524288 6706227 31 [3,5,7,13,17,19,31,41,47,89,233,569,743] (prices [(73,2871898/1613568272295),(541,1/2215935),(131071,1/2097135)] (1/3353113)) (1/3353113) [s645] rfl
  · decide +kernel
  · exact addChild n645 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n649 : Good 15 s649 := by
  apply replay (s := s649) 524288 7544201 31 [3,5,7,13,19,31,47,89,233,569,743] (prices [(73,658177/363038220300),(541,1/2215935),(131071,1/2097135),(524287,1/524286)] (1/3772100)) (1/3772100) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n651 : Good 15 s651 := by
  apply replay (s := s651) 580094 6316817 31 [3,5,7,13,31,41,47,233] (prices [(541,1/2215935),(8191,1/524223),(131071,1/2097135),(524287,1/524286)] (1/3158408)) (1/3158408) [s652] rfl
  · decide +kernel
  · exact addChild n652 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n657 : Good 15 s657 := by
  apply replay (s := s657) 524288 8594826 31 [3,5,7,11,13,23,31,47,137,233,743] (prices [(541,1/2215935)] (2/8594825)) (2/8594825) [s658,s668] rfl
  · decide +kernel
  · exact addChild n658 (addChild n668 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n670 : Good 15 s670 := by
  apply replay (s := s670) 524288 6688932 31 [3,5,7,11,23,31,47,233,743] (prices [(541,1/2215935),(8191,1/524223),(524287,1/524286)] (2/6688931)) (2/6688931) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n672 : Good 15 s672 := by
  apply replay (s := s672) 524288 5591688 31 [3,5,7,13,23,31,47,233] (prices [(541,1/2215935),(290047,1/290046)] (2/5591687)) (2/5591687) [s673,s679] rfl
  · decide +kernel
  · exact addChild n673 (addChild n679 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n682 : Good 15 s682 := by
  apply replay (s := s682) 524222 15205894 19 [3,5,7,17,19,23,41,569,743,2069] (prices [(11,213805303432/917937790852819095),(541,1/2215935)] (2/15205893)) (2/15205893) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n684 : Good 15 s684 := by
  apply replay (s := s684) 580094 4812377 31 [3,5,7,23,31,47,233] (prices [(541,1/2215935),(8191,1/524223),(524287,1/524286)] (1/2406188)) (1/2406188) [s685] rfl
  · decide +kernel
  · exact addChild n685 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n690 : Good 15 s690 := by
  apply replay (s := s690) 524222 8870242 19 [3,5,7,17,41] (prices [(541,1/2215935),(290047,1/290046)] (2/8870241)) (2/8870241) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n696 : Good 15 s696 := by
  apply replay (s := s696) 524288 6893359 31 [3,5,7,11,13,19,31,41,47,229,233,331,569] (prices [(11,874832/944600293419),(131071,1/2097135)] (1/3446679)) (1/3446679) [s697,s706,s709] rfl
  · decide +kernel
  · exact addChild n697 (addChild n706 (addChild n709 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n711 : Good 15 s711 := by
  apply replay (s := s711) 524288 4631293 31 [3,5,7,11,13,31,47,233,331] (prices [(11,497821/634628258406),(69247,1/1107951),(131071,1/2097135)] (1/2315646)) (1/2315646) [s712] rfl
  · decide +kernel
  · exact addChild n712 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n713 : Good 15 s713 := by
  apply replay (s := s713) 524288 3389766 31 [3,5,7,13,31,47,233,331] (prices [(69247,1/1107951),(290047,1/290046)] (2/3389765)) (2/3389765) [s714] rfl
  · decide +kernel
  · exact addChild n714 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n717 : Good 15 s717 := by
  apply replay (s := s717) 210944 3765935 19 [3,5,11,31,41,331,743] (prices [(11,1060784/1548143456961)] (1/1882967)) (1/1882967) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n732 : Good 15 s732 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n733 : Good 15 s733 := by
  apply replay (s := s733) 292352 2738006 19 [3,5,7,13,17,19,41,47,233,241,523] (prices [(69247,1/1107951)] (2/2738005)) (2/2738005) [s734,s735,s744,s759,s767] rfl
  · decide +kernel
  · exact addChild n734 (addChild n735 (addChild n744 (addChild n759 (addChild n767 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n768 : Good 15 s768 := by
  apply replay (s := s768) 131072 6549754 19 [3,5,7,11,19,233] (prices [(541,1/2215935),(571,1/146175)] (2/6549753)) (2/6549753) [s769] rfl
  · decide +kernel
  · exact addChild n769 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n781 : Good 15 s781 := by
  apply replay (s := s781) 149504 2041395 19 [3,5,7,11,13,17,19,37,241] (prices [(571,1/146175)] (1/1020697)) (1/1020697) [s782,s802] rfl
  · decide +kernel
  · exact addChild n782 (addChild n802 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n804 : Good 15 s804 := by
  apply replay (s := s804) 149504 1504019 19 [3,5,19,29] (prices [(571,1/146175)] (1/752009)) (1/752009) [s805] rfl
  · decide +kernel
  · exact addChild n805 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n807 : Good 15 s807 := by
  apply replay (s := s807) 262112 1507969 19 [3,5,7,23,29] (prices [(571,1/146175),(8191,1/524223)] (1/753984)) (1/753984) [s808,s898,s911] rfl
  · decide +kernel
  · exact addChild n808 (addChild n898 (addChild n911 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n913 : Good 15 s913 := by
  apply replay (s := s913) 131072 1310583 19 [3,7,11,13,23,29] (prices [(571,1/146175),(8191,1/131055)] (1/655291)) (1/655291) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n915 : Good 15 s915 := by
  apply replay (s := s915) 74168 497160 17 [3,19] (prices [(8191,1/131055),(69247,1/69246),(74167,2/497159)] (1/146175)) (2/497159) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n937 : Good 15 s937 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n938 : Good 15 s938 := by
  apply replay (s := s938) 4007624 30484023 31 [3,5,7,13,17,31,43,47,83,113,233] (prices [(131071,1/2097135)] (1/15242011)) (1/15242011) [s939,s940,s950] rfl
  · decide +kernel
  · exact addChild n939 (addChild n940 (addChild n950 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n951 : Good 15 s951 := by
  apply replay (s := s951) 3348482 36378772 31 [3,5,7,11,13,17,29,31,41,43,47,83,107,113,233,439] (prices [(127,45335/480527186139),(131071,1/2097135),(524287,1/8388591)] (2/36378771)) (2/36378771) [s952,s974,s984] rfl
  · decide +kernel
  · exact addChild n952 (addChild n974 (addChild n984 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n986 : Good 15 s986 := by
  apply replay (s := s986) 524288 5843909 31 [3,5,7,17,31,43,47,233] (prices [(5503,1/2921954),(274423,1/1097691),(500953,1/2003811)] (158791/145863943680)) (1/2921954) [s987] rfl
  · decide +kernel
  · exact addChild n987 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n993 : Good 15 s993 := by
  apply replay (s := s993) 524288 7659324 31 [3,5,7,11,13,17,29,31,43,47,233] (prices [(127,127787/109243829760),(274423,1/1097691),(524287,1/524286)] (2/7659323)) (2/7659323) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1000 : Good 15 s1000 := by
  apply replay (s := s1000) 131072 1615898 19 [3,5,11,13,17,43,79,89,317] (prices [(34303,1/137211)] (2/1615897)) (2/1615897) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1005 : Good 15 s1005 := by
  apply replay (s := s1005) 699008 78276585 31 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,73,83,113,233,317,2609] (prices [(19,35791861/130973593635852),(127,150080566659/825447744268313600),(13183,36870817/88745098652700),(16381,1/16774143),(131071,1/2097135)] (1/39138292)) (1/39138292) [s1006,s1007,s1008,s1009,s1010,s1011,s1022] rfl
  · decide +kernel
  · exact addChild n1006 (addChild n1007 (addChild n1008 (addChild n1009 (addChild n1010 (addChild n1011 (addChild n1022 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1043 : Good 15 s1043 := by
  apply replay (s := s1043) 524288 6614927 31 [3,5,7,19,29,31,47,83,181,233] (fun _ => (1/3307463)) (1/3307463) [s1044,s1047] rfl
  · decide +kernel
  · exact addChild n1044 (addChild n1047 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1048 : Good 15 s1048 := by
  apply replay (s := s1048) 622478 7005181 31 [3,5,7,11,17,19,23,29,31,47,73,233] (prices [(43,1658781737/650649905697792),(127,4063/13031502848),(274423,1/1097691)] (1/3502590)) (1/3502590) [s1049,s1064,s1084,s1102] rfl
  · decide +kernel
  · exact addChild n1049 (addChild n1064 (addChild n1084 (addChild n1102 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1105 : Good 15 s1105 := by
  apply replay (s := s1105) 418304 15078742 19 [3,5,7,17,19,29,83,233,1733] (prices [(127,3910087/8415143777280)] (2/15078741)) (2/15078741) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1106 : Good 15 s1106 := by
  apply replay (s := s1106) 524288 4756819 31 [3,5,7,17,19,31,47,83,233] (prices [(43,20494/8396576573),(500953,1/2003811)] (1/2378409)) (1/2378409) [s1107] rfl
  · decide +kernel
  · exact addChild n1107 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1109 : Good 15 s1109 := by
  apply replay (s := s1109) 622478 6042945 31 [3,5,7,11,17,23,29,31,41,47,83,233] (prices [(43,2671969/1056013528416),(524287,1/524286)] (1/3021472)) (1/3021472) [s1110] rfl
  · decide +kernel
  · exact addChild n1110 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1113 : Good 15 s1113 := by
  apply replay (s := s1113) 131072 2471328 19 [3,5,7,11,13,19,29,109,131,233,317] (prices [(19,2053025/516880513377),(68071,1/1089135)] (2/2471327)) (2/2471327) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1117 : Good 15 s1117 := by
  apply replay (s := s1117) 131072 1255859 19 [3,5,7,17,19,83,89,269,317] (prices [(19,24634/7725410487),(34303,1/137211)] (1/627929)) (1/627929) [s1118] rfl
  · decide +kernel
  · exact addChild n1118 emptyChildren

private theorem n1128 : Good 15 s1128 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1129 : Good 15 s1129 := by
  apply replay (s := s1129) 882248 7158665 31 [3,5,7,31,47,71,233] (prices [(110281,1/1764495),(524287,1/524286)] (1/3579332)) (1/3579332) [s1130] rfl
  · decide +kernel
  · exact addChild n1130 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1132 : Good 15 s1132 := by
  apply replay (s := s1132) 524288 7492171 31 [3,5,7,13,31,47,71,137,173,179,233] (prices [(131071,1/2097135)] (1/3746085)) (1/3746085) [s1133] rfl
  · decide +kernel
  · exact addChild n1133 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1135 : Good 15 s1135 := by
  apply replay (s := s1135) 524288 5693212 31 [3,5,7,13,31,47,71,233] (prices [(131071,1/2097135),(441127,1/441126)] (2/5693211)) (2/5693211) [s1136] rfl
  · decide +kernel
  · exact addChild n1136 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1139 : Good 15 s1139 := by
  apply replay (s := s1139) 524288 7106059 31 [3,5,7,13,31,47,71,233] (prices [(43,13168/22723095213),(823,1/842751),(131071,1/2097135),(524287,1/524286)] (1/3553029)) (1/3553029) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1146 : Good 15 s1146 := by
  apply replay (s := s1146) 882248 6773773 31 [3,5,7,11,13,17,23,31,43,47,233] (prices [(8191,1/524223),(110281,1/1764495),(131071,1/2097135)] (1/3386886)) (1/3386886) [s1147,s1154,s1174] rfl
  · decide +kernel
  · exact addChild n1147 (addChild n1154 (addChild n1174 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1175 : Good 15 s1175 := by
  apply replay (s := s1175) 524222 10020917 19 [3,5,7,13,17,23,43,137] (prices [(110281,1/441123)] (1/5010458)) (1/5010458) [s1176] rfl
  · decide +kernel
  · exact addChild n1176 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1179 : Good 15 s1179 := by
  apply replay (s := s1179) 524222 3838963 19 [3,5,7,11,13,17,43] (prices [(151,16460/19948758921),(823,1/842751)] (1/1919481)) (1/1919481) [s1180,s1185] rfl
  · decide +kernel
  · exact addChild n1180 (addChild n1185 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n17 : Good 16 s17 := by
  apply replay (s := s17) 56264 704157 17 [3,5,11] (prices [(56263,1/225051)] (1/352078)) (1/352078) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n18 : Good 16 s18 := by
  apply replay (s := s18) 131072 787768 19 [3,5,11,23] (prices [(69247,1/69246)] (2/787767)) (2/787767) [s19] rfl
  · decide +kernel
  · exact addChild n19 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n26 : Good 16 s26 := by
  apply replay (s := s26) 262112 2275384 19 [3,5,7,11,13,379] (prices [(8191,1/524223),(69247,1/1107951)] (2/2275383)) (2/2275383) [s27,s40] rfl
  · decide +kernel
  · exact addChild n27 (addChild n40 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n42 : Good 16 s42 := by
  apply replay (s := s42) 138494 5699492 19 [3,5,7,41,379] (prices [(43,4376125/3771256303353),(8191,1/131055)] (2/5699491)) (2/5699491) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n51 : Good 16 s51 := by
  apply replay (s := s51) 1048574 43569786 31 [3,5,7,19,31,43,47,233] (prices [(5503,2/43569785),(246271,1/3940335),(524287,1/8388591)] (1/17723391)) (2/43569785) [s52] rfl
  · decide +kernel
  · exact addChild n52 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n54 : Good 16 s54 := by
  apply replay (s := s54) 1048574 13080780 31 [3,5,7,11,31,41,47,59,71,233,523] (fun _ => (2/13080779)) (2/13080779) [s55] rfl
  · decide +kernel
  · exact addChild n55 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n57 : Good 16 s57 := by
  apply replay (s := s57) 1144622 9993987 31 [3,5,7,19,31,47,233] (prices [(37,4356598/3200049332235)] (1/4996993)) (1/4996993) [s58,s61] rfl
  · decide +kernel
  · exact addChild n58 (addChild n61 emptyChildren)

private theorem n64 : Good 16 s64 := by
  exact enough (by decide +kernel)

private theorem n65 : Good 16 s65 := by
  exact enough (by decide +kernel)

private theorem n66 : Good 16 s66 := by
  exact enough (by decide +kernel)

private theorem n67 : Good 16 s67 := by
  exact enough (by decide +kernel)

private theorem n68 : Good 16 s68 := by
  exact enough (by decide +kernel)

private theorem n69 : Good 16 s69 := by
  exact enough (by decide +kernel)

private theorem n70 : Good 16 s70 := by
  exact enough (by decide +kernel)

private theorem n71 : Good 16 s71 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n72 : Good 16 s72 := by
  apply replay (s := s72) 5953952 84143598 31 [3,5,7,11,29,31,41,47,139,233] (prices [(43,276928/10049924802813),(4327,1/17723391)] (2/84143597)) (2/84143597) [s73,s74] rfl
  · decide +kernel
  · exact addChild n73 (addChild n74 emptyChildren)

private theorem n76 : Good 16 s76 := by
  exact enough (by decide +kernel)

private theorem n77 : Good 16 s77 := by
  exact enough (by decide +kernel)

private theorem n78 : Good 16 s78 := by
  exact enough (by decide +kernel)

private theorem n79 : Good 16 s79 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n80 : Good 16 s80 := by
  apply replay (s := s80) 524288 25505447 31 [3,5,7,19,31,47,233] (prices [(43,9775748/37964537552925),(246271,1/3940335)] (1/12752723)) (1/12752723) [s81,s82] rfl
  · decide +kernel
  · exact addChild n81 (addChild n82 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n83 : Good 16 s83 := by
  apply replay (s := s83) 524288 11767098 31 [3,5,7,19,23,31,47,233,509,751] (prices [(13,7826747/23183240331975)] (2/11767097)) (2/11767097) [s84] rfl
  · decide +kernel
  · exact addChild n84 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n87 : Good 16 s87 := by
  apply replay (s := s87) 1048574 12014093 31 [3,5,7,11,17,23,31,47,59,233,509] (prices [(13,405369789251/1516505351537533650),(37,5366651/3846882223170),(43,3030071/17882825765850)] (1/6007046)) (1/6007046) [s88] rfl
  · decide +kernel
  · exact addChild n88 emptyChildren

private theorem n92 : Good 16 s92 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n93 : Good 16 s93 := by
  apply replay (s := s93) 246248 1648274 19 [3,5,7,11,43] (prices [(8191,1/131055)] (2/1648273)) (2/1648273) [s94,s108,s121,s139] rfl
  · decide +kernel
  · exact addChild n94 (addChild n108 (addChild n121 (addChild n139 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n140 : Good 16 s140 := by
  apply replay (s := s140) 131072 827668 19 [3,5,43] (prices [(8191,1/131055),(15391,1/246255),(69247,1/69246)] (2/827667)) (2/827667) [s141,s147] rfl
  · decide +kernel
  · exact addChild n141 (addChild n147 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n150 : Good 16 s150 := by
  apply replay (s := s150) 56264 814325 17 [3,5,7,19,43,47] (prices [(56263,1/225051)] (1/407162)) (1/407162) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n151 : Good 16 s151 := by
  apply replay (s := s151) 131072 871238 19 [3,5,7,11,19,43,47] (prices [(13,1603411097/291243114152826),(37,464017/177392565570),(69247,1/69246)] (2/871237)) (2/871237) [s152] rfl
  · decide +kernel
  · exact addChild n152 emptyChildren

private theorem n174 : Good 16 s174 := by
  exact enough (by decide +kernel)

private theorem n175 : Good 16 s175 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n176 : Good 16 s176 := by
  apply replay (s := s176) 6034688 129793742 31 [3,5,7,31,47,233,673,1721] (prices [(524287,1/8388591),(6034687,2/129793741)] (1/62190591)) (2/129793741) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n179 : Good 16 s179 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n180 : Good 16 s180 := by
  apply replay (s := s180) 4194272 96975926 31 [3,5,7,31,47,233,1109] (prices [(4194271,1/16777083)] (2/96975925)) (2/96975925) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n197 : Good 16 s197 := by
  apply replay (s := s197) 131072 2353654 19 [3,5,7,11,19,31,41,43,181,229,233,331] (prices [(11,544297/282737273931),(13933,1/891711)] (2/2353653)) (2/2353653) [s198] rfl
  · decide +kernel
  · exact addChild n198 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n218 : Good 16 s218 := by
  apply replay (s := s218) 34304 467836 17 [3,5,7,17,41,181] (prices [(18301,1/73203)] (2/467835)) (2/467835) [s219] rfl
  · decide +kernel
  · exact addChild n219 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n225 : Good 16 s225 := by
  apply replay (s := s225) 18302 362754 17 [3,7,13,17,31,181] (prices [(18301,1/73203)] (2/362753)) (2/362753) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n246 : Good 16 s246 := by
  exact enough (by decide +kernel)

private theorem n247 : Good 16 s247 := by
  exact enough (by decide +kernel)

private theorem n248 : Good 16 s248 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n249 : Good 16 s249 := by
  apply replay (s := s249) 9281492 776349726 31 [3,5,7,11,13,31,41,47,59,83,89,97,157,233,373,383,743,1531] (prices [(11,1/369098751),(73,1/19136511),(210943,116845256/2283857946711411)] (2/776349725)) (2/776349725) [s250,s251,s252,s253,s254,s255,s256] rfl
  · decide +kernel
  · exact addChild n250 (addChild n251 (addChild n252 (addChild n253 (addChild n254 (addChild n255 (addChild n256 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n259 : Good 16 s259 := by
  apply replay (s := s259) 2215904 125050794 31 [3,5,7,11,19,31,47,97,233,383,743,1531] (prices [(11,119284331/360550322952183),(240607,1/3849711)] (2/125050793)) (2/125050793) [s260,s261,s262,s263] rfl
  · decide +kernel
  · exact addChild n260 (addChild n261 (addChild n262 (addChild n263 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n267 : Good 16 s267 := by
  apply replay (s := s267) 2215904 32997594 31 [3,5,7,13,19,31,41,47,89,97,137,233,569,743] (prices [(11,29708507/54265960584999),(103,18732713/235353352216920)] (2/32997593)) (2/32997593) [s268,s269,s270,s271,s275] rfl
  · decide +kernel
  · exact addChild n268 (addChild n269 (addChild n270 (addChild n271 (addChild n275 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n277 : Good 16 s277 := by
  apply replay (s := s277) 1048448 21006314 31 [3,5,7,31,41,47,59,233,1531] (prices [(69247,1/1107951)] (2/21006313)) (2/21006313) [s278,s279,s280] rfl
  · decide +kernel
  · exact addChild n278 (addChild n279 (addChild n280 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n285 : Good 16 s285 := by
  apply replay (s := s285) 1048574 13474822 31 [3,5,7,19,31,41,47,59,89,233,569,743] (prices [(11,3395245/7386640850601),(69247,1/1107951)] (2/13474821)) (2/13474821) [s286,s322,s334] rfl
  · decide +kernel
  · exact addChild n286 (addChild n322 (addChild n334 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n335 : Good 16 s335 := by
  apply replay (s := s335) 1048448 7818992 31 [3,5,7,31,47,233,743] (prices [(69247,1/1107951),(962431,1/962430)] (2/7818991)) (2/7818991) [s336] rfl
  · decide +kernel
  · exact addChild n336 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n339 : Good 16 s339 := by
  apply replay (s := s339) 524288 8002296 31 [3,5,7,11,13,19,23,31,47,229,233,383,569,743] (prices [(541,1/2215935),(8191,1/524223),(131071,1/2097135)] (2/8002295)) (2/8002295) [s340,s360,s365,s374] rfl
  · decide +kernel
  · exact addChild n340 (addChild n360 (addChild n365 (addChild n374 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n388 : Good 16 s388 := by
  apply replay (s := s388) 524288 5758085 31 [3,5,7,11,13,31,37,41,47,89,233,383,743] (prices [(11,130201642847/369535413902721210),(541,1/2215935),(8191,1/524223),(131071,1/2097135)] (1/2879042)) (1/2879042) [s389,s605] rfl
  · decide +kernel
  · exact addChild n389 (addChild n605 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n608 : Good 16 s608 := by
  apply replay (s := s608) 524288 4647328 31 [3,5,7,11,13,19,31,47,233,383,743] (prices [(541,1/2215935),(8191,1/524223),(131071,1/2097135)] (2/4647327)) (2/4647327) [s609,s617] rfl
  · decide +kernel
  · exact addChild n609 (addChild n617 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n618 : Good 16 s618 := by
  apply replay (s := s618) 524288 5081183 31 [3,5,7,11,13,19,31,37,47,89,233,569,743] (prices [(73,2059376/1222570498065),(541,1/2215935),(131071,1/2097135)] (1/2540591)) (1/2540591) [s619,s644,s649] rfl
  · decide +kernel
  · exact addChild n619 (addChild n644 (addChild n649 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n650 : Good 16 s650 := by
  apply replay (s := s650) 524288 4247759 31 [3,5,7,13,31,37,41,47,233] (prices [(8191,1/524223),(131071,1/2097135),(290047,1/290046)] (1/2123879)) (1/2123879) [s651] rfl
  · decide +kernel
  · exact addChild n651 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n656 : Good 16 s656 := by
  apply replay (s := s656) 524288 4437477 31 [3,5,7,11,23,31,47,233,383,743] (prices [(541,1/2215935),(8191,1/524223)] (1/2218738)) (1/2218738) [s657,s670] rfl
  · decide +kernel
  · exact addChild n657 (addChild n670 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n671 : Good 16 s671 := by
  apply replay (s := s671) 524222 3971500 19 [3,5,7,11,13,19,23,569,743] (fun _ => (2/3971499)) (2/3971499) [s672,s682] rfl
  · decide +kernel
  · exact addChild n672 (addChild n682 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n683 : Good 16 s683 := by
  apply replay (s := s683) 524288 3267886 31 [3,5,7,23,31,47,233] (prices [(8191,1/524223),(290047,1/290046)] (2/3267885)) (2/3267885) [s684] rfl
  · decide +kernel
  · exact addChild n684 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n689 : Good 16 s689 := by
  apply replay (s := s689) 524222 2488831 19 [3,5,7,13,37,41] (prices [(290047,1/290046)] (1/1244415)) (1/1244415) [s690] rfl
  · decide +kernel
  · exact addChild n690 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n695 : Good 16 s695 := by
  apply replay (s := s695) 290048 2846028 19 [3,5,11,13,31,229,331,569] (prices [(69247,1/1107951)] (2/2846027)) (2/2846027) [s696,s711,s713] rfl
  · decide +kernel
  · exact addChild n696 (addChild n711 (addChild n713 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n716 : Good 16 s716 := by
  apply replay (s := s716) 210944 18887664 19 [3,5,7,19,41,229,331,937] (prices [(11,7897988596454/1171537117511782715),(103,11189033/72704564500845)] (2/18887663)) (2/18887663) [s717] rfl
  · decide +kernel
  · exact addChild n717 emptyChildren

private theorem n730 : Good 16 s730 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n731 : Good 16 s731 := by
  apply replay (s := s731) 137414 10285159 19 [3,5,7,11,17,19,113,181,233] (prices [(73,1/74751),(541,1/2215935),(571,1/146175)] (1/5142579)) (1/5142579) [s732,s733,s768,s781,s804] rfl
  · decide +kernel
  · exact addChild n732 (addChild n733 (addChild n768 (addChild n781 (addChild n804 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n806 : Good 16 s806 := by
  apply replay (s := s806) 131072 873748 19 [3,7,11,23,29] (prices [(571,1/146175),(8191,1/131055)] (2/873747)) (2/873747) [s807,s913] rfl
  · decide +kernel
  · exact addChild n807 (addChild n913 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n914 : Good 16 s914 := by
  apply replay (s := s914) 74168 474096 17 [3,5,7] (prices [(127,2/474095),(571,1/146175),(8191,1/131055),(69247,1/69246)] (1/74751)) (2/474095) [s915] rfl
  · decide +kernel
  · exact addChild n915 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n936 : Good 16 s936 := by
  apply replay (s := s936) 524288 12721306 31 [3,5,7,11,13,17,29,31,41,43,47,73,79,83,233,317] (prices [(127,754903/592711042560),(131071,1/2097135)] (2/12721305)) (2/12721305) [s937,s938,s951] rfl
  · decide +kernel
  · exact addChild n937 (addChild n938 (addChild n951 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n985 : Good 16 s985 := by
  apply replay (s := s985) 524288 4909021 31 [3,5,7,11,17,29,31,43,47,73,233] (prices [(127,19507/19060088320),(274423,1/1097691)] (1/2454510)) (1/2454510) [s986,s993] rfl
  · decide +kernel
  · exact addChild n986 (addChild n993 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n994 : Good 16 s994 := by
  apply replay (s := s994) 500954 3417819 19 [3,5,17,43] (prices [(127,1010029/1194322321920)] (1/1708909)) (1/1708909) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n996 : Good 16 s996 := by
  apply replay (s := s996) 131072 1988039 19 [3,5,11,13,17,29,43,79,109,131,317] (prices [(19,743543/248977903044)] (1/994019)) (1/994019) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n999 : Good 16 s999 := by
  apply replay (s := s999) 131072 1024275 19 [3,5,17,43,79,89,269,317] (prices [(34303,1/137211)] (1/512137)) (1/512137) [s1000] rfl
  · decide +kernel
  · exact addChild n1000 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1004 : Good 16 s1004 := by
  apply replay (s := s1004) 524288 4276230 31 [3,5,7,17,19,29,31,37,47,73,83,167,233,263,317] (prices [(19,3653753/1330924961502),(43,3577223/1494554864187)] (2/4276229)) (2/4276229) [s1005,s1043,s1048,s1105,s1106,s1109] rfl
  · decide +kernel
  · exact addChild n1005 (addChild n1043 (addChild n1048 (addChild n1105 (addChild n1106 (addChild n1109 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1112 : Good 16 s1112 := by
  apply replay (s := s1112) 131072 1469668 19 [3,5,7,19,83,109,131,263,317] (prices [(19,20615/6027104367)] (2/1469667)) (2/1469667) [s1113] rfl
  · decide +kernel
  · exact addChild n1113 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1116 : Good 16 s1116 := by
  apply replay (s := s1116) 52322 744978 17 [3,5,7,13,17,19,83,167,317] (prices [(34303,1/137211)] (2/744977)) (2/744977) [s1117] rfl
  · decide +kernel
  · exact addChild n1117 emptyChildren

private theorem n1126 : Good 16 s1126 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1127 : Good 16 s1127 := by
  apply replay (s := s1127) 524288 4099661 31 [3,5,7,11,31,47,71,173,233] (prices [(110281,1/441123)] (1/2049830)) (1/2049830) [s1128,s1129] rfl
  · decide +kernel
  · exact addChild n1128 (addChild n1129 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1131 : Good 16 s1131 := by
  apply replay (s := s1131) 524288 4644166 31 [3,5,7,11,13,31,47,71,173,233] (prices [(43,13168/22723095213),(823,1/842751),(131071,1/2097135)] (2/4644165)) (2/4644165) [s1132,s1135,s1139] rfl
  · decide +kernel
  · exact addChild n1132 (addChild n1135 (addChild n1139 emptyChildren))

private theorem n1142 : Good 16 s1142 := by
  exact enough (by decide +kernel)

private theorem n1143 : Good 16 s1143 := by
  exact enough (by decide +kernel)

private theorem n1144 : Good 16 s1144 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1145 : Good 16 s1145 := by
  apply replay (s := s1145) 262112 2344420 19 [3,5,7,11,17,43] (prices [(8191,1/524223),(110281,1/441123)] (2/2344419)) (2/2344419) [s1146,s1175] rfl
  · decide +kernel
  · exact addChild n1146 (addChild n1175 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1178 : Good 16 s1178 := by
  apply replay (s := s1178) 262112 2810054 19 [3,5,7,11,13,17,43] (prices [(67,47444671450/14671137142308969),(823,1815871/1396852055823),(8191,1/524223)] (2/2810053)) (2/2810053) [s1179] rfl
  · decide +kernel
  · exact addChild n1179 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1191 : Good 16 s1191 := by
  apply replay (s := s1191) 8192 186656 17 [3,5,7] (prices [(103,1/6591),(4831,1/4830),(8191,1/8190)] (2/186655)) (2/186655) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n16 : Good 17 s16 := by
  apply replay (s := s16) 69248 541412 17 [3,5,11,23] (fun _ => (2/541411)) (2/541411) [s17,s18] rfl
  · decide +kernel
  · exact addChild n17 (addChild n18 emptyChildren)

private theorem n24 : Good 17 s24 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n25 : Good 17 s25 := by
  apply replay (s := s25) 138494 1303708 19 [3,5,7,83,257] (prices [(8191,1/131055)] (2/1303707)) (2/1303707) [s26,s42] rfl
  · decide +kernel
  · exact addChild n26 (addChild n42 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n43 : Good 17 s43 := by
  apply replay (s := s43) 131072 1173605 19 [3,5,7,11,13] (prices [(43,493751/54602512902),(8191,1/131055)] (1/586802)) (1/586802) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n46 : Good 17 s46 := by
  exact enough (by decide +kernel)

private theorem n47 : Good 17 s47 := by
  exact enough (by decide +kernel)

private theorem n48 : Good 17 s48 := by
  exact enough (by decide +kernel)

private theorem n49 : Good 17 s49 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n50 : Good 17 s50 := by
  apply replay (s := s50) 524288 9630580 31 [3,5,7,19,31,43,47,233] (prices [(246271,1/3940335)] (2/9630579)) (2/9630579) [s51] rfl
  · decide +kernel
  · exact addChild n51 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n53 : Good 17 s53 := by
  apply replay (s := s53) 524288 5951268 31 [3,5,7,17,23,31,47,59,71,233,523] (fun _ => (2/5951267)) (2/5951267) [s54] rfl
  · decide +kernel
  · exact addChild n54 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n56 : Good 17 s56 := by
  apply replay (s := s56) 572312 7369820 31 [3,5,7,31,43,47,59,233] (prices [(13,5080573/8435664333237),(37,6089029/4719595238505),(524287,1/524286)] (2/7369819)) (2/7369819) [s57] rfl
  · decide +kernel
  · exact addChild n57 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n63 : Good 17 s63 := by
  apply replay (s := s63) 1048448 22895105 31 [3,5,7,11,13,31,47,83,139,233,1531] (prices [(43,8470577/34079076115200)] (1/11447552)) (1/11447552) [s64,s65,s66,s67,s68,s69,s70,s71,s72] rfl
  · decide +kernel
  · exact addChild n64 (addChild n65 (addChild n66 (addChild n67 (addChild n68 (addChild n69 (addChild n70 (addChild n71 (addChild n72 emptyChildren))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n75 : Good 17 s75 := by
  apply replay (s := s75) 524288 6683515 31 [3,5,7,11,13,17,19,23,31,41,47,59,79,83,97,181,233,503,509] (prices [(37,900454/713348158005)] (1/3341757)) (1/3341757) [s76,s77,s78,s79,s80,s83,s87] rfl
  · decide +kernel
  · exact addChild n76 (addChild n77 (addChild n78 (addChild n79 (addChild n80 (addChild n83 (addChild n87 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n91 : Good 17 s91 := by
  apply replay (s := s91) 69248 1775611 17 [3,5,7,11,43] (prices [(8191,1/131055),(15391,1/61563)] (1/887805)) (1/887805) [s92,s93,s140] rfl
  · decide +kernel
  · exact addChild n92 (addChild n93 (addChild n140 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n149 : Good 17 s149 := by
  apply replay (s := s149) 69248 640873 17 [3,5,7,11,19,47,79,181] (prices [(13,65767/13152295620)] (1/320436)) (1/320436) [s150,s151] rfl
  · decide +kernel
  · exact addChild n150 (addChild n151 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n155 : Good 17 s155 := by
  apply replay (s := s155) 16382 175100 17 [3,5,7,83,181] (prices [(541,1/34623),(15391,1/15390)] (2/175099)) (2/175099) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n171 : Good 17 s171 := by
  exact enough (by decide +kernel)

private theorem n172 : Good 17 s172 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n173 : Good 17 s173 := by
  apply replay (s := s173) 6034688 83723600 31 [3,5,7,31,37,47,223,233,673,743] (prices [(524287,1/8388591)] (2/83723599)) (2/83723599) [s174,s175,s176] rfl
  · decide +kernel
  · exact addChild n174 (addChild n175 (addChild n176 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n178 : Good 17 s178 := by
  apply replay (s := s178) 4194272 50381258 31 [3,5,7,11,13,17,31,47,71,233,881,1109] (fun _ => (2/50381257)) (2/50381257) [s179,s180] rfl
  · decide +kernel
  · exact addChild n179 (addChild n180 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n184 : Good 17 s184 := by
  apply replay (s := s184) 149504 2992249 19 [3,5,11,13,19,23] (fun _ => (1/1496124)) (1/1496124) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n196 : Good 17 s196 := by
  apply replay (s := s196) 16382 406571 17 [3,5,7,11,41,229] (prices [(8191,1/131055)] (1/203285)) (1/203285) [s197] rfl
  · decide +kernel
  · exact addChild n197 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n209 : Good 17 s209 := by
  apply replay (s := s209) 16382 354979 17 [3,5,7,41,181,229] (fun _ => (1/177489)) (1/177489) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n217 : Good 17 s217 := by
  apply replay (s := s217) 18302 252610 17 [3,5,7,19,41,181] (prices [(67,1/17151)] (2/252609)) (2/252609) [s218] rfl
  · decide +kernel
  · exact addChild n218 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n222 : Good 17 s222 := by
  apply replay (s := s222) 18302 239686 17 [3,5,7,17,41] (prices [(67,1/17151),(18301,1/73203)] (2/239685)) (2/239685) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n224 : Good 17 s224 := by
  apply replay (s := s224) 18302 202344 17 [3,7,13,19,31,181] (fun _ => (2/202343)) (2/202343) [s225] rfl
  · decide +kernel
  · exact addChild n225 emptyChildren

private theorem n241 : Good 17 s241 := by
  exact enough (by decide +kernel)

private theorem n242 : Good 17 s242 := by
  exact enough (by decide +kernel)

private theorem n243 : Good 17 s243 := by
  exact enough (by decide +kernel)

private theorem n244 : Good 17 s244 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n245 : Good 17 s245 := by
  apply replay (s := s245) 962432 7178247 31 [3,5,7,19,31,41,47,59,89,199,229,233,383,569,743] (prices [(11,1944580/5902467105789),(8191,1/524223),(69247,1/1107951)] (1/3589123)) (1/3589123) [s246,s247,s248,s249,s259,s267,s277,s285,s335] rfl
  · decide +kernel
  · exact addChild n246 (addChild n247 (addChild n248 (addChild n249 (addChild n259 (addChild n267 (addChild n277 (addChild n285 (addChild n335 emptyChildren))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n338 : Good 17 s338 := by
  apply replay (s := s338) 290048 3422514 19 [3,5,7,11,13,19,37,89,199,229,383,569,743] (prices [(73,2460083/1646964593295),(8191,1/524223)] (2/3422513)) (2/3422513) [s339,s388,s608,s618,s650] rfl
  · decide +kernel
  · exact addChild n339 (addChild n388 (addChild n608 (addChild n618 (addChild n650 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n655 : Good 17 s655 := by
  apply replay (s := s655) 290048 2771636 19 [3,5,7,11,13,23,229,383,569] (prices [(8191,1/524223)] (2/2771635)) (2/2771635) [s656,s671,s683] rfl
  · decide +kernel
  · exact addChild n656 (addChild n671 (addChild n683 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n686 : Good 17 s686 := by
  apply replay (s := s686) 210944 19209533 19 [3,5,7,11,37,41,89,743] (prices [(11,734212012391/1232806322119921830),(541,1/2215935),(8191,1/131055)] (1/9604766)) (1/9604766) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n687 : Good 17 s687 := by
  apply replay (s := s687) 240608 5936462 19 [3,5,7,11,19,743] (prices [(541,1/2215935),(8191,1/131055)] (2/5936461)) (2/5936461) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n688 : Good 17 s688 := by
  apply replay (s := s688) 290048 2257844 19 [3,5,7,11,13,37,89] (prices [(73,26437/22173631005),(262111,1/262110)] (2/2257843)) (2/2257843) [s689] rfl
  · decide +kernel
  · exact addChild n689 emptyChildren

private theorem n692 : Good 17 s692 := by
  exact enough (by decide +kernel)

private theorem n693 : Good 17 s693 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n694 : Good 17 s694 := by
  apply replay (s := s694) 138494 1505485 19 [3,5,31,41,59,229,331] (prices [(103,1/105471)] (1/752742)) (1/752742) [s695,s716] rfl
  · decide +kernel
  · exact addChild n695 (addChild n716 emptyChildren)

private theorem n727 : Good 17 s727 := by
  exact enough (by decide +kernel)

private theorem n728 : Good 17 s728 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n729 : Good 17 s729 := by
  apply replay (s := s729) 69248 396535 17 [3,5,7,11] (prices [(127,43187/4540710834),(541,1/198267),(571,1/146175),(8191,1/131055)] (979735771/56127726619074)) (1/198267) [s730,s731,s806,s914] rfl
  · decide +kernel
  · exact addChild n730 (addChild n731 (addChild n806 (addChild n914 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n916 : Good 17 s916 := by
  apply replay (s := s916) 9344 290375 17 [3,5,7,11,41] (prices [(541,1/34623)] (1/145187)) (1/145187) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n935 : Good 17 s935 := by
  apply replay (s := s935) 500954 3248652 19 [3,5,7,11,17,29,41,43,73,79,167,263,317] (prices [(127,264413/324345315840)] (2/3248651)) (2/3248651) [s936,s985,s994] rfl
  · decide +kernel
  · exact addChild n936 (addChild n985 (addChild n994 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n995 : Good 17 s995 := by
  apply replay (s := s995) 131072 1188847 19 [3,5,17,43,79,109,131,263,317] (prices [(19,114649/49629565116)] (1/594423)) (1/594423) [s996] rfl
  · decide +kernel
  · exact addChild n996 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n998 : Good 17 s998 := by
  apply replay (s := s998) 52322 619824 17 [3,5,7,13,79,167,317] (prices [(34303,1/137211)] (2/619823)) (2/619823) [s999] rfl
  · decide +kernel
  · exact addChild n999 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1003 : Good 17 s1003 := by
  apply replay (s := s1003) 68072 1038830 17 [3,5,7,11,13,17,19,37,83,97,167,181,263,317] (prices [(19,620527/217272124179),(127,766543/141429296547)] (2/1038829)) (2/1038829) [s1004,s1112] rfl
  · decide +kernel
  · exact addChild n1004 (addChild n1112 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1115 : Good 17 s1115 := by
  apply replay (s := s1115) 34304 1379202 17 [3,5,7,11,19,83,167,181,317] (prices [(19,960899/288461268351),(26161,1/26160)] (2/1379201)) (2/1379201) [s1116] rfl
  · decide +kernel
  · exact addChild n1116 emptyChildren

private theorem n1123 : Good 17 s1123 := by
  exact enough (by decide +kernel)

private theorem n1124 : Good 17 s1124 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1125 : Good 17 s1125 := by
  apply replay (s := s1125) 131072 1978152 19 [3,5,7,11,19,71,83,139,173] (prices [(43,10415873578/2941020281946915),(823,219575/62329559859)] (2/1978151)) (2/1978151) [s1126,s1127,s1131] rfl
  · decide +kernel
  · exact addChild n1126 (addChild n1127 (addChild n1131 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1141 : Good 17 s1141 := by
  apply replay (s := s1141) 131072 1600814 19 [3,5,7,13,17,43] (prices [(67,1159687/353080117719),(8191,1/131055)] (2/1600813)) (2/1600813) [s1142,s1143,s1144,s1145,s1178] rfl
  · decide +kernel
  · exact addChild n1142 (addChild n1143 (addChild n1144 (addChild n1145 (addChild n1178 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1187 : Good 17 s1187 := by
  apply replay (s := s1187) 16382 736780 17 [3,5,7,13,17,19,83,127,181] (prices [(43,151223/34764917115),(67,238849/2484418788)] (2/736779)) (2/736779) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1190 : Good 17 s1190 := by
  apply replay (s := s1190) 8192 43826 17 [3,5,7] (prices [(103,1/6591),(4831,1/4830)] (2/43825)) (2/43825) [s1191] rfl
  · decide +kernel
  · exact addChild n1191 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1200 : Good 17 s1200 := by
  apply replay (s := s1200) 824 59456 13 [3,5,17,23,29] (prices [(43,1/2751),(151,1/2415),(541,1/2163)] (2/59455)) (2/59455) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n12 : Good 18 s12 := by
  exact enough (by decide +kernel)

private theorem n13 : Good 18 s13 := by
  exact enough (by decide +kernel)

private theorem n14 : Good 18 s14 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n15 : Good 18 s15 := by
  apply replay (s := s15) 50894 379805 17 [3,5,7,79] (prices [(541,1/34623),(25447,1/189902)] (2164/324659871)) (1/189902) [s16] rfl
  · decide +kernel
  · exact addChild n16 emptyChildren

private theorem n21 : Good 18 s21 := by
  exact enough (by decide +kernel)

private theorem n22 : Good 18 s22 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n23 : Good 18 s23 := by
  apply replay (s := s23) 131072 801030 19 [3,5,7,11,83,257] (prices [(43,614927/74536549479),(8191,1/131055)] (2/801029)) (2/801029) [s24,s25,s43] rfl
  · decide +kernel
  · exact addChild n24 (addChild n25 (addChild n43 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n45 : Good 18 s45 := by
  apply replay (s := s45) 524288 4506915 31 [3,5,7,11,13,17,19,23,31,43,47,79,97,233] (prices [(13,1967302/644837987835),(37,84898/75952768185)] (1/2253457)) (1/2253457) [s46,s47,s48,s49,s50,s53,s56] rfl
  · decide +kernel
  · exact addChild n46 (addChild n47 (addChild n48 (addChild n49 (addChild n50 (addChild n53 (addChild n56 emptyChildren))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n62 : Good 18 s62 := by
  apply replay (s := s62) 16382 528071 17 [3,5,7,11,13,17,19,31,41,47,79,83] (prices [(13,45652/1889170425),(8191,1/131055)] (1/264035)) (1/264035) [s63,s75] rfl
  · decide +kernel
  · exact addChild n63 (addChild n75 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n90 : Good 18 s90 := by
  apply replay (s := s90) 16382 302632 17 [3,5,7,11,19,79] (prices [(13,2164/324659871),(541,1/34623),(8191,1/131055)] (2/302631)) (2/302631) [s91,s149] rfl
  · decide +kernel
  · exact addChild n91 (addChild n149 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n154 : Good 18 s154 := by
  apply replay (s := s154) 16382 129108 17 [3,5,7,83] (prices [(541,1/34623),(15391,1/15390)] (2/129107)) (2/129107) [s155] rfl
  · decide +kernel
  · exact addChild n155 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n170 : Good 18 s170 := by
  apply replay (s := s170) 524288 11034265 31 [3,5,7,19,31,47,223,229,233,673] (prices [(11,1587599/1387255255740)] (1/5517132)) (1/5517132) [s171,s172,s173] rfl
  · decide +kernel
  · exact addChild n171 (addChild n172 (addChild n173 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n177 : Good 18 s177 := by
  apply replay (s := s177) 131072 2461355 19 [3,5,7,17,881] (fun _ => (1/1230677)) (1/1230677) [s178] rfl
  · decide +kernel
  · exact addChild n178 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n181 : Good 18 s181 := by
  apply replay (s := s181) 131072 2702322 19 [3,5,7,11,13,19,229,881,1013] (fun _ => (2/2702321)) (2/2702321) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n183 : Good 18 s183 := by
  apply replay (s := s183) 149504 1794836 19 [3,5,11,13,19,59] (fun _ => (2/1794835)) (2/1794835) [s184] rfl
  · decide +kernel
  · exact addChild n184 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n186 : Good 18 s186 := by
  apply replay (s := s186) 131072 1150151 19 [3,5,11,13,229] (prices [(73,1/74751)] (1/575075)) (1/575075) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n195 : Good 18 s195 := by
  apply replay (s := s195) 16382 206116 17 [3,5,7,41,229] (fun _ => (2/206115)) (2/206115) [s196,s209] rfl
  · decide +kernel
  · exact addChild n196 (addChild n209 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n210 : Good 18 s210 := by
  apply replay (s := s210) 13934 165929 17 [3,5,7,11,17] (prices [(73,1/74751),(8191,1/8190)] (1/82964)) (1/82964) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n216 : Good 18 s216 := by
  apply replay (s := s216) 18302 166856 17 [3,5,7,19,41] (prices [(67,1/17151)] (2/166855)) (2/166855) [s217,s222] rfl
  · decide +kernel
  · exact addChild n217 (addChild n222 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n223 : Good 18 s223 := by
  apply replay (s := s223) 16382 135438 17 [3,7,13,31] (prices [(9151,1/9150)] (2/135437)) (2/135437) [s224] rfl
  · decide +kernel
  · exact addChild n224 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n226 : Good 18 s226 := by
  apply replay (s := s226) 16382 132880 17 [3,5,7,181] (prices [(67,1/17151),(9151,1/9150)] (2/132879)) (2/132879) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n238 : Good 18 s238 := by
  exact enough (by decide +kernel)

private theorem n239 : Good 18 s239 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n240 : Good 18 s240 := by
  apply replay (s := s240) 262112 1811911 19 [3,5,7,11,13,17,29,37,59,199,229] (prices [(11,84548/14598256885),(8191,1/524223)] (1/905955)) (1/905955) [s241,s242,s243,s244,s245,s338,s655,s686,s687,s688] rfl
  · decide +kernel
  · exact addChild n241 (addChild n242 (addChild n243 (addChild n244 (addChild n245 (addChild n338 (addChild n655 (addChild n686 (addChild n687 (addChild n688 emptyChildren)))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n691 : Good 18 s691 := by
  apply replay (s := s691) 69248 2618738 17 [3,5,7,11,13,31,41,59,229,331] (prices [(103,1/105471)] (2/2618737)) (2/2618737) [s692,s693,s694] rfl
  · decide +kernel
  · exact addChild n692 (addChild n693 (addChild n694 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n718 : Good 18 s718 := by
  apply replay (s := s718) 13184 3661885 17 [3,5,7,13,17,19,29,229,263,743] (prices [(73,1/74751),(541,1/34623)] (1/1830942)) (1/1830942) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n719 : Good 18 s719 := by
  apply replay (s := s719) 18128 289936 17 [3,5,7] (prices [(541,1/34623),(18127,2/289935)] (1/74751)) (2/289935) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n726 : Good 18 s726 := by
  apply replay (s := s726) 9344 142637 17 [3,5,7,11,17,23] (prices [(73,15512/165279465),(541,1/34623)] (1/71318)) (1/71318) [s727,s728,s729,s916] rfl
  · decide +kernel
  · exact addChild n727 (addChild n728 (addChild n729 (addChild n916 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n917 : Good 18 s917 := by
  apply replay (s := s917) 1664 25773 13 [3,5,7,13,17,23,37,53] (prices [(73,1/4671),(541,1/2163)] (1/12886)) (1/12886) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n933 : Good 18 s933 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n934 : Good 18 s934 := by
  apply replay (s := s934) 68072 876655 17 [3,5,7,11,17,43,73,79,97,167,263,317] (prices [(67,11192/2210190843)] (1/438327)) (1/438327) [s935,s995] rfl
  · decide +kernel
  · exact addChild n935 (addChild n995 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n997 : Good 18 s997 := by
  apply replay (s := s997) 34304 386845 17 [3,5,7,11,167,317] (prices [(26161,1/26160)] (1/193422)) (1/193422) [s998] rfl
  · decide +kernel
  · exact addChild n998 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1002 : Good 18 s1002 := by
  apply replay (s := s1002) 16382 1205484 17 [3,5,7,13,17,19,37,83,97,167,263,317] (prices [(19,790451/125078505114),(67,1/17151),(8191,1/131055)] (2/1205483)) (2/1205483) [s1003] rfl
  · decide +kernel
  · exact addChild n1003 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1114 : Good 18 s1114 := by
  apply replay (s := s1114) 26162 349799 17 [3,5,7,11,13,19,37,83,97,167,181,227,317] (prices [(67,1/17151),(103,1/105471)] (1/174899)) (1/174899) [s1115] rfl
  · decide +kernel
  · exact addChild n1115 emptyChildren

private theorem n1121 : Good 18 s1121 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1122 : Good 18 s1122 := by
  apply replay (s := s1122) 9662 252819 17 [3,5,7,19,29,83] (prices [(67,1/17151),(4831,1/77295)] (1/126409)) (1/126409) [s1123,s1124,s1125] rfl
  · decide +kernel
  · exact addChild n1123 (addChild n1124 (addChild n1125 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1140 : Good 18 s1140 := by
  apply replay (s := s1140) 8192 208433 17 [3,5,7,13,29] (prices [(67,23525/263562264)] (1/104216)) (1/104216) [s1141] rfl
  · decide +kernel
  · exact addChild n1141 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1186 : Good 18 s1186 := by
  apply replay (s := s1186) 16382 171952 17 [3,5,7,13,83,127] (prices [(67,50573/579818772)] (2/171951)) (2/171951) [s1187] rfl
  · decide +kernel
  · exact addChild n1187 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1189 : Good 18 s1189 := by
  apply replay (s := s1189) 5504 34639 13 [3,5,7,17] (prices [(103,1/6591),(4831,1/4830)] (1/17319)) (1/17319) [s1190] rfl
  · decide +kernel
  · exact addChild n1190 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1199 : Good 18 s1199 := by
  apply replay (s := s1199) 824 11755 13 [3,5,17,23] (prices [(43,1/2751),(151,1/2415),(541,1/2163)] (1/5877)) (1/5877) [s1200] rfl
  · decide +kernel
  · exact addChild n1200 emptyChildren

private theorem n9 : Good 19 s9 := by
  exact enough (by decide +kernel)

private theorem n10 : Good 19 s10 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n11 : Good 19 s11 := by
  apply replay (s := s11) 25448 237832 17 [3,5,7,79,137] (prices [(541,1/34623)] (2/237831)) (2/237831) [s12,s13,s14,s15] rfl
  · decide +kernel
  · exact addChild n12 (addChild n13 (addChild n14 (addChild n15 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n20 : Good 19 s20 := by
  apply replay (s := s20) 8192 156723 17 [3,5,7,83,257] (prices [(541,1/34623)] (1/78361)) (1/78361) [s21,s22,s23] rfl
  · decide +kernel
  · exact addChild n21 (addChild n22 (addChild n23 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n44 : Good 19 s44 := by
  apply replay (s := s44) 8192 159286 17 [3,5,7,11,13,17,19,83] (prices [(13,9593/81713205)] (2/159285)) (2/159285) [s45,s62] rfl
  · decide +kernel
  · exact addChild n45 (addChild n62 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n89 : Good 19 s89 := by
  apply replay (s := s89) 8192 126205 17 [3,5,7,19] (prices [(13,18469/161856630),(541,1/34623)] (1/63102)) (1/63102) [s90] rfl
  · decide +kernel
  · exact addChild n90 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n153 : Good 19 s153 := by
  apply replay (s := s153) 15392 117720 17 [3,5,7,11,19,31,79,83] (prices [(541,1/34623),(8191,1/8190)] (2/117719)) (2/117719) [s154] rfl
  · decide +kernel
  · exact addChild n154 emptyChildren

private theorem n164 : Good 19 s164 := by
  exact enough (by decide +kernel)

private theorem n165 : Good 19 s165 := by
  exact enough (by decide +kernel)

private theorem n166 : Good 19 s166 := by
  exact enough (by decide +kernel)

private theorem n167 : Good 19 s167 := by
  exact enough (by decide +kernel)

private theorem n168 : Good 19 s168 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n169 : Good 19 s169 := by
  apply replay (s := s169) 131072 1334695 19 [3,5,7,19,229,881] (fun _ => (1/667347)) (1/667347) [s170,s177,s181] rfl
  · decide +kernel
  · exact addChild n170 (addChild n177 (addChild n181 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n182 : Good 19 s182 := by
  apply replay (s := s182) 131072 1026952 19 [3,5,7,19] (prices [(73,1/74751)] (2/1026951)) (2/1026951) [s183] rfl
  · decide +kernel
  · exact addChild n183 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n185 : Good 19 s185 := by
  apply replay (s := s185) 131072 741560 19 [3,5,7,229] (prices [(73,1/74751)] (2/741559)) (2/741559) [s186] rfl
  · decide +kernel
  · exact addChild n186 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n187 : Good 19 s187 := by
  apply replay (s := s187) 94292 608944 17 [3,5,17,23] (prices [(73,1/74751)] (2/608943)) (2/608943) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n189 : Good 19 s189 := by
  exact enough (by decide +kernel)

private theorem n190 : Good 19 s190 := by
  exact enough (by decide +kernel)

private theorem n191 : Good 19 s191 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n192 : Good 19 s192 := by
  apply replay (s := s192) 34304 481916 17 [3,5,11] (prices [(2287,2/481915),(34303,1/137211)] (1/74751)) (2/481915) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n194 : Good 19 s194 := by
  apply replay (s := s194) 13934 118787 17 [3,5,7,17,29] (prices [(8191,1/8190)] (1/59393)) (1/59393) [s195,s210] rfl
  · decide +kernel
  · exact addChild n195 (addChild n210 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n211 : Good 19 s211 := by
  apply replay (s := s211) 9344 93423 17 [3,5,7,41] (prices [(6967,1/6966)] (1/46711)) (1/46711) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n213 : Good 19 s213 := by
  apply replay (s := s213) 8192 113487 17 [3,5,7,13,17] (prices [(67,1/17151),(7591,1/30363),(8191,1/8190)] (1/56743)) (1/56743) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n215 : Good 19 s215 := by
  apply replay (s := s215) 16382 104604 17 [3,5,7] (prices [(67,1/17151),(9151,1/9150)] (2/104603)) (2/104603) [s216,s223,s226] rfl
  · decide +kernel
  · exact addChild n216 (addChild n223 (addChild n226 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n227 : Good 19 s227 := by
  apply replay (s := s227) 9344 121090 17 [3,5,7,13,41,79] (prices [(11,9387/246254663),(67,1/17151),(8191,1/8190)] (2/121089)) (2/121089) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n228 : Good 19 s228 := by
  apply replay (s := s228) 9782 102099 17 [3,5,7,13,31,79] (prices [(11,32746/934349847),(8191,1/8190)] (1/51049)) (1/51049) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n237 : Good 19 s237 := by
  apply replay (s := s237) 18128 212188 17 [3,5,7,11,13,17,19,23,29,59,229] (prices [(73,1/74751),(103,1/105471),(541,1/34623)] (2/212187)) (2/212187) [s238,s239,s240,s691,s718,s719] rfl
  · decide +kernel
  · exact addChild n238 (addChild n239 (addChild n240 (addChild n691 (addChild n718 (addChild n719 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n720 : Good 19 s720 := by
  apply replay (s := s720) 824 38786 13 [3,5,7,11,13,23,29] (prices [(73,1/4671),(271,1/17343),(823,2/38785)] (3794/34460541)) (2/38785) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n722 : Good 19 s722 := by
  apply replay (s := s722) 824 14061 13 [3,5,19,23,29] (prices [(73,1/4671)] (1/7030)) (1/7030) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n725 : Good 19 s725 := by
  apply replay (s := s725) 1664 53621 13 [3,5,7,11,13,17,19,23,37] (prices [(13,1258/2211825),(73,1/4671),(127,1/26810),(541,1/2163)] (257977/842705325)) (1/26810) [s726,s917] rfl
  · decide +kernel
  · exact addChild n726 (addChild n917 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n918 : Good 19 s918 := by
  apply replay (s := s918) 572 14599 13 [3,5,7,11,13,17,23] (prices [(73,1/4671),(571,1/2283)] (1/7299)) (1/7299) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n922 : Good 19 s922 := by
  apply replay (s := s922) 542 5946 13 [3,5,7,17,19,23] (prices [(11,4319/4833285),(103,1/411),(541,1/2163)] (2/5945)) (2/5945) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n928 : Good 19 s928 := by
  exact enough (by decide +kernel)

private theorem n929 : Good 19 s929 := by
  exact enough (by decide +kernel)

private theorem n930 : Good 19 s930 := by
  exact enough (by decide +kernel)

private theorem n931 : Good 19 s931 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n932 : Good 19 s932 := by
  apply replay (s := s932) 26162 302321 17 [3,5,7,11,17,37,71,97,167,227,317] (prices [(67,1/17151),(103,1/105471)] (1/151160)) (1/151160) [s933,s934,s997] rfl
  · decide +kernel
  · exact addChild n933 (addChild n934 (addChild n997 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1001 : Good 19 s1001 := by
  apply replay (s := s1001) 16382 684201 17 [3,5,7,13,17,19,37,67,71,83,97,167,317] (prices [(67,1/17151),(103,281127109/3869021686200),(127,16823/4436951475),(8191,1/131055)] (1/342100)) (1/342100) [s1002,s1114] rfl
  · decide +kernel
  · exact addChild n1002 (addChild n1114 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1120 : Good 19 s1120 := by
  apply replay (s := s1120) 8192 92141 17 [3,5,7,13,17,23,29,83] (prices [(67,17977/233022060)] (1/46070)) (1/46070) [s1121,s1122,s1140,s1186] rfl
  · decide +kernel
  · exact addChild n1121 (addChild n1122 (addChild n1140 (addChild n1186 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1188 : Good 19 s1188 := by
  apply replay (s := s1188) 4832 27963 13 [3,5,7] (prices [(43,1/2751),(103,1/6591)] (1/13981)) (1/13981) [s1189] rfl
  · decide +kernel
  · exact addChild n1189 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1194 : Good 19 s1194 := by
  apply replay (s := s1194) 1118 12192 13 [3,5,7,17,23] (prices [(67,1/1071),(151,1/2415)] (2/12191)) (2/12191) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1198 : Good 19 s1198 := by
  apply replay (s := s1198) 542 7266 13 [3,5,7,11,17,23] (prices [(43,1/2751),(103,1/411),(151,1/2415)] (2/7265)) (2/7265) [s1199] rfl
  · decide +kernel
  · exact addChild n1199 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n8 : Good 20 s8 := by
  apply replay (s := s8) 8192 71540 17 [3,5,7,11,17,19,23,31] (prices [(13,56149/550492605),(541,1/34623)] (2/71539)) (2/71539) [s9,s10,s11,s20,s44,s89,s153] rfl
  · decide +kernel
  · exact addChild n9 (addChild n10 (addChild n11 (addChild n20 (addChild n44 (addChild n89 (addChild n153 emptyChildren))))))

private theorem n158 : Good 20 s158 := by
  exact enough (by decide +kernel)

private theorem n159 : Good 20 s159 := by
  exact enough (by decide +kernel)

private theorem n160 : Good 20 s160 := by
  exact enough (by decide +kernel)

private theorem n161 : Good 20 s161 := by
  exact enough (by decide +kernel)

private theorem n162 : Good 20 s162 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n163 : Good 20 s163 := by
  apply replay (s := s163) 94292 580724 17 [3,5,7,11,13,17,19,23,29,79,127,229] (prices [(73,1/74751)] (2/580723)) (2/580723) [s164,s165,s166,s167,s168,s169,s182,s185,s187] rfl
  · decide +kernel
  · exact addChild n164 (addChild n165 (addChild n166 (addChild n167 (addChild n168 (addChild n169 (addChild n182 (addChild n185 (addChild n187 emptyChildren))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n188 : Good 20 s188 := by
  apply replay (s := s188) 34304 308544 17 [3,5,7,11,17] (prices [(73,1/74751)] (2/308543)) (2/308543) [s189,s190,s191,s192] rfl
  · decide +kernel
  · exact addChild n189 (addChild n190 (addChild n191 (addChild n192 emptyChildren)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n193 : Good 20 s193 := by
  apply replay (s := s193) 9344 66739 17 [3,5,7,29] (prices [(6967,1/6966)] (1/33369)) (1/33369) [s194,s211] rfl
  · decide +kernel
  · exact addChild n194 (addChild n211 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n212 : Good 20 s212 := by
  apply replay (s := s212) 8192 64703 17 [3,5,7,13,17] (prices [(67,1/17151),(7591,1/30363)] (1/32351)) (1/32351) [s213] rfl
  · decide +kernel
  · exact addChild n213 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n214 : Good 20 s214 := by
  apply replay (s := s214) 9782 88377 17 [3,5,7,13,29,79] (prices [(13,29005/670906404),(67,1/17151),(8191,1/8190)] (1/44188)) (1/44188) [s215,s227,s228] rfl
  · decide +kernel
  · exact addChild n215 (addChild n227 (addChild n228 emptyChildren))

private theorem n230 : Good 20 s230 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n231 : Good 20 s231 := by
  apply replay (s := s231) 824 9253 13 [3,5,7,23,29] (prices [(11,1271/1253646),(67,1/1071)] (1/4626)) (1/4626) [] rfl
  · decide +kernel
  · exact emptyChildren

private theorem n235 : Good 20 s235 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n236 : Good 20 s236 := by
  apply replay (s := s236) 824 15105 13 [3,5,7,11,13,19,23] (prices [(73,1/4671),(103,1/6591)] (1/7552)) (1/7552) [s237,s720] rfl
  · decide +kernel
  · exact addChild n237 (addChild n720 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n721 : Good 20 s721 := by
  apply replay (s := s721) 824 8363 13 [3,5,7,11,19,23] (fun _ => (1/4181)) (1/4181) [s722] rfl
  · decide +kernel
  · exact addChild n722 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n724 : Good 20 s724 := by
  apply replay (s := s724) 572 9212 13 [3,5,7,11,13,17,19,23] (prices [(13,1/831)] (2/9211)) (2/9211) [s725,s918] rfl
  · decide +kernel
  · exact addChild n725 (addChild n918 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n921 : Good 20 s921 := by
  apply replay (s := s921) 542 4534 13 [3,5,7,11,17,19,23] (prices [(11,323/409481),(103,1/411)] (2/4533)) (2/4533) [s922] rfl
  · decide +kernel
  · exact addChild n922 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n927 : Good 20 s927 := by
  apply replay (s := s927) 8192 117673 17 [3,5,7,11,13,17,19,23,67,71,83,97,167] (prices [(67,1/17151),(103,1/6591)] (1/58836)) (1/58836) [s928,s929,s930,s931,s932,s1001] rfl
  · decide +kernel
  · exact addChild n928 (addChild n929 (addChild n930 (addChild n931 (addChild n932 (addChild n1001 emptyChildren)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1119 : Good 20 s1119 := by
  apply replay (s := s1119) 2144 19496 13 [3,5,7,17,23] (prices [(67,2/19495),(103,1/6591),(151,1/2415)] (1/2751)) (2/19495) [s1120,s1188] rfl
  · decide +kernel
  · exact addChild n1120 (addChild n1188 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1193 : Good 20 s1193 := by
  apply replay (s := s1193) 1118 31315 13 [3,5,7,11,17,23] (prices [(43,1/2751),(67,1/1071),(127,1/15657),(151,1/2415)] (1/831)) (1/15657) [s1194] rfl
  · decide +kernel
  · exact addChild n1194 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1197 : Good 20 s1197 := by
  apply replay (s := s1197) 272 4130 13 [3,5,7,11,17,23] (prices [(17,1/543),(103,1/411)] (2/4129)) (2/4129) [s1198] rfl
  · decide +kernel
  · exact addChild n1198 emptyChildren

private theorem n3 : Good 21 s3 := by
  exact enough (by decide +kernel)

private theorem n4 : Good 21 s4 := by
  exact enough (by decide +kernel)

private theorem n5 : Good 21 s5 := by
  exact enough (by decide +kernel)

private theorem n6 : Good 21 s6 := by
  exact enough (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n7 : Good 21 s7 := by
  apply replay (s := s7) 542 39760 13 [3,5,7,11,13,19,23,31] (prices [(37,2/39759),(43,12193/21072270),(271,1/17343)] (1189048/979860555)) (2/39759) [s8] rfl
  · decide +kernel
  · exact addChild n8 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n157 : Good 21 s157 := by
  apply replay (s := s157) 8192 57910 17 [3,5,7,11,13,19,23,79] (prices [(13,2/57909),(67,1/17151),(73,1/4671)] (16253/88311225)) (2/57909) [s158,s159,s160,s161,s162,s163,s188,s193,s212,s214] rfl
  · decide +kernel
  · exact addChild n158 (addChild n159 (addChild n160 (addChild n161 (addChild n162 (addChild n163 (addChild n188 (addChild n193 (addChild n212 (addChild n214 emptyChildren)))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n229 : Good 21 s229 := by
  apply replay (s := s229) 824 6739 13 [3,5,7,19,23] (prices [(11,284/304333),(67,1/1071)] (1/3369)) (1/3369) [s230,s231] rfl
  · decide +kernel
  · exact addChild n230 (addChild n231 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n232 : Good 21 s232 := by
  apply replay (s := s232) 128 5591 13 [3,5,7,11,17,19,23,31] (prices [(11,182/78945),(13,1/831),(67,1/1071)] (1/2795)) (1/2795) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n234 : Good 21 s234 := by
  apply replay (s := s234) 374 5305 13 [3,5,7,11,19,23] (prices [(17,1/543),(103,1/411)] (1/2652)) (1/2652) [s235,s236,s721] rfl
  · decide +kernel
  · exact addChild n235 (addChild n236 (addChild n721 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n723 : Good 21 s723 := by
  apply replay (s := s723) 272 14072 13 [3,5,7,11,17,23] (prices [(13,1/831),(17,1/543),(73,1/4671),(127,2/14071)] (119/33666)) (2/14071) [s724] rfl
  · decide +kernel
  · exact addChild n724 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n920 : Good 21 s920 := by
  apply replay (s := s920) 272 3079 13 [3,5,7,11,23] (prices [(11,119/33666),(17,1/543),(103,1/411)] (1/1539)) (1/1539) [s921] rfl
  · decide +kernel
  · exact addChild n921 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n926 : Good 21 s926 := by
  apply replay (s := s926) 152 3701 13 [3,5,7,23] (prices [(43,1/1850),(67,1/1071),(103,1/411)] (1/303)) (1/1850) [s927,s1119] rfl
  · decide +kernel
  · exact addChild n927 (addChild n1119 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1192 : Good 21 s1192 := by
  apply replay (s := s1192) 152 3532 13 [3,5,7,11,23] (prices [(13,805/656766),(19,1/303),(67,1/1071)] (2/3531)) (2/3531) [s1193] rfl
  · decide +kernel
  · exact addChild n1193 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1196 : Good 21 s1196 := by
  apply replay (s := s1196) 152 7001 13 [3,5,7,11,17,23] (prices [(19,1/303),(43,1/2751),(103,1/411),(127,1/3500)] (1/135)) (1/3500) [s1197] rfl
  · decide +kernel
  · exact addChild n1197 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1201 : Good 21 s1201 := by
  apply replay (s := s1201) 152 1850 13 [3,5,7,17,23] (prices [(17,1/135),(103,1/411)] (2/1849)) (2/1849) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1205 : Good 21 s1205 := by
  apply replay (s := s1205) 128 1521 13 [3,5,7,11,19,23] (prices [(19,1/75),(103,1/411)] (1/760)) (1/760) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n2 : Good 22 s2 := by
  apply replay (s := s2) 272 5058 13 [3,5,7,23,31] (prices [(13,3941/2821806),(17,1/543)] (2/5057)) (2/5057) [s3,s4,s5,s6,s7] rfl
  · decide +kernel
  · exact addChild n3 (addChild n4 (addChild n5 (addChild n6 (addChild n7 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n156 : Good 22 s156 := by
  apply replay (s := s156) 128 2140 13 [3,5,7,19,23] (prices [(11,182/78945),(13,1/831)] (2/2139)) (2/2139) [s157,s229,s232] rfl
  · decide +kernel
  · exact addChild n157 (addChild n229 (addChild n232 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n233 : Good 22 s233 := by
  apply replay (s := s233) 128 1972 13 [3,5,7,11,19,23] (prices [(13,1/831),(17,1/135),(73,2/1971)] (182/78945)) (2/1971) [s234,s723] rfl
  · decide +kernel
  · exact addChild n234 (addChild n723 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n919 : Good 22 s919 := by
  apply replay (s := s919) 128 1572 13 [3,5,7,19,23] (prices [(17,1/135),(103,1/411)] (2/1571)) (2/1571) [s920] rfl
  · decide +kernel
  · exact addChild n920 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n923 : Good 22 s923 := by
  apply replay (s := s923) 128 1677 13 [3,5,7,11,19,23] (prices [(11,182/78945),(13,1/831),(17,1/135)] (1/838)) (1/838) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n925 : Good 22 s925 := by
  apply replay (s := s925) 128 1701 13 [3,5,7,23] (prices [(13,1/831),(19,1/75)] (1/850)) (1/850) [s926,s1192] rfl
  · decide +kernel
  · exact addChild n926 (addChild n1192 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1195 : Good 22 s1195 := by
  apply replay (s := s1195) 152 1322 13 [3,5,7,23] (prices [(19,1/303),(43,2/1321),(103,1/411)] (1/135)) (2/1321) [s1196,s1201] rfl
  · decide +kernel
  · exact addChild n1196 (addChild n1201 emptyChildren)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1202 : Good 22 s1202 := by
  apply replay (s := s1202) 128 4291 13 [3,5,7,11,17,23] (prices [(13,529/398970),(17,1/135),(19,1/75)] (1/2145)) (1/2145) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1204 : Good 22 s1204 := by
  apply replay (s := s1204) 128 979 13 [3,5,7,19,23] (prices [(19,1/75),(103,1/411)] (1/489)) (1/489) [s1205] rfl
  · decide +kernel
  · exact addChild n1205 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1 : Good 23 s1 := by
  apply replay (s := s1) 128 1052 13 [3,5,7,19,23] (prices [(17,1/135)] (2/1051)) (2/1051) [s2,s156,s233,s919,s923] rfl
  · decide +kernel
  · exact addChild n2 (addChild n156 (addChild n233 (addChild n919 (addChild n923 emptyChildren))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n924 : Good 23 s924 := by
  apply replay (s := s924) 128 935 13 [3,5,7,23] (prices [(17,1/135),(19,1/75)] (1/467)) (1/467) [s925,s1195,s1202] rfl
  · decide +kernel
  · exact addChild n925 (addChild n1195 (addChild n1202 emptyChildren))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1203 : Good 23 s1203 := by
  apply replay (s := s1203) 104 2252 7 [3,5,7,19] (prices [(13,1/831),(19,1/75),(67,1/1071)] (182/78945)) (2/2251) [s1204] rfl
  · decide +kernel
  · exact addChild n1204 emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n1206 : Good 23 s1206 := by
  apply replay (s := s1206) 104 5345 7 [3,5,19] (prices [(17,1/135),(19,1/75),(103,1/411)] (1/2672)) (1/2672) [] rfl
  · decide +kernel
  · exact emptyChildren

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem n0 : Good 24 s0 := by
  apply replay (s := s0) 104 555 7 [3,5] (prices [(17,1/135),(19,1/75)] (1/277)) (1/277) [s1,s924,s1203,s1206] rfl
  · decide +kernel
  · exact addChild n1 (addChild n924 (addChild n1203 (addChild n1206 emptyChildren)))


end SeventeenCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := SeventeenCertificate.from_root SeventeenCertificate.n0
