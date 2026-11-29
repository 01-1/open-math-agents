import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1

/-!
The shifted balance forces its odd index to be prime as soon as it is at least 10000.
For a pair of primes two apart, the lower index is five modulo six, so its binary
seed has a large prime factor t that is two modulo three. Removing t leaves at
most three factors of three among the successors, and its effect on abundance
is at most a factor of (t+1)/t. A finite search uses these two facts.

The component tables below are from LucasAdamyMartin's merged proof of the
component hypothesis in PR 56537's ancestry, which credits desk note 250904.
The scan and tail estimates adapt the merged three-charge search in PR 44930.
The binary-cofactor descent builds on MacChan1203's reduction in PR 56537.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1
-- Credit: @LucasAdamyMartin
-- H1 := ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →     (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →     (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →     F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False

/- The statement is the component input used in the merged proof of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2, where it is proved as
`SevenComponents.component_input`. That file sits under another reduction and cannot be imported
here, so the certificate checker and the two certificate tables (179 nodes for one copy of 3,
39 nodes for two) are ported from it unchanged. Only the declarations that the module of the
parent reduction does not already provide are repeated. -/
-- uses note #250904

namespace SevenFrontier
open Finset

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

end SevenFrontier

namespace SevenFrontier
open Finset

def oddShift (y : ℕ) := (y+1)/2^((y+1).factorization 2)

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

end SevenFrontier

namespace SevenFrontier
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

end SevenFrontier

namespace SevenFrontier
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

end SevenFrontier

namespace SevenSearch
def powMod (b e m : Nat) : Nat :=
  if e = 0 then 1%m else
    let h := powMod b (e/2) m
    let t := (h*h)%m
    if e%2 == 1 then (t*b)%m else t
termination_by e

def possiblePrime (p : Nat) : Bool := Id.run do
  if p ≤ 1 then return false
  for t in [2,3,5,7,11,13,17,19,23,29,31] do
    if p%t == 0 then return p == t
  return [2,3,5,7,11].all (fun t => powMod t p p == t%p)


theorem powMod_correct (b e m : ℕ) : powMod b e m = b^e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · rename_i h
      simp [h]
    · rename_i ne
      have small : e/2<e := by omega
      rw [ih _ small]
      by_cases parity : e%2=1
      · simp only [parity,beq_self_eq_true,ite_true]
        have ex : e = e/2+e/2+1 := by omega
        conv_rhs => rw [ex,pow_succ,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex : e=e/2+e/2 := by omega
        have eq : (e%2==1)=false := by simpa using parity
        simp only [eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw [ex,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem fermat_necessary {p : ℕ} (hp : p.Prime) (b : ℕ) :
    powMod b p p = b % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powMod_correct]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

set_option maxHeartbeats 1000000 in
theorem prime_passes {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have big : ¬p≤1 := by have := hp.two_le; omega
  have test (b : ℕ) : (powMod b p p == b%p)=true := by simp [fermat_necessary hp]
  have trial (t : ℕ) (ht:t.Prime) (d : p%t=0) : (p==t)=true := by
    have h := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero d)
    simp [h]
  by_cases tiny : p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd (t : ℕ) (ht : t.Prime) (lt : t≤31) : p%t≠0 := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2 := nd 2 (by norm_num) (by decide)
  have v3 := nd 3 (by norm_num) (by decide)
  have v5 := nd 5 (by norm_num) (by decide)
  have v7 := nd 7 (by norm_num) (by decide)
  have v11 := nd 11 (by norm_num) (by decide)
  have v13 := nd 13 (by norm_num) (by decide)
  have v17 := nd 17 (by norm_num) (by decide)
  have v19 := nd 19 (by norm_num) (by decide)
  have v23 := nd 23 (by norm_num) (by decide)
  have v29 := nd 29 (by norm_num) (by decide)
  have v31 := nd 31 (by norm_num) (by decide)
  simp [possiblePrime,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]

end SevenSearch

namespace SevenFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : oddShift y ∣ 3^c*(∏f∈X,f)) :
    1≤(oddShift y).factorization 3 ∨ ∃f∈X,f∣oddShift y := by
  have nz : oddShift y≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣oddShift y; rw [eq]; exact dvd_zero _)
  have ne : oddShift y≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*oddShift y = y+1 at h
    simpa [eq] using h.symm
  let f := (oddShift y).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣oddShift y := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

end SevenFrontier

namespace SevenComponents
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift y
  have divshift (y : ℕ) : oddShift y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift y).factorization 3
    let U := X.filter (fun f=>f∣oddShift y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift y ∣ 3^c*(∏f∈X,f) := by simpa using mass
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
  have om : oddShift y = 3^j*(∏f∈U,f) := by
    unfold oddShift
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift y) = U := by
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

theorem component_price {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift y)
  let j := (oddShift y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates pr px x2 x3 balance hy terminal small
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

theorem component_gap {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end SevenComponents

/- A finite certificate for components with a prescribed supply of threes. -/
namespace SevenComponents
open Finset SevenFrontier

structure Key where
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  deriving DecidableEq

structure Realizes (t : Key) where
  F : ℕ
  m : ℕ
  P : Finset ℕ
  source_pos : 0<F
  lo : (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F
  hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({23,137,547}:Finset ℕ)
  ends : ∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance : F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)

abbrev Impossible (t : Key) := Realizes t → False
def shape (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
def child (t : Key) (k j : ℕ) (U : Finset ℕ) : Key :=
  let y:=shape k j U
  ⟨y,t.c-j,t.D*2^k,insert y (t.X \ U)⟩

def sameKey (s t : Key) : Bool :=
  s.b == t.b && s.c == t.c && s.D == t.D && decide (s.X=t.X)

theorem sameKey_iff {s t : Key} : sameKey s t=true ↔ s=t := by
  cases s; cases t
  simp [sameKey,and_assoc]

theorem abundant (t : Key) (num : (1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D) : Impossible t := by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp : 0<∏q∈r.P,q := prod_pos (fun q h=>(r.pr q h).1.pos)
  have lifts : (∏q∈r.P,q)≤∏q∈r.P,(q+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
  have h : r.F*t.D≤2^r.m*K := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance) pp
  have hq : (r.F:ℚ)*t.D≤(2:ℚ)^r.m*K := by exact_mod_cast h
  have upper := mul_le_mul_of_nonneg_right r.lo (show (0:ℚ)≤K by positivity)
  have pos : (0:ℚ)<r.F := by exact_mod_cast r.source_pos
  change (1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only [hq,upper,mul_pos pos (sub_pos.mpr num)]

structure Data where
  z : ℕ
  H : ℕ
  e : ℕ
  rate : ℚ
  cost : ℕ→ℚ

def PriceOK (t : Key) (h : Data) : Prop :=
  2≤h.H ∧ 2≤h.e ∧ (t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧ (∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f) ∧
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({23,137,547}:Finset ℕ) ∨ SevenSearch.possiblePrime q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table (t : Key) (h : Data) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ SevenSearch.possiblePrime q=false

def Edges (t : Key) (z : ℕ) (kids : List Key) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape k j U
    1≤k.val → t.b<y → y<z → y∉({23,137,547}:Finset ℕ) →
    kids.any (sameKey (child t k j U))=true ∨ SevenSearch.possiblePrime y=false

set_option synthInstance.maxSize 1024 in
instance (t : Key) (h : Data) : Decidable (PriceOK t h) := by unfold PriceOK; infer_instance
instance (t : Key) (h : Data) : Decidable (Table t h) := by unfold Table; infer_instance
instance (t : Key) (z : ℕ) (xs : List Key) : Decidable (Edges t z xs) := by unfold Edges; infer_instance

theorem price_cut {t : Key} {h : Data} (ok : PriceOK t h) (table : Table t h)
    (r : Realizes t) (allBig : ∀q∈r.P,h.z≤q) : False := by
  classical
  obtain ⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr (q) (hq:q∈r.P) := And.intro (r.pr q hq).1 (r.pr q hq).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  have apart (q) (hq:q∈r.P) (xin:q∈t.X) := (Nat.not_le_of_lt (r.pr q hq).2.2.1) (r.ends q xin).2.2
  obtain ⟨L,sub,term,gap⟩ := component_gap pr px apart r.balance r.hi below
  have pos : 0<(h.H:ℚ)-1 := by
    have : (2:ℚ)≤h.H := by exact_mod_cast Hmin
    linarith
  have cb : 0≤2/((h.H:ℚ)-1) := by positivity
  have cover (y) (hy:y∈r.P) (trm:∀q∈r.P,¬q∣y+1) (nm : ¬∃k:ℕ,y+1=2^k) :
      2/((y:ℚ)-1) ≤ ((oddShift y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter (fun f=>f∣oddShift y),h.cost f := by
    apply component_price (H:=h.H) pr px x2 x3 r.balance cb cr cp _ _ hy trm nm (allBig y hy)
    · intro q hq
      have qt : (h.H:ℚ)<q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) pos]; linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim (Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (SevenSearch.prime_passes (pr q hq).1))
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let T := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub : T⊆r.P := fun q hq=>sub (ot q hq).1
  have nz (q) (_:q∈T) : oddShift q≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣oddShift q; rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation nz px x3 (comp_budget pr r.balance tsub (fun y hy=>term y (ot y hy).1))
  let W := fun q : ℕ=>2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (t.c:ℚ)*h.rate+∑f∈t.X,h.cost f := by
    apply price_bound (cb.trans cr) (fun f hf=>cb.trans (cp f hf)) (fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs (mem_filter.mp dq).2 (mem_filter.mp ds).2) charge
    intro q hq
    exact cover q (tsub hq) (term q (ot q hq).1) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^h.e-2)) := by
    apply mersenne_excess_sum he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := sub qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈L,W q := sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only [gap,close,split,tB,mB]

theorem certify {t : Key} {h : Data} {kids : List Key}
    (ok : PriceOK t h) (tab : Table t h) (edges : Edges t h.z kids)
    (children : ∀k∈kids, Impossible k) : Impossible t := by
  intro r
  by_cases big : ∀q∈r.P,h.z≤q
  · exact price_cut ok tab r big
  push_neg at big
  obtain ⟨q,hq,smallq⟩:=big
  let p:=r.P.min' ⟨q,hq⟩
  have pm : p∈r.P := r.P.min'_mem _
  have least (v) (hv:v∈r.P) : p≤v := r.P.min'_le v hv
  have small := (least q hq).trans_lt smallq
  have pr (v) (hv:v∈r.P) := And.intro (r.pr v hv).1 (r.pr v hv).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  obtain ⟨k,kp,kz,jc,us,sh⟩ := component_coordinates pr px x2 x3 r.balance pm
    (least_has_no_child pr pm least) (Nat.le_of_lt small)
  let U:=t.X.filter (fun f=>f∣oddShift p)
  let j:=(oddShift p).factorization 3
  have y : shape k j U=p := by unfold shape; change p+1=2^k*3^j*(∏f∈U,f) at sh; rw [←sh]; omega
  obtain good|bad := edges ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us kp
    (y ▸ (r.pr p pm).2.2.1) (y ▸ small) (y ▸ (r.pr p pm).2.2.2)
  · obtain ⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member : child t k j U∈kids := (sameKey_iff.mp qv) ▸ hv
    apply children _ member
    change Realizes ⟨shape k j U,t.c-j,t.D*2^k,insert (shape k j U) (t.X \ U)⟩
    rw [y]
    have gt := (r.pr p pm).2.2.1
    have fresh : p∉t.X := fun h => (Nat.not_le_of_lt gt) (r.ends p h).2.2
    refine ⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh := r.pr f (mem_of_mem_erase hf)
      exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (least f (mem_of_mem_erase hf)) (ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f (mem_sdiff.mp h).1
        exact ⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step pm fresh (mem_powerset.mp us) jc (fun f hf=>(px f hf).pos) sh r.balance
  · exact Bool.noConfusion (bad.symm.trans (SevenSearch.prime_passes (y ▸ (pr p pm).1)))

end SevenComponents

namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_0 : Impossible ⟨19,0,256,{13,19}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_1 : Impossible ⟨31,0,2048,{5,13,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_2 : Impossible ⟨103,0,8192,{79,103}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_3 : Impossible ⟨127,0,131072,{13,79,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_4 : Impossible ⟨157,0,2048,{13,157}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_5 : Impossible ⟨1663,0,1048576,{631,1663}⟩ := by
  apply certify (h:=⟨8191,81032,13,2/81031,fun f=>if f=631 then 2/81031 else if f=1663 then 2/81031 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_6 : Impossible ⟨631,0,8192,{13,631}⟩ := by
  apply certify (h:=⟨8191,44744,13,2/44743,fun f=>if f=13 then 2/44743 else if f=631 then 2/44743 else 0⟩) (kids:=[⟨1663,0,1048576,{631,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_7 : Impossible ⟨1663,0,131072,{79,1663}⟩ := by
  apply certify (h:=⟨8191,25845,13,2/25844,fun f=>if f=79 then 2/10110 else if f=1663 then 2/25844 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_8 : Impossible ⟨79,0,1024,{13,79}⟩ := by
  apply certify (h:=⟨2053,20541,13,2/20540,fun f=>if f=13 then 2/2052 else if f=79 then 2/2052 else 0⟩) (kids:=[⟨103,0,8192,{79,103}⟩,⟨127,0,131072,{13,79,127}⟩,⟨157,0,2048,{13,157}⟩,⟨631,0,8192,{13,631}⟩,⟨1663,0,131072,{79,1663}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_2
  · exact node_1_3
  · exact node_1_4
  · exact node_1_6
  · exact node_1_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_9 : Impossible ⟨127,0,65536,{5,103,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_10 : Impossible ⟨103,0,512,{5,103}⟩ := by
  apply certify (h:=⟨823,10301,11,2/10300,fun f=>if f=5 then 2/1278 else if f=103 then 2/822 else 0⟩) (kids:=[⟨127,0,65536,{5,103,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_11 : Impossible ⟨127,0,8192,{5,13,127}⟩ := by
  apply certify (h:=⟨1039,9173,11,2/9172,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else if f=127 then 2/2538 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_12 : Impossible ⟨13,0,64,{5,13}⟩ := by
  apply certify (h:=⟨1039,3901,11,2/3900,fun f=>if f=5 then 2/1038 else if f=13 then 2/1038 else 0⟩) (kids:=[⟨19,0,256,{13,19}⟩,⟨31,0,2048,{5,13,31}⟩,⟨79,0,1024,{13,79}⟩,⟨103,0,512,{5,103}⟩,⟨127,0,8192,{5,13,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_0
  · exact node_1_1
  · exact node_1_8
  · exact node_1_10
  · exact node_1_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_13 : Impossible ⟨37,0,8192,{7,31,37}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_14 : Impossible ⟨61,0,8192,{7,19,61}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_15 : Impossible ⟨127,0,524288,{7,19,31,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_16 : Impossible ⟨151,0,32768,{7,31,151}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_17 : Impossible ⟨991,0,134217728,{223,607,991}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_18 : Impossible ⟨1213,0,8388608,{31,223,1213}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_19 : Impossible ⟨1783,0,33554432,{31,607,1783}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_20 : Impossible ⟨8191,0,8796093022208,{223,607,7933,8191}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_21 : Impossible ⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_22 : Impossible ⟨155383,0,2199023255552,{223,63463,155383}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_23 : Impossible ⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩ := by
  apply certify (h:=⟨8662657,50097718,25,2/50097717,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/50097717 else if f=1048573 then 2/50097717 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_24 : Impossible ⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩ := by
  apply certify (h:=⟨8662657,31365738,25,2/31365737,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/31365737 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,288230376151711744,{223,19423,63463,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_25 : Impossible ⟨63463,0,274877906944,{223,19423,63463}⟩ := by
  apply certify (h:=⟨8662657,15702470,25,2/15702469,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=63463 then 2/15702469 else 0⟩) (kids:=[⟨131071,0,36028797018963968,{223,19423,63463,131071}⟩,⟨155383,0,2199023255552,{223,63463,155383}⟩,⟨524287,0,144115188075855872,{223,19423,63463,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_21
  · exact node_1_22
  · exact node_1_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_26 : Impossible ⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩ := by
  apply certify (h:=⟨4194271,39061783,23,2/39061782,fun f=>if f=223 then 2/39061782 else if f=131071 then 2/4194270 else if f=155383 then 2/39061782 else if f=1015423 then 2/8123382 else if f=1048573 then 2/39061782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_27 : Impossible ⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩ := by
  apply certify (h:=⟨4194271,27626716,23,2/27626715,fun f=>if f=223 then 2/27626715 else if f=131071 then 2/4194270 else if f=155383 then 2/27626715 else if f=524287 then 2/16777182 else if f=1015423 then 2/8123382 else 0⟩) (kids:=[⟨1048573,0,4835703278458516698824704,{223,131071,155383,1015423,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_28 : Impossible ⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩ := by
  apply certify (h:=⟨1048573,21213791,21,2/21213790,fun f=>if f=223 then 2/21213790 else if f=7933 then 2/21213790 else if f=131071 then 2/4194270 else if f=155383 then 2/21213790 else if f=524287 then 2/1048572 else 0⟩) (kids:=[⟨1015423,0,2417851639229258349412352,{223,131071,155383,524287,1015423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_29 : Impossible ⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩ := by
  apply certify (h:=⟨1015423,13008419,21,2/13008418,fun f=>if f=223 then 2/13008418 else if f=7933 then 2/1015422 else if f=131071 then 2/4194270 else if f=155383 then 2/13008418 else 0⟩) (kids:=[⟨524287,0,18889465931478580854784,{223,7933,131071,155383,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_30 : Impossible ⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩ := by
  apply certify (h:=⟨524287,6356525,19,2/6356524,fun f=>if f=223 then 2/6356524 else if f=7933 then 2/1015422 else if f=19423 then 2/6356524 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,36028797018963968,{223,7933,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_31 : Impossible ⟨155383,0,274877906944,{223,7933,155383}⟩ := by
  apply certify (h:=⟨524287,5080117,19,2/5080116,fun f=>if f=223 then 2/5080116 else if f=7933 then 2/1015422 else if f=155383 then 2/5080116 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_32 : Impossible ⟨19423,0,34359738368,{223,7933,19423}⟩ := by
  apply certify (h:=⟨524287,3462811,19,2/3462810,fun f=>if f=223 then 2/3462810 else if f=7933 then 2/1015422 else if f=19423 then 2/3462810 else 0⟩) (kids:=[⟨63463,0,274877906944,{223,19423,63463}⟩,⟨131071,0,4503599627370496,{223,7933,19423,131071}⟩,⟨155383,0,274877906944,{223,7933,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_25
  · exact node_1_30
  · exact node_1_31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_33 : Impossible ⟨7933,0,1073741824,{223,607,7933}⟩ := by
  apply certify (h:=⟨63463,976339,17,2/976338,fun f=>if f=223 then 2/976338 else if f=607 then 2/976338 else if f=7933 then 2/63462 else 0⟩) (kids:=[⟨8191,0,8796093022208,{223,607,7933,8191}⟩,⟨19423,0,34359738368,{223,7933,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_20
  · exact node_1_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_34 : Impossible ⟨19423,0,281474976710656,{223,3967,16381,19423}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_35 : Impossible ⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_36 : Impossible ⟨126943,0,281474976710656,{223,607,16381,126943}⟩ := by
  apply certify (h:=⟨524287,11857091,19,2/11857090,fun f=>if f=223 then 2/11857090 else if f=607 then 2/11857090 else if f=16381 then 2/11857090 else if f=126943 then 2/11857090 else 0⟩) (kids:=[⟨131071,0,36893488147419103232,{223,607,16381,126943,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_37 : Impossible ⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩ := by
  apply certify (h:=⟨4194271,25217836,23,2/25217835,fun f=>if f=607 then 2/19886532 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/25217835 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_38 : Impossible ⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩ := by
  apply certify (h:=⟨2031103,24189052,21,2/24189051,fun f=>if f=223 then 2/7077126 else if f=607 then 2/17326206 else if f=3967 then 2/2031102 else if f=16381 then 2/19886532 else if f=131071 then 2/4194270 else if f=1048573 then 2/24189051 else 0⟩) (kids:=[⟨1769281,0,2417851639229258349412352,{607,16381,131071,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_39 : Impossible ⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩ := by
  apply certify (h:=⟨1769281,19654962,21,2/19654961,fun f=>if f=223 then 2/1769280 else if f=607 then 2/17326206 else if f=3967 then 2/1769280 else if f=16381 then 2/19654961 else if f=131071 then 2/4194270 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,1208925819614629174706176,{223,607,3967,16381,131071,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_40 : Impossible ⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩ := by
  apply certify (h:=⟨1769281,12866126,21,2/12866125,fun f=>if f=223 then 2/1769280 else if f=607 then 2/12866125 else if f=3967 then 2/1769280 else if f=16381 then 2/12866125 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨524287,0,604462909807314587353088,{223,607,3967,16381,131071,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_41 : Impossible ⟨16381,0,8796093022208,{223,607,3967,16381}⟩ := by
  apply certify (h:=⟨524287,5470290,19,2/5470289,fun f=>if f=223 then 2/1769280 else if f=607 then 2/5470289 else if f=3967 then 2/1769280 else if f=16381 then 2/5470289 else 0⟩) (kids:=[⟨19423,0,281474976710656,{223,3967,16381,19423}⟩,⟨126943,0,281474976710656,{223,607,16381,126943}⟩,⟨131071,0,1152921504606846976,{223,607,3967,16381,131071}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_34
  · exact node_1_36
  · exact node_1_40
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_42 : Impossible ⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_43 : Impossible ⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_44 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_45 : Impossible ⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_46 : Impossible ⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_47 : Impossible ⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_48 : Impossible ⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_49 : Impossible ⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_50 : Impossible ⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩ := by
  apply certify (h:=⟨478830393343,1964303603412,39,2/1964303603411,fun f=>if f=155383 then 2/1964303603411 else if f=524287 then 2/1964303603411 else if f=16248703 then 2/1964303603411 else if f=233803903 then 2/478830393342 else if f=1073733343 then 2/1964303603411 else 0⟩) (kids:=[⟨2079833983,0,42535295865117307932921825928971026432,{155383,524287,233803903,1073733343,2079833983}⟩,⟨2147483647,0,713623846352979940529142984724747568191373312,{155383,524287,16248703,233803903,1073733343,2147483647}⟩,⟨5091590143,0,10889035741470030830827987437816582766592,{524287,16248703,233803903,1073733343,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_47
  · exact node_1_48
  · exact node_1_49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_51 : Impossible ⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_52 : Impossible ⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩ := by
  apply certify (h:=⟨478830393343,3259579826996,39,2/3259579826995,fun f=>if f=155383 then 2/3259579826995 else if f=524287 then 2/3259579826995 else if f=33554167 then 2/3259579826995 else if f=233803903 then 2/478830393342 else if f=2079833983 then 2/3259579826995 else if f=2147483647 then 2/3259579826995 else 0⟩) (kids:=[⟨5091590143,0,93536104789177786765035829293842113257979682750464,{524287,33554167,233803903,2079833983,2147483647,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_53 : Impossible ⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩ := by
  apply certify (h:=⟨300062221880,300062221879,39,2/300062221878,fun f=>if f=524287 then 2/300062221878 else if f=33554167 then 2/300062221878 else if f=233803903 then 2/300062221878 else if f=2079833983 then 2/300062221878 else if f=5091590143 then 2/300062221878 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_54 : Impossible ⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩ := by
  apply certify (h:=⟨181327283794,181327283793,39,2/181327283792,fun f=>if f=155383 then 2/181327283792 else if f=524287 then 2/181327283792 else if f=33554167 then 2/181327283792 else if f=233803903 then 2/181327283792 else if f=2079833983 then 2/181327283792 else 0⟩) (kids:=[⟨2147483647,0,2854495385411919762116571938898990272765493248,{155383,524287,33554167,233803903,2079833983,2147483647}⟩,⟨5091590143,0,43556142965880123323311949751266331066368,{524287,33554167,233803903,2079833983,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_52
  · exact node_1_53
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_55 : Impossible ⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩ := by
  apply certify (h:=⟨317375572812,317375572811,39,2/317375572810,fun f=>if f=524287 then 2/317375572810 else if f=16248703 then 2/317375572810 else if f=33554167 then 2/317375572810 else if f=233803903 then 2/317375572810 else if f=2147483647 then 2/317375572810 else if f=5091590143 then 2/317375572810 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_56 : Impossible ⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩ := by
  apply certify (h:=⟨195508616781,195508616780,39,2/195508616779,fun f=>if f=155383 then 2/195508616779 else if f=524287 then 2/195508616779 else if f=16248703 then 2/195508616779 else if f=33554167 then 2/195508616779 else if f=233803903 then 2/195508616779 else if f=2147483647 then 2/195508616779 else 0⟩) (kids:=[⟨5091590143,0,730750818665451459101842416358141509827966271488,{524287,16248703,33554167,233803903,2147483647,5091590143}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_55
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_57 : Impossible ⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩ := by
  apply certify (h:=⟨5091590143,92104807201,33,2/92104807200,fun f=>if f=155383 then 2/5091590142 else if f=524287 then 2/92104807200 else if f=16248703 then 2/92104807200 else if f=33554167 then 2/92104807200 else if f=233803903 then 2/92104807200 else 0⟩) (kids:=[⟨1073733343,0,332306998946228968225951765070086144,{155383,524287,16248703,233803903,1073733343}⟩,⟨2079833983,0,1329227995784915872903807060280344576,{155383,524287,33554167,233803903,2079833983}⟩,⟨2147483647,0,22300745198530623141535718272648361505980416,{155383,524287,16248703,33554167,233803903,2147483647}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_50
  · exact node_1_54
  · exact node_1_56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_58 : Impossible ⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩ := by
  apply certify (h:=⟨2079833983,26307781310,31,2/26307781309,fun f=>if f=8191 then 2/26307781309 else if f=524287 then 2/26307781309 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/26307781309 else if f=1108813087 then 2/26307781309 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_59 : Impossible ⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩ := by
  apply certify (h:=⟨2079833983,23132585535,31,2/23132585534,fun f=>if f=223 then 2/23132585534 else if f=8191 then 2/23132585534 else if f=155383 then 2/5091590142 else if f=524287 then 2/23132585534 else if f=16248703 then 2/2079833982 else if f=1073733343 then 2/23132585534 else 0⟩) (kids:=[⟨1108813087,0,83076749736557242056487941267521536,{8191,524287,16248703,1073733343,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_58
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_60 : Impossible ⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩ := by
  apply certify (h:=⟨2079833983,20678384339,31,2/20678384338,fun f=>if f=8191 then 2/20678384338 else if f=524287 then 2/20678384338 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/20678384338 else if f=1108813087 then 2/20678384338 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_61 : Impossible ⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩ := by
  apply certify (h:=⟨2079833983,19032261872,31,2/19032261871,fun f=>if f=223 then 2/19032261871 else if f=8191 then 2/19032261871 else if f=155383 then 2/5091590142 else if f=524287 then 2/19032261871 else if f=16248703 then 2/2079833982 else if f=33554167 then 2/19032261871 else 0⟩) (kids:=[⟨116916223,0,42535295865117307932921825928971026432,{8191,155383,524287,16248703,33554167,116916223}⟩,⟨233803903,0,10384593717069655257060992658440192,{155383,524287,16248703,33554167,233803903}⟩,⟨1073733343,0,2596148429267413814265248164610048,{223,8191,155383,524287,16248703,1073733343}⟩,⟨1108813087,0,2596148429267413814265248164610048,{8191,524287,16248703,33554167,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_46
  · exact node_1_57
  · exact node_1_59
  · exact node_1_60
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_62 : Impossible ⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩ := by
  apply certify (h:=⟨2079833983,3773063754,31,2/3773063753,fun f=>if f=8191 then 2/3773063753 else if f=155383 then 2/3773063753 else if f=524287 then 2/3773063753 else if f=4194271 then 2/3773063753 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/3773063753 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_63 : Impossible ⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩ := by
  apply certify (h:=⟨233803903,2852514209,29,2/2852514208,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=155383 then 2/1108813086 else if f=524287 then 2/2852514208 else if f=4194271 then 2/2852514208 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨16777183,0,324518553658426726783156020576256,{223,8191,155383,4194271,16248703,16777183}⟩,⟨33554167,0,81129638414606681695789005144064,{223,8191,155383,524287,16248703,33554167}⟩,⟨116916223,0,5316911983139663491615228241121378304,{8191,155383,524287,4194271,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_45
  · exact node_1_61
  · exact node_1_62
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_64 : Impossible ⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_65 : Impossible ⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_66 : Impossible ⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩ := by
  apply certify (h:=⟨4159668223,65842841479,33,2/65842841478,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/65842841478 else if f=233803903 then 2/65842841478 else if f=1073733343 then 2/65842841478 else if f=2147483647 then 2/65842841478 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_67 : Impossible ⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩ := by
  apply certify (h:=⟨4159668223,45353090215,33,2/45353090214,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/45353090214 else if f=233803903 then 2/45353090214 else if f=1073733343 then 2/45353090214 else 0⟩) (kids:=[⟨2147483647,0,178405961588244985132285746181186892047843328,{126943,155383,16777183,233803903,1073733343,2147483647}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_66
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_68 : Impossible ⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩ := by
  apply certify (h:=⟨2147483647,30866746425,31,2/30866746424,fun f=>if f=126943 then 2/4159668222 else if f=155383 then 2/5091590142 else if f=16777183 then 2/30866746424 else if f=33554167 then 2/30866746424 else if f=233803903 then 2/30866746424 else 0⟩) (kids:=[⟨259979263,0,5316911983139663491615228241121378304,{155383,16777183,33554167,233803903,259979263}⟩,⟨1073733343,0,83076749736557242056487941267521536,{126943,155383,16777183,233803903,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_65
  · exact node_1_67
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_69 : Impossible ⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩ := by
  apply certify (h:=⟨2147483647,59476922167,31,2/59476922166,fun f=>if f=8191 then 2/59476922166 else if f=16777183 then 2/59476922166 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/59476922166 else if f=1108813087 then 2/59476922166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_70 : Impossible ⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩ := by
  apply certify (h:=⟨2147483647,41406886625,31,2/41406886624,fun f=>if f=223 then 2/41406886624 else if f=8191 then 2/41406886624 else if f=155383 then 2/5091590142 else if f=16777183 then 2/41406886624 else if f=259979263 then 2/33277345662 else if f=1073733343 then 2/41406886624 else 0⟩) (kids:=[⟨1108813087,0,42535295865117307932921825928971026432,{8191,16777183,259979263,1073733343,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_69
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_71 : Impossible ⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩ := by
  apply certify (h:=⟨2147483647,36817015503,31,2/36817015502,fun f=>if f=8191 then 2/36817015502 else if f=16777183 then 2/36817015502 else if f=33554167 then 2/36817015502 else if f=259979263 then 2/33277345662 else if f=1108813087 then 2/36817015502 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_72 : Impossible ⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩ := by
  apply certify (h:=⟨2147483647,29882974070,31,2/29882974069,fun f=>if f=223 then 2/29882974069 else if f=8191 then 2/29882974069 else if f=155383 then 2/5091590142 else if f=16777183 then 2/29882974069 else if f=33554167 then 2/29882974069 else if f=259979263 then 2/29882974069 else 0⟩) (kids:=[⟨1073733343,0,1329227995784915872903807060280344576,{223,8191,155383,16777183,259979263,1073733343}⟩,⟨1108813087,0,1329227995784915872903807060280344576,{8191,16777183,33554167,259979263,1108813087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_70
  · exact node_1_71
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_73 : Impossible ⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩ := by
  apply certify (h:=⟨1108813087,15970568632,31,2/15970568631,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/15970568631 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/15970568631 else if f=1073733343 then 2/15970568631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_74 : Impossible ⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩ := by
  apply certify (h:=⟨1108813087,13902699408,31,2/13902699407,fun f=>if f=223 then 2/1108813086 else if f=8191 then 2/13902699407 else if f=126943 then 2/4159668222 else if f=155383 then 2/1108813086 else if f=16777183 then 2/13902699407 else if f=33554167 then 2/13902699407 else 0⟩) (kids:=[⟨116916223,0,10633823966279326983230456482242756608,{8191,126943,155383,16777183,33554167,116916223}⟩,⟨233803903,0,2596148429267413814265248164610048,{126943,155383,16777183,33554167,233803903}⟩,⟨259979263,0,41538374868278621028243970633760768,{223,8191,155383,16777183,33554167,259979263}⟩,⟨1073733343,0,649037107316853453566312041152512,{223,8191,126943,155383,16777183,1073733343}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_64
  · exact node_1_68
  · exact node_1_72
  · exact node_1_73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_75 : Impossible ⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩ := by
  apply certify (h:=⟨259979263,3515893557,29,2/3515893556,fun f=>if f=8191 then 2/3515893556 else if f=126943 then 2/259979262 else if f=155383 then 2/3515893556 else if f=4194271 then 2/3515893556 else if f=16777183 then 2/3515893556 else if f=116916223 then 2/3515893556 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_76 : Impossible ⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩ := by
  apply certify (h:=⟨233803903,2703038436,29,2/2703038435,fun f=>if f=223 then 2/233803902 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=4194271 then 2/2703038435 else if f=16777183 then 2/2703038435 else 0⟩) (kids:=[⟨33554167,0,20282409603651670423947251286016,{223,8191,126943,155383,16777183,33554167}⟩,⟨116916223,0,1329227995784915872903807060280344576,{8191,126943,155383,4194271,16777183,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_74
  · exact node_1_75
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_77 : Impossible ⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩ := by
  apply certify (h:=⟨116916223,1497059646,27,2/1497059645,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1108813086 else if f=524287 then 2/1497059645 else if f=33554167 then 2/1073733342 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_78 : Impossible ⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩ := by
  apply certify (h:=⟨116916223,1035194966,27,2/1035194965,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=155383 then 2/1035194965 else if f=524287 then 2/1035194965 else if f=4194271 then 2/1035194965 else 0⟩) (kids:=[⟨16248703,0,10141204801825835211973625643008,{223,8191,155383,524287,4194271,16248703}⟩,⟨16777183,0,2535301200456458802993406410752,{223,8191,126943,155383,4194271,16777183}⟩,⟨33554167,0,633825300114114700748351602688,{223,8191,126943,155383,524287,33554167}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_63
  · exact node_1_76
  · exact node_1_77
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_79 : Impossible ⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩ := by
  apply certify (h:=⟨16777183,365661220,25,2/365661219,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=131071 then 2/67108350 else if f=155383 then 2/365661219 else if f=524287 then 2/16777182 else if f=16248703 then 2/365661219 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_80 : Impossible ⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩ := by
  apply certify (h:=⟨16777183,298489166,25,2/298489165,fun f=>if f=223 then 2/116916222 else if f=8191 then 2/233803902 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=155383 then 2/298489165 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048447,0,316912650057057350374175801344,{223,126943,131071,155383,524287,1048447}⟩,⟨1048573,0,4951760157141521099596496896,{223,8191,126943,131071,155383,1048573}⟩,⟨4194271,0,79228162514264337593543950336,{223,8191,126943,155383,524287,4194271}⟩,⟨16248703,0,316912650057057350374175801344,{223,8191,131071,155383,524287,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_1_43
  · exact node_1_44
  · exact node_1_78
  · exact node_1_79
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_81 : Impossible ⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩ := by
  apply certify (h:=⟨16248703,156995919,25,2/156995918,fun f=>if f=223 then 2/116916222 else if f=126943 then 2/16248702 else if f=155383 then 2/156995918 else if f=2096893 then 2/156995918 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_82 : Impossible ⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩ := by
  apply certify (h:=⟨16248703,110880648,25,2/110880647,fun f=>if f=223 then 2/110880647 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=155383 then 2/110880647 else if f=2096893 then 2/110880647 else 0⟩) (kids:=[⟨4194271,0,38685626227668133590597632,{223,126943,155383,2096893,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_81
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_83 : Impossible ⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩ := by
  apply certify (h:=⟨4194271,69844379,23,2/69844378,fun f=>if f=223 then 2/69844378 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/69844378 else if f=1048447 then 2/69844378 else 0⟩) (kids:=[⟨2096893,0,1208925819614629174706176,{223,126943,131071,155383,2096893}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_82
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_84 : Impossible ⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩ := by
  apply certify (h:=⟨4194271,40136133,23,2/40136132,fun f=>if f=223 then 2/40136132 else if f=8191 then 2/40136132 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=155383 then 2/40136132 else 0⟩) (kids:=[⟨262111,0,151115727451828646838272,{223,126943,131071,155383,262111}⟩,⟨524287,0,2475880078570760549798248448,{223,8191,126943,131071,155383,524287}⟩,⟨1048447,0,604462909807314587353088,{223,126943,131071,155383,1048447}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_42
  · exact node_1_80
  · exact node_1_83
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_85 : Impossible ⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_86 : Impossible ⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_87 : Impossible ⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩ := by
  apply certify (h:=⟨636452863,13490773965,31,2/13490773964,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/13490773964 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/13490773964 else if f=536866807 then 2/13490773964 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_88 : Impossible ⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩ := by
  apply certify (h:=⟨636452863,10781517091,31,2/10781517090,fun f=>if f=19423 then 2/636452862 else if f=524221 then 2/10781517090 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/10781517090 else if f=116916223 then 2/10781517090 else 0⟩) (kids:=[⟨536866807,0,10889035741470030830827987437816582766592,{19423,524221,1048573,16248703,116916223,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_87
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_89 : Impossible ⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩ := by
  apply certify (h:=⟨554410111,6263464105,31,2/6263464104,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/6263464104 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=536866807 then 2/6263464104 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_90 : Impossible ⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩ := by
  apply certify (h:=⟨554410111,5609070657,31,2/5609070656,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=524221 then 2/5609070656 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=67108351 then 2/5609070656 else 0⟩) (kids:=[⟨116916223,0,1361129467683753853853498429727072845824,{19423,524221,1048573,16248703,67108351,116916223}⟩,⟨536866807,0,20769187434139310514121985316880384,{223,19423,524221,1048573,16248703,536866807}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_88
  · exact node_1_89
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_91 : Impossible ⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩ := by
  apply certify (h:=⟨636452863,4136263872,31,2/4136263871,fun f=>if f=19423 then 2/636452862 else if f=131071 then 2/4136263871 else if f=524221 then 2/4136263871 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else if f=116916223 then 2/4136263871 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_92 : Impossible ⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩ := by
  apply certify (h:=⟨554410111,3055343892,31,2/3055343891,fun f=>if f=223 then 2/554410110 else if f=19423 then 2/554410110 else if f=131071 then 2/3055343891 else if f=524221 then 2/3055343891 else if f=1048573 then 2/2147477502 else if f=16248703 then 2/2079833982 else 0⟩) (kids:=[⟨67108351,0,2596148429267413814265248164610048,{223,19423,524221,1048573,16248703,67108351}⟩,⟨116916223,0,2658455991569831745807614120560689152,{19423,131071,524221,1048573,16248703,116916223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_90
  · exact node_1_91
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_93 : Impossible ⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩ := by
  apply certify (h:=⟨67108351,1060750139,27,2/1060750138,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/554410110 else if f=126943 then 2/259979262 else if f=131071 then 2/67108350 else if f=524221 then 2/1060750138 else if f=1048573 then 2/1060750138 else 0⟩) (kids:=[⟨4194271,0,1267650600228229401496703205376,{223,19423,126943,524221,1048573,4194271}⟩,⟨8662657,0,79228162514264337593543950336,{126943,131071,524221,1048573,8662657}⟩,⟨16248703,0,5070602400912917605986812821504,{223,19423,131071,524221,1048573,16248703}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_85
  · exact node_1_86
  · exact node_1_92
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_94 : Impossible ⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩ := by
  apply certify (h:=⟨16248703,129666029,25,2/129666028,fun f=>if f=126943 then 2/16248702 else if f=524221 then 2/129666028 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else if f=8662657 then 2/17325312 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_95 : Impossible ⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩ := by
  apply certify (h:=⟨16248703,123528659,25,2/123528658,fun f=>if f=223 then 2/116916222 else if f=19423 then 2/123528658 else if f=126943 then 2/16248702 else if f=524221 then 2/123528658 else if f=524287 then 2/16777182 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[⟨8662657,0,1267650600228229401496703205376,{126943,524221,524287,4194271,8662657}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_94
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_96 : Impossible ⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩ := by
  apply certify (h:=⟨8662657,95424496,25,2/95424495,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/67108350 else if f=524221 then 2/95424495 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,39614081257132168796771975168,{223,19423,126943,131071,524221,1048573}⟩,⟨4194271,0,633825300114114700748351602688,{223,19423,126943,524221,524287,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_93
  · exact node_1_95
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_97 : Impossible ⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩ := by
  apply certify (h:=⟨4194271,30453807,23,2/30453806,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=524221 then 2/30453806 else 0⟩) (kids:=[⟨524287,0,19807040628566084398385987584,{223,19423,126943,131071,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_96
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_98 : Impossible ⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩ := by
  apply certify (h:=⟨4194271,49953506,23,2/49953505,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/49953505 else if f=1048573 then 2/49953505 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_99 : Impossible ⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩ := by
  apply certify (h:=⟨4194271,33834814,23,2/33834813,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/33834813 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,19807040628566084398385987584,{223,19423,126943,131071,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_98
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_100 : Impossible ⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩ := by
  apply certify (h:=⟨4194271,18507556,23,2/18507555,fun f=>if f=223 then 2/8662656 else if f=19423 then 2/8662656 else if f=126943 then 2/16248702 else if f=131071 then 2/4194270 else if f=262111 then 2/18507555 else 0⟩) (kids:=[⟨524221,0,37778931862957161709568,{223,19423,126943,131071,524221}⟩,⟨524287,0,9903520314283042199192993792,{223,19423,126943,131071,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_97
  · exact node_1_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_101 : Impossible ⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩ := by
  apply certify (h:=⟨524287,10371026,19,2/10371025,fun f=>if f=223 then 2/8662656 else if f=8191 then 2/1048446 else if f=19423 then 2/8662656 else if f=126943 then 2/10371025 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,4722366482869645213696,{223,8191,126943,131071,155383}⟩,⟨262111,0,18889465931478580854784,{223,19423,126943,131071,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_84
  · exact node_1_100
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_102 : Impossible ⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩ := by
  apply certify (h:=⟨16248703,69875454,25,2/69875453,fun f=>if f=223 then 2/69875453 else if f=126943 then 2/16248702 else if f=155383 then 2/69875453 else if f=524221 then 2/69875453 else if f=1048573 then 2/69875453 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_103 : Impossible ⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩ := by
  apply certify (h:=⟨16248703,40148445,25,2/40148444,fun f=>if f=223 then 2/40148444 else if f=126943 then 2/16248702 else if f=155383 then 2/40148444 else if f=524221 then 2/40148444 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,2417851639229258349412352,{223,126943,155383,524221,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_102
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_104 : Impossible ⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩ := by
  apply certify (h:=⟨16248703,19281638,25,2/19281637,fun f=>if f=223 then 2/19281637 else if f=126943 then 2/16248702 else if f=155383 then 2/19281637 else if f=524221 then 2/19281637 else 0⟩) (kids:=[⟨524287,0,1208925819614629174706176,{223,126943,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_103
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_105 : Impossible ⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩ := by
  apply certify (h:=⟨524287,13208718,19,2/13208717,fun f=>if f=223 then 2/13208717 else if f=126943 then 2/13208717 else if f=155383 then 2/13208717 else if f=262111 then 2/13208717 else 0⟩) (kids:=[⟨524221,0,2305843009213693952,{223,126943,155383,524221}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_104
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_106 : Impossible ⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩ := by
  apply certify (h:=⟨524287,8103937,19,2/8103936,fun f=>if f=223 then 2/8103936 else if f=8191 then 2/1048446 else if f=126943 then 2/8103936 else if f=155383 then 2/8103936 else 0⟩) (kids:=[⟨262111,0,1152921504606846976,{223,126943,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_105
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_107 : Impossible ⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩ := by
  apply certify (h:=⟨262111,4905763,19,2/4905762,fun f=>if f=223 then 2/4905762 else if f=8191 then 2/262110 else if f=19423 then 2/4905762 else if f=126943 then 2/4905762 else 0⟩) (kids:=[⟨131071,0,590295810358705651712,{223,8191,19423,126943,131071}⟩,⟨155383,0,36028797018963968,{223,8191,126943,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_101
  · exact node_1_106
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_108 : Impossible ⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩ := by
  apply certify (h:=⟨14154247,122869984,25,2/122869983,fun f=>if f=155383 then 2/122869983 else if f=524221 then 2/122869983 else if f=1048573 then 2/122869983 else if f=1769281 then 2/14154246 else if f=4194271 then 2/33554166 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_109 : Impossible ⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩ := by
  apply certify (h:=⟨14154247,92697325,25,2/92697324,fun f=>if f=131071 then 2/67108350 else if f=155383 then 2/92697324 else if f=524221 then 2/92697324 else if f=1048573 then 2/92697324 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[⟨4194271,0,633825300114114700748351602688,{155383,524221,1048573,1769281,4194271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_108
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_110 : Impossible ⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩ := by
  apply certify (h:=⟨4194271,95807492,23,2/95807491,fun f=>if f=223 then 2/95807491 else if f=131071 then 2/4194270 else if f=155383 then 2/95807491 else if f=524221 then 2/95807491 else if f=1048573 then 2/95807491 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_111 : Impossible ⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩ := by
  apply certify (h:=⟨4194271,65099832,23,2/65099831,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/65099831 else if f=524221 then 2/65099831 else if f=1048573 then 2/65099831 else 0⟩) (kids:=[⟨1769281,0,19807040628566084398385987584,{131071,155383,524221,1048573,1769281}⟩,⟨2031103,0,5070602400912917605986812821504,{223,131071,155383,524221,1048573,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_109
  · exact node_1_110
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_112 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩ := by
  apply certify (h:=⟨4194271,46763523,23,2/46763522,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/46763522 else if f=524221 then 2/46763522 else if f=524287 then 2/16777182 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_113 : Impossible ⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩ := by
  apply certify (h:=⟨4194271,50064211,23,2/50064210,fun f=>if f=223 then 2/50064210 else if f=131071 then 2/4194270 else if f=155383 then 2/50064210 else if f=524221 then 2/50064210 else if f=524287 then 2/16777182 else if f=2031103 then 2/16248822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_114 : Impossible ⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩ := by
  apply certify (h:=⟨4194271,40164241,23,2/40164240,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/7077126 else if f=131071 then 2/4194270 else if f=155383 then 2/40164240 else if f=524221 then 2/40164240 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,9903520314283042199192993792,{223,3967,131071,155383,524221,1048573}⟩,⟨1769281,0,9903520314283042199192993792,{131071,155383,524221,524287,1769281}⟩,⟨2031103,0,2535301200456458802993406410752,{223,131071,155383,524221,524287,2031103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_111
  · exact node_1_112
  · exact node_1_113
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_115 : Impossible ⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩ := by
  apply certify (h:=⟨1769281,20467939,21,2/20467938,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/20467938 else if f=524221 then 2/20467938 else 0⟩) (kids:=[⟨524287,0,4951760157141521099596496896,{223,3967,131071,155383,524221,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_114
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_116 : Impossible ⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩ := by
  apply certify (h:=⟨4194271,31266407,23,2/31266406,fun f=>if f=131071 then 2/4194270 else if f=155383 then 2/31266406 else if f=262111 then 2/31266406 else if f=1048573 then 2/31266406 else if f=1769281 then 2/14154246 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_117 : Impossible ⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩ := by
  apply certify (h:=⟨2031103,29038635,21,2/29038634,fun f=>if f=223 then 2/7077126 else if f=3967 then 2/2031102 else if f=131071 then 2/4194270 else if f=155383 then 2/29038634 else if f=262111 then 2/29038634 else if f=1048573 then 2/29038634 else 0⟩) (kids:=[⟨1769281,0,9903520314283042199192993792,{131071,155383,262111,1048573,1769281}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_116
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_118 : Impossible ⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩ := by
  apply certify (h:=⟨1769281,22740913,21,2/22740912,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/22740912 else if f=262111 then 2/22740912 else if f=524287 then 2/16777182 else 0⟩) (kids:=[⟨1048573,0,4951760157141521099596496896,{223,3967,131071,155383,262111,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_117
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_119 : Impossible ⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩ := by
  apply certify (h:=⟨1769281,14275062,21,2/14275061,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=131071 then 2/4194270 else if f=155383 then 2/14275061 else if f=262111 then 2/14275061 else 0⟩) (kids:=[⟨524221,0,9444732965739290427392,{223,3967,131071,155383,524221}⟩,⟨524287,0,2475880078570760549798248448,{223,3967,131071,155383,262111,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_115
  · exact node_1_118
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_120 : Impossible ⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩ := by
  apply certify (h:=⟨524287,8893422,19,2/8893421,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/1048446 else if f=131071 then 2/4194270 else if f=155383 then 2/8893421 else 0⟩) (kids:=[⟨262111,0,4722366482869645213696,{223,3967,131071,155383,262111}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_119
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_121 : Impossible ⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩ := by
  apply certify (h:=⟨262111,5436279,19,2/5436278,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/5436278 else if f=131071 then 2/4194270 else 0⟩) (kids:=[⟨155383,0,147573952589676412928,{223,3967,8191,131071,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_120
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_122 : Impossible ⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩ := by
  apply certify (h:=⟨262111,4507257,19,2/4507256,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=155383 then 2/4507256 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_123 : Impossible ⟨19423,0,140737488355328,{223,3967,8191,19423}⟩ := by
  apply certify (h:=⟨262111,3307875,19,2/3307874,fun f=>if f=223 then 2/1769280 else if f=3967 then 2/1769280 else if f=8191 then 2/262110 else if f=19423 then 2/3307874 else 0⟩) (kids:=[⟨126943,0,4503599627370496,{223,8191,19423,126943}⟩,⟨131071,0,18446744073709551616,{223,3967,8191,19423,131071}⟩,⟨155383,0,1125899906842624,{223,3967,8191,155383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_107
  · exact node_1_121
  · exact node_1_122
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_124 : Impossible ⟨8191,0,4398046511104,{223,607,3967,8191}⟩ := by
  apply certify (h:=⟨126943,1057276,17,2/1057275,fun f=>if f=223 then 2/1057275 else if f=607 then 2/1057275 else if f=3967 then 2/126942 else if f=8191 then 2/262110 else 0⟩) (kids:=[⟨16381,0,8796093022208,{223,607,3967,16381}⟩,⟨19423,0,140737488355328,{223,3967,8191,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_41
  · exact node_1_123
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_125 : Impossible ⟨19423,0,17179869184,{223,3967,19423}⟩ := by
  apply certify (h:=⟨126943,478626,17,2/478625,fun f=>if f=223 then 2/478625 else if f=3967 then 2/126942 else if f=19423 then 2/155382 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_126 : Impossible ⟨3967,0,536870912,{223,607,3967}⟩ := by
  apply certify (h:=⟨126943,354024,17,2/354023,fun f=>if f=223 then 2/354023 else if f=607 then 2/354023 else if f=3967 then 2/126942 else 0⟩) (kids:=[⟨7933,0,1073741824,{223,607,7933}⟩,⟨8191,0,4398046511104,{223,607,3967,8191}⟩,⟨19423,0,17179869184,{223,3967,19423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_33
  · exact node_1_124
  · exact node_1_125
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_127 : Impossible ⟨16381,0,68719476736,{31,223,607,16381}⟩ := by
  apply certify (h:=⟨19423,300034,15,2/300033,fun f=>if f=31 then 2/37632 else if f=223 then 2/300033 else if f=607 then 2/19422 else if f=16381 then 2/300033 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_128 : Impossible ⟨8191,0,34359738368,{31,223,607,8191}⟩ := by
  apply certify (h:=⟨19423,244154,15,2/244153,fun f=>if f=31 then 2/37632 else if f=223 then 2/244153 else if f=607 then 2/19422 else if f=8191 then 2/244153 else 0⟩) (kids:=[⟨16381,0,68719476736,{31,223,607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_127
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_129 : Impossible ⟨607,0,4194304,{31,223,607}⟩ := by
  apply certify (h:=⟨19423,155662,15,2/155661,fun f=>if f=31 then 2/37632 else if f=223 then 2/155661 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨991,0,134217728,{223,607,991}⟩,⟨1213,0,8388608,{31,223,1213}⟩,⟨1783,0,33554432,{31,607,1783}⟩,⟨3967,0,536870912,{223,607,3967}⟩,⟨8191,0,34359738368,{31,223,607,8191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_1_17
  · exact node_1_18
  · exact node_1_19
  · exact node_1_126
  · exact node_1_128
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_130 : Impossible ⟨7927,0,268435456,{19,1783,7927}⟩ := by
  apply certify (h:=⟨8191,174828,13,2/174827,fun f=>if f=19 then 2/174827 else if f=1783 then 2/174827 else if f=7927 then 2/174827 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_131 : Impossible ⟨1783,0,33554432,{19,991,1783}⟩ := by
  apply certify (h:=⟨8191,132959,13,2/132958,fun f=>if f=19 then 2/37656 else if f=991 then 2/37656 else if f=1783 then 2/132958 else 0⟩) (kids:=[⟨7927,0,268435456,{19,1783,7927}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_130
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_132 : Impossible ⟨991,0,4194304,{19,223,991}⟩ := by
  apply certify (h:=⟨7927,64414,13,2/64413,fun f=>if f=19 then 2/37656 else if f=223 then 2/64413 else if f=991 then 2/7926 else 0⟩) (kids:=[⟨1783,0,33554432,{19,991,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_131
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_133 : Impossible ⟨1783,0,1048576,{19,31,1783}⟩ := by
  apply certify (h:=⟨3967,45632,13,2/45631,fun f=>if f=19 then 2/45631 else if f=31 then 2/3966 else if f=1783 then 2/45631 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_134 : Impossible ⟨223,0,131072,{19,31,223}⟩ := by
  apply certify (h:=⟨3967,33434,13,2/33433,fun f=>if f=19 then 2/33433 else if f=31 then 2/3966 else if f=223 then 2/33433 else 0⟩) (kids:=[⟨607,0,4194304,{31,223,607}⟩,⟨991,0,4194304,{19,223,991}⟩,⟨1783,0,1048576,{19,31,1783}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_129
  · exact node_1_132
  · exact node_1_133
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_135 : Impossible ⟨1213,0,524288,{433,1213}⟩ := by
  apply certify (h:=⟨3463,33490,13,2/33489,fun f=>if f=433 then 2/3462 else if f=1213 then 2/33489 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_136 : Impossible ⟨607,0,262144,{433,607}⟩ := by
  apply certify (h:=⟨3463,22955,13,2/22954,fun f=>if f=433 then 2/3462 else if f=607 then 2/19422 else 0⟩) (kids:=[⟨1213,0,524288,{433,1213}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_135
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_137 : Impossible ⟨433,0,8192,{19,433}⟩ := by
  apply certify (h:=⟨3463,14104,13,2/14103,fun f=>if f=19 then 2/14103 else if f=433 then 2/3462 else 0⟩) (kids:=[⟨607,0,262144,{433,607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_136
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_138 : Impossible ⟨991,0,4194304,{7,607,991}⟩ := by
  apply certify (h:=⟨1213,17913,11,2/17912,fun f=>if f=7 then 2/3582 else if f=607 then 2/1212 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_139 : Impossible ⟨607,0,131072,{7,31,607}⟩ := by
  apply certify (h:=⟨1213,14251,11,2/14250,fun f=>if f=7 then 2/3582 else if f=31 then 2/3966 else if f=607 then 2/1212 else 0⟩) (kids:=[⟨991,0,4194304,{7,607,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_138
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_140 : Impossible ⟨991,0,131072,{7,19,991}⟩ := by
  apply certify (h:=⟨1063,12622,11,2/12621,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=991 then 2/7926 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_141 : Impossible ⟨31,0,4096,{7,19,31}⟩ := by
  apply certify (h:=⟨1063,10690,11,2/10689,fun f=>if f=7 then 2/1062 else if f=19 then 2/1062 else if f=31 then 2/3966 else 0⟩) (kids:=[⟨37,0,8192,{7,31,37}⟩,⟨61,0,8192,{7,19,61}⟩,⟨127,0,524288,{7,19,31,127}⟩,⟨151,0,32768,{7,31,151}⟩,⟨223,0,131072,{19,31,223}⟩,⟨433,0,8192,{19,433}⟩,⟨607,0,131072,{7,31,607}⟩,⟨991,0,131072,{7,19,991}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node_1_13
  · exact node_1_14
  · exact node_1_15
  · exact node_1_16
  · exact node_1_134
  · exact node_1_137
  · exact node_1_139
  · exact node_1_140
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_142 : Impossible ⟨73,0,512,{7,73}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_143 : Impossible ⟨223,0,1048576,{37,127,223}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_144 : Impossible ⟨127,0,32768,{7,37,127}⟩ := by
  apply certify (h:=⟨1777,18421,11,2/18420,fun f=>if f=7 then 2/1776 else if f=37 then 2/8286 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨223,0,1048576,{37,127,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_143
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_145 : Impossible ⟨223,0,8192,{37,223}⟩ := by
  apply certify (h:=⟨1783,8391,11,2/8390,fun f=>if f=37 then 2/8390 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_146 : Impossible ⟨37,0,256,{7,37}⟩ := by
  apply certify (h:=⟨3583,5181,13,2/5180,fun f=>if f=7 then 2/3582 else if f=37 then 2/5180 else 0⟩) (kids:=[⟨73,0,512,{7,73}⟩,⟨127,0,32768,{7,37,127}⟩,⟨223,0,8192,{37,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_142
  · exact node_1_144
  · exact node_1_145
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_147 : Impossible ⟨127,0,16384,{7,19,127}⟩ := by
  apply certify (h:=⟨151,2333,9,2/2332,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else if f=127 then 2/1776 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_148 : Impossible ⟨19,0,128,{7,19}⟩ := by
  apply certify (h:=⟨151,1597,9,2/1596,fun f=>if f=7 then 2/222 else if f=19 then 2/150 else 0⟩) (kids:=[⟨31,0,4096,{7,19,31}⟩,⟨37,0,256,{7,37}⟩,⟨127,0,16384,{7,19,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_141
  · exact node_1_146
  · exact node_1_147
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_149 : Impossible ⟨487,0,4294967296,{127,223,313,487}⟩ := by
  apply certify (h:=⟨1783,15677,11,2/15676,fun f=>if f=127 then 2/15676 else if f=223 then 2/1782 else if f=313 then 2/2502 else if f=487 then 2/15582 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_150 : Impossible ⟨313,0,536870912,{61,127,223,313}⟩ := by
  apply certify (h:=⟨1783,11202,11,2/11201,fun f=>if f=61 then 2/1950 else if f=127 then 2/11201 else if f=223 then 2/1782 else if f=313 then 2/2502 else 0⟩) (kids:=[⟨487,0,4294967296,{127,223,313,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_149
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_151 : Impossible ⟨487,0,2147483648,{127,157,223,487}⟩ := by
  apply certify (h:=⟨1783,9672,11,2/9671,fun f=>if f=127 then 2/9671 else if f=157 then 2/5022 else if f=223 then 2/1782 else if f=487 then 2/9671 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_152 : Impossible ⟨223,0,268435456,{61,127,157,223}⟩ := by
  apply certify (h:=⟨1783,7764,11,2/7763,fun f=>if f=61 then 2/1950 else if f=127 then 2/7763 else if f=157 then 2/5022 else if f=223 then 2/1782 else 0⟩) (kids:=[⟨313,0,536870912,{61,127,223,313}⟩,⟨487,0,2147483648,{127,157,223,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_150
  · exact node_1_151
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_153 : Impossible ⟨487,0,134217728,{7,127,313,487}⟩ := by
  apply certify (h:=⟨1777,8382,11,2/8381,fun f=>if f=7 then 2/1776 else if f=127 then 2/1776 else if f=313 then 2/2502 else if f=487 then 2/8381 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_154 : Impossible ⟨313,0,16777216,{7,61,127,313}⟩ := by
  apply certify (h:=⟨853,6912,11,2/6911,fun f=>if f=7 then 2/852 else if f=61 then 2/852 else if f=127 then 2/1776 else if f=313 then 2/2502 else 0⟩) (kids:=[⟨487,0,134217728,{7,127,313,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_153
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_155 : Impossible ⟨157,0,8388608,{7,61,127,157}⟩ := by
  apply certify (h:=⟨487,5434,9,2/5433,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=127 then 2/1776 else if f=157 then 2/5022 else 0⟩) (kids:=[⟨223,0,268435456,{61,127,157,223}⟩,⟨313,0,16777216,{7,61,127,313}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_152
  · exact node_1_154
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_156 : Impossible ⟨223,0,134217728,{61,79,127,223}⟩ := by
  apply certify (h:=⟨487,4829,9,2/4828,fun f=>if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/4828 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_157 : Impossible ⟨127,0,4194304,{7,61,79,127}⟩ := by
  apply certify (h:=⟨487,3818,9,2/3817,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=79 then 2/630 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨157,0,8388608,{7,61,127,157}⟩,⟨223,0,134217728,{61,79,127,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_155
  · exact node_1_156
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_158 : Impossible ⟨223,0,2097152,{61,157,223}⟩ := by
  apply certify (h:=⟨313,3882,9,2/3881,fun f=>if f=61 then 2/486 else if f=157 then 2/312 else if f=223 then 2/1782 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_159 : Impossible ⟨157,0,65536,{7,61,157}⟩ := by
  apply certify (h:=⟨313,3123,9,2/3122,fun f=>if f=7 then 2/852 else if f=61 then 2/486 else if f=157 then 2/312 else 0⟩) (kids:=[⟨223,0,2097152,{61,157,223}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_158
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_160 : Impossible ⟨79,0,32768,{7,61,79}⟩ := by
  apply certify (h:=⟨223,2447,9,2/2446,fun f=>if f=7 then 2/222 else if f=61 then 2/486 else if f=79 then 2/630 else 0⟩) (kids:=[⟨127,0,4194304,{7,61,79,127}⟩,⟨157,0,65536,{7,61,157}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_157
  · exact node_1_159
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_161 : Impossible ⟨139,0,1048576,{61,127,139}⟩ := by
  apply certify (h:=⟨277,2668,9,2/2667,fun f=>if f=61 then 2/486 else if f=127 then 2/2667 else if f=139 then 2/276 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_162 : Impossible ⟨127,0,262144,{5,7,61,127}⟩ := by
  apply certify (h:=⟨223,2410,9,2/2409,fun f=>if f=5 then 2/1278 else if f=7 then 2/222 else if f=61 then 2/486 else if f=127 then 2/1776 else 0⟩) (kids:=[⟨139,0,1048576,{61,127,139}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_161
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_163 : Impossible ⟨61,0,2048,{5,7,61}⟩ := by
  apply certify (h:=⟨139,1718,9,2/1717,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=61 then 2/486 else 0⟩) (kids:=[⟨79,0,32768,{7,61,79}⟩,⟨127,0,262144,{5,7,61,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_160
  · exact node_1_162
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_164 : Impossible ⟨127,0,2097152,{7,31,79,127}⟩ := by
  apply certify (h:=⟨157,2177,9,2/2176,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else if f=127 then 2/1776 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_165 : Impossible ⟨79,0,16384,{7,31,79}⟩ := by
  apply certify (h:=⟨157,1582,9,2/1581,fun f=>if f=7 then 2/222 else if f=31 then 2/432 else if f=79 then 2/156 else 0⟩) (kids:=[⟨127,0,2097152,{7,31,79,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_164
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_166 : Impossible ⟨31,0,1024,{5,7,31}⟩ := by
  apply certify (h:=⟨127,1246,7,2/1245,fun f=>if f=5 then 2/138 else if f=7 then 2/138 else if f=31 then 2/432 else 0⟩) (kids:=[⟨61,0,2048,{5,7,61}⟩,⟨79,0,16384,{7,31,79}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_163
  · exact node_1_165
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_167 : Impossible ⟨7,0,32,{5,7}⟩ := by
  apply certify (h:=⟨79,701,7,2/700,fun f=>if f=5 then 2/78 else if f=7 then 2/138 else 0⟩) (kids:=[⟨13,0,64,{5,13}⟩,⟨19,0,128,{7,19}⟩,⟨31,0,1024,{5,7,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_1_12
  · exact node_1_148
  · exact node_1_166
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_168 : Impossible ⟨19,0,16,{19}⟩ := by
  apply certify (h:=⟨31,317,5,2/316,fun f=>if f=19 then 2/36 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_169 : Impossible ⟨5,0,4,{5}⟩ := by
  apply certify (h:=⟨31,251,5,2/250,fun f=>if f=5 then 2/78 else 0⟩) (kids:=[⟨7,0,32,{5,7}⟩,⟨19,0,16,{19}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_167
  · exact node_1_168
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_170 : Impossible ⟨103,0,262144,{43,61,103}⟩ := by
  apply certify (h:=⟨127,2357,7,2/2356,fun f=>if f=43 then 2/2356 else if f=61 then 2/486 else if f=103 then 2/822 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_171 : Impossible ⟨61,0,32768,{13,43,61}⟩ := by
  apply certify (h:=⟨127,1794,7,2/1793,fun f=>if f=13 then 2/1116 else if f=43 then 2/1116 else if f=61 then 2/486 else 0⟩) (kids:=[⟨103,0,262144,{43,61,103}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_170
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_172 : Impossible ⟨43,0,16384,{13,31,43}⟩ := by
  apply certify (h:=⟨103,1284,7,2/1283,fun f=>if f=13 then 2/102 else if f=31 then 2/990 else if f=43 then 2/1116 else 0⟩) (kids:=[⟨61,0,32768,{13,43,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_171
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_173 : Impossible ⟨61,0,8192,{11,13,61}⟩ := by
  apply certify (h:=⟨103,1150,7,2/1149,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_174 : Impossible ⟨31,0,4096,{11,13,31}⟩ := by
  apply certify (h:=⟨103,921,7,2/920,fun f=>if f=11 then 2/570 else if f=13 then 2/102 else if f=31 then 2/920 else 0⟩) (kids:=[⟨43,0,16384,{13,31,43}⟩,⟨61,0,8192,{11,13,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_172
  · exact node_1_173
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_175 : Impossible ⟨13,0,128,{11,13}⟩ := by
  apply certify (h:=⟨43,573,7,2/572,fun f=>if f=11 then 2/42 else if f=13 then 2/102 else 0⟩) (kids:=[⟨31,0,4096,{11,13,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_174
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_176 : Impossible ⟨11,0,64,{7,11}⟩ := by
  apply certify (h:=⟨31,356,5,2/355,fun f=>if f=7 then 2/222 else if f=11 then 2/42 else 0⟩) (kids:=[⟨13,0,128,{11,13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_1_175
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_177 : Impossible ⟨13,1,32,{13}⟩ := by
  apply certify (h:=⟨31,335,5,2/46,fun f=>if f=13 then 2/102 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_178 : Impossible ⟨7,1,16,{7}⟩ := by
  apply certify (h:=⟨23,253,5,2/22,fun f=>if f=7 then 2/40 else 0⟩) (kids:=[⟨11,0,64,{7,11}⟩,⟨13,1,32,{13}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_176
  · exact node_1_177
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_179 : Impossible ⟨3,1,2,∅⟩ := by
  apply certify (h:=⟨11,151,5,2/10,fun f=>0⟩) (kids:=[⟨5,0,4,{5}⟩,⟨7,1,16,{7}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_169
  · exact node_1_178
theorem charge1_impossible : Impossible ⟨3,1,2,∅⟩ := node_1_179
end SevenComponents

/- Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace SevenComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_0 : Impossible ⟨5,1,16,{5}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_1 : Impossible ⟨7,2,64,{7}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_2 : Impossible ⟨31,1,1024,{11,31}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_3 : Impossible ⟨47,0,2048,{43,47}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_4 : Impossible ⟨127,1,16384,{43,127}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_5 : Impossible ⟨191,0,8192,{43,191}⟩ := by
  apply certify (h:=⟨5503,23466,13,2/23465,fun f=>if f=43 then 2/5502 else if f=191 then 2/23465 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_6 : Impossible ⟨257,0,256,{257}⟩ := by
  apply certify (h:=⟨4111,12851,13,2/12850,fun f=>if f=257 then 2/4110 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_7 : Impossible ⟨383,0,16384,{43,383}⟩ := by
  apply certify (h:=⟨1531,11626,11,2/11625,fun f=>if f=43 then 2/5502 else if f=383 then 2/1530 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_8 : Impossible ⟨43,1,128,{43}⟩ := by
  apply certify (h:=⟨1031,7741,11,2/6142,fun f=>if f=43 then 2/1030 else 0⟩) (kids:=[⟨47,0,2048,{43,47}⟩,⟨127,1,16384,{43,127}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩,⟨383,0,16384,{43,383}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_3
  · exact node_2_4
  · exact node_2_5
  · exact node_2_6
  · exact node_2_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_9 : Impossible ⟨6007,0,8388608,{11,127,6007}⟩ := by
  apply certify (h:=⟨8191,185249,13,2/185248,fun f=>if f=11 then 2/185248 else if f=127 then 2/185248 else if f=6007 then 2/185248 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_10 : Impossible ⟨751,0,1048576,{11,127,751}⟩ := by
  apply certify (h:=⟨8191,128617,13,2/128616,fun f=>if f=11 then 2/128616 else if f=127 then 2/128616 else if f=751 then 2/128616 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_11 : Impossible ⟨1033,0,131072,{127,1033}⟩ := by
  apply certify (h:=⟨8191,66147,13,2/66146,fun f=>if f=127 then 2/66146 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_12 : Impossible ⟨127,0,65536,{11,47,127}⟩ := by
  apply certify (h:=⟨8191,37367,13,2/37366,fun f=>if f=11 then 2/37366 else if f=47 then 2/37366 else if f=127 then 2/37366 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_10
  · exact node_2_11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_13 : Impossible ⟨47,0,512,{11,47}⟩ := by
  apply certify (h:=⟨751,6205,11,2/6204,fun f=>if f=11 then 2/1032 else if f=47 then 2/750 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_14 : Impossible ⟨131,0,16384,{127,131}⟩ := by
  apply certify (h:=⟨523,3946,11,2/3945,fun f=>if f=127 then 2/3945 else if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_15 : Impossible ⟨191,0,262144,{11,127,191}⟩ := by
  apply certify (h:=⟨3990,3989,13,2/3988,fun f=>if f=11 then 2/3988 else if f=127 then 2/3988 else if f=191 then 2/3988 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_16 : Impossible ⟨127,1,4096,{11,127}⟩ := by
  apply certify (h:=⟨263,3089,9,2/382,fun f=>if f=11 then 2/262 else if f=127 then 2/760 else 0⟩) (kids:=[⟨131,0,16384,{127,131}⟩,⟨191,0,262144,{11,127,191}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_14
  · exact node_2_15
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_17 : Impossible ⟨131,0,128,{131}⟩ := by
  apply certify (h:=⟨523,2184,11,2/2183,fun f=>if f=131 then 2/522 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_18 : Impossible ⟨11,1,32,{11}⟩ := by
  apply certify (h:=⟨191,1981,9,2/190,fun f=>if f=11 then 2/262 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨43,1,128,{43}⟩,⟨47,0,512,{11,47}⟩,⟨127,1,4096,{11,127}⟩,⟨131,0,128,{131}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_2
  · exact node_2_8
  · exact node_2_13
  · exact node_2_16
  · exact node_2_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_19 : Impossible ⟨67,0,4096,{61,67}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_20 : Impossible ⟨487,0,16777216,{127,271,487}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_21 : Impossible ⟨541,0,4194304,{61,127,541}⟩ := abundant _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_22 : Impossible ⟨1951,0,67108864,{127,271,1951}⟩ := by
  apply certify (h:=⟨8191,121447,13,2/121446,fun f=>if f=127 then 2/121446 else if f=271 then 2/34686 else if f=1951 then 2/15606 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_23 : Impossible ⟨271,0,2097152,{61,127,271}⟩ := by
  apply certify (h:=⟨8191,64316,13,2/64315,fun f=>if f=61 then 2/15492 else if f=127 then 2/15492 else if f=271 then 2/34686 else 0⟩) (kids:=[⟨487,0,16777216,{127,271,487}⟩,⟨541,0,4194304,{61,127,541}⟩,⟨1951,0,67108864,{127,271,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_20
  · exact node_2_21
  · exact node_2_22
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_24 : Impossible ⟨1087,0,67108864,{127,487,1087}⟩ := by
  apply certify (h:=⟨8191,38894,13,2/38893,fun f=>if f=127 then 2/38893 else if f=487 then 2/15582 else if f=1087 then 2/38893 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_25 : Impossible ⟨487,0,1048576,{17,127,487}⟩ := by
  apply certify (h:=⟨8191,25762,13,2/25761,fun f=>if f=17 then 2/25761 else if f=127 then 2/25761 else if f=487 then 2/15582 else 0⟩) (kids:=[⟨1087,0,67108864,{127,487,1087}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_26 : Impossible ⟨127,0,131072,{17,61,127}⟩ := by
  apply certify (h:=⟨1087,14704,11,2/14703,fun f=>if f=17 then 2/1086 else if f=61 then 2/1950 else if f=127 then 2/14703 else 0⟩) (kids:=[⟨271,0,2097152,{61,127,271}⟩,⟨487,0,1048576,{17,127,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_23
  · exact node_2_25
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_27 : Impossible ⟨487,0,131072,{271,487}⟩ := by
  apply certify (h:=⟨541,8750,11,2/8749,fun f=>if f=271 then 2/540 else if f=487 then 2/8749 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_28 : Impossible ⟨271,0,16384,{61,271}⟩ := by
  apply certify (h:=⟨541,6748,11,2/6747,fun f=>if f=61 then 2/1950 else if f=271 then 2/540 else 0⟩) (kids:=[⟨487,0,131072,{271,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_29 : Impossible ⟨61,0,1024,{17,61}⟩ := by
  apply certify (h:=⟨487,4787,9,2/4786,fun f=>if f=17 then 2/1086 else if f=61 then 2/486 else 0⟩) (kids:=[⟨67,0,4096,{61,67}⟩,⟨127,0,131072,{17,61,127}⟩,⟨271,0,16384,{61,271}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_19
  · exact node_2_26
  · exact node_2_28
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_30 : Impossible ⟨127,0,262144,{31,67,127}⟩ := by
  apply certify (h:=⟨991,11294,11,2/11293,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else if f=127 then 2/7872 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_31 : Impossible ⟨67,0,2048,{31,67}⟩ := by
  apply certify (h:=⟨991,4298,11,2/4297,fun f=>if f=31 then 2/990 else if f=67 then 2/2142 else 0⟩) (kids:=[⟨127,0,262144,{31,67,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_32 : Impossible ⟨127,0,65536,{17,31,127}⟩ := by
  apply certify (h:=⟨271,3364,9,2/3363,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else if f=127 then 2/3363 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_33 : Impossible ⟨31,0,512,{17,31}⟩ := by
  apply certify (h:=⟨271,2109,9,2/2108,fun f=>if f=17 then 2/270 else if f=31 then 2/990 else 0⟩) (kids:=[⟨61,0,1024,{17,61}⟩,⟨67,0,2048,{31,67}⟩,⟨127,0,65536,{17,31,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_2_29
  · exact node_2_31
  · exact node_2_32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_34 : Impossible ⟨17,0,16,{17}⟩ := by
  apply certify (h:=⟨67,851,7,2/850,fun f=>if f=17 then 2/66 else 0⟩) (kids:=[⟨31,0,512,{17,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_35 : Impossible ⟨61,1,8192,{47,61}⟩ := by
  apply certify (h:=⟨127,1473,7,2/190,fun f=>if f=47 then 2/280 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_36 : Impossible ⟨47,1,4096,{31,47}⟩ := by
  apply certify (h:=⟨127,1113,7,2/190,fun f=>if f=31 then 2/742 else if f=47 then 2/280 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_2_35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_37 : Impossible ⟨61,2,512,{61}⟩ := by
  apply certify (h:=⟨71,1039,7,2/140,fun f=>if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_38 : Impossible ⟨31,2,256,{31}⟩ := by
  apply certify (h:=⟨71,850,7,2/140,fun f=>if f=31 then 2/556 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_2_36
  · exact node_2_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_39 : Impossible ⟨3,2,8,∅⟩ := by
  apply certify (h:=⟨47,541,7,2/46,fun f=>0⟩) (kids:=[⟨5,1,16,{5}⟩,⟨7,2,64,{7}⟩,⟨11,1,32,{11}⟩,⟨17,0,16,{17}⟩,⟨31,2,256,{31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_2_0
  · exact node_2_1
  · exact node_2_18
  · exact node_2_34
  · exact node_2_38
theorem charge2_impossible : Impossible ⟨3,2,8,∅⟩ := node_2_39
end SevenComponents

namespace SevenComponents
open Finset

theorem component_input : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False := by
  intro h m F P choice pos lo hi pr eq
  have real : Realizes ⟨3,h,2^((3^h).log2),∅⟩ :=
    ⟨F,m,P,pos,lo,hi,fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩,by simp,by simpa using eq⟩
  rcases choice with rfl|rfl
  · exact charge1_impossible real
  · exact charge2_impossible real

end SevenComponents

/- The odd exponent in a stripped seven-three balance is prime above 9999.
The component partition and normalization proof is adapted from the merged
SevenComponents.multiplier_bound and SevenComponents.odd_prime_of_component_tables. -/

namespace OMA.ShiftedPrime

open Finset SevenComponents

private theorem raw_multiplier
    (unfeasible : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H1)
    {T a : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (raw : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p))
    (tbig : 100 ≤ T)
    (zero : ∀ (G Y : ℕ) (P : Finset ℕ), 2^T ≤ Y → (2^T+1)*G = 2^T*Y+1 →
      (∀ p ∈ P, p.Prime ∧ 3 < p) → (∃ v : ℕ, Y=2^v) → G*(∏ p ∈ P, (p+1))=Y*(∏ p ∈ P, p) → False)
    (res : a % (2*T) = T) : a ≤ T := by
  classical
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-7)*3^5 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized hh tbig greater.le fac.symm fl upper
  have compnorm : a-7-u + ((3^(5-h):ℕ).log2)=a-T := by have := (levels hh).2.2; omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors tbig greater.le fac.symm
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+((3^h:ℕ).log2)=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(((3^h:ℕ).log2))*(∏q∈S,(q+1))=2^u*2^(((3^h:ℕ).log2))*3^h*(∏q∈S,q)
    linear_combination 2^(((3^h:ℕ).log2))*e
  have lf := fun ch => ex h u T (2^T+1) L ch norm (by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu) (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) (a-T) G R ch compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : ((3^0:ℕ).log2)=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=5) : False := by
    subst h
    have l0 : ((3^(5-5):ℕ).log2)=0 := by decide
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact zero G _ R (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · exact hfiv rfl

theorem stripped_odd_prime
    (unfeasible : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H1)
    {b : ℕ} {P : Finset ℕ} (large : 10000 ≤ b) (odd : Odd b)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (raw : (2^b+1)*(∏ p ∈ P, (p+1)) = 2^(b-7)*243*(∏ p ∈ P, p)) : b.Prime := by
  let a := b
  change a.Prime
  change 10000 ≤ a at large
  by_contra comp
  let p:=a.minFac
  let T:=a/p
  have pp : p.Prime := Nat.minFac_prime (by omega : a≠1)
  have fac : a=T*p := (Nat.div_mul_cancel (Nat.minFac_dvd a)).symm
  have pT : p≤T := by
    have small := Nat.minFac_sq_le_self (by omega : 0<a) comp
    change p^2≤a at small
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [←fac,←pow_two]; exact small
  have t100 : 100≤T := by
    by_contra! low
    have lim := Nat.mul_le_mul (by omega : T≤99) (pT.trans (by omega : T≤99))
    omega
  have oa := Nat.odd_iff.mp odd
  change a%2=1 at oa
  rw [fac,Nat.mul_mod] at oa
  have tmod : T%2=1 := by
    by_contra! bad
    have e : T%2=0 := by omega
    simp [e] at oa
  have pmod : p%2=1 := by rw [tmod,one_mul,Nat.mod_mod] at oa; exact oa
  have com : ¬(T+1).Prime := by
    intro hp
    have d:2∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  have upper := raw_multiplier unfeasible pr raw t100
    (fun _ _ _=>no_zero_complement (by omega) com) (multiple_residue (by omega) (Nat.odd_iff.mpr pmod) fac)
  change a≤T at upper
  have bigger := Nat.mul_le_mul_left T pp.two_le
  omega

end OMA.ShiftedPrime

/- The twin-prime seed has a large prime factor with ternary residue two. -/

namespace OMA.ShiftedSeed

theorem large_root {b : ℕ} {P : Finset ℕ}
    (large : 9 ≤ b) (pb : b.Prime) (pa : (b+2).Prime)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^b+1) * (∏ p ∈ P, (p+1)) = 2^(b-7)*243*(∏ p ∈ P, p)) :
    ∃ t ∈ P, t.Prime ∧ t ∣ (2^b+1)/3 ∧ t%3=2 ∧ 2*b ∣ t-1 ∧ 2*b+1 ≤ t := by
  have ob := pb.odd_of_ne_two (by omega)
  have b3 : b%3=2 := by
    have db : ¬3 ∣ b := fun h => (by omega : 3≠b) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pb).mp h)
    have da : ¬3 ∣ b+2 := fun h => (by omega : 3≠b+2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp h)
    omega
  obtain ⟨C, eq, hm⟩ := R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) ob
  rw [Nat.add_comm 1 (2^b)] at eq
  change 2^b+1=3*C at eq
  have cofactor : (2^b+1)/3=C := by omega
  have cm : C%3=2 := (show C%3=b%3 from hm).trans b3
  obtain ⟨t,pt,tc,tm⟩ := R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C cm
  have ts : t ∣ 2^b+1 := by rw [eq]; exact tc.trans (dvd_mul_left C 3)
  have t2 : t≠2 := by
    rintro rfl
    have h := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) pb.ne_zero
    obtain ⟨k,hk⟩ := h
    omega
  have tall : 3<t := by have := pt.two_le; omega
  have member : t∈P := by
    have dv := dvd_mul_of_dvd_left ts (∏ p ∈ P, (p+1))
    rw [balance] at dv
    rcases pt.dvd_mul.mp dv with d | d
    · rcases pt.dvd_mul.mp d with dd | dd
      · have := Nat.le_of_dvd (by decide : 0<2) (pt.dvd_of_dvd_pow dd)
        omega
      · change t ∣ 3^5 at dd
        have h := Nat.le_of_dvd (by decide : 0<3) (pt.dvd_of_dvd_pow dd)
        omega
    · obtain ⟨p,pm,dp⟩ := (pt.prime.dvd_finsetProd_iff _).mp d
      simpa only [(Nat.prime_dvd_prime_iff_eq pt (pr p pm).1).mp dp] using pm
  letI : Fact t.Prime := ⟨pt⟩
  have seed := (ZMod.natCast_eq_zero_iff _ _).2 ts
  push_cast at seed
  have orderb : orderOf (-2 : ZMod t) = b := by
    have hpow : (-2 : ZMod t)^b=1 := by rw [ob.neg_pow]; linear_combination -seed
    rcases pb.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with one | self
    · have h := pow_orderOf_eq_one (-2 : ZMod t)
      rw [one,pow_one] at h
      have d3 : t∣3 := (ZMod.natCast_eq_zero_iff 3 t).mp (by push_cast; linear_combination -h)
      exact False.elim ((Nat.not_le_of_gt tall) (Nat.le_of_dvd (by decide : 0<3) d3))
    · exact self
  have nz : (-2 : ZMod t)≠0 := by
    intro h
    have d2 : t∣2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by push_cast; linear_combination -h)
    have := Nat.le_of_dvd (by decide : 0<2) d2
    omega
  have bd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [orderb] at bd
  have te := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have double := ob.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega : 2∣t-1) bd
  exact ⟨t,member,pt,cofactor ▸ tc,tm,double,by have := Nat.le_of_dvd (by omega : 0<t-1) double; omega⟩

end OMA.ShiftedSeed

/- Removal of a seed prime and control of its remaining successors. -/

namespace OMA.ShiftedCofactor
open Finset

/-- Erasing a root from both sides of a normalized balance frees one factor
of three because its successor is divisible by three. -/
theorem terminal_removal_normalized {b C t : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (ht : t.Prime) (big : 3<t)
    (root : t ∣ C) (res : t%3=2)
    (bal : C*(∏s∈P,(s+1)) = 2^(b-7)*81*(∏s∈P,s)) :
    t ∈ P ∧
    (∏s∈P.erase t,(s+1)) ∣ 2^(b-7)*3^3*(∏s∈P.erase t,s) := by
  classical
  have hd : t ∣ 2^(b-7)*81*(∏s∈P,s) := bal ▸ root.trans (dvd_mul_right C _)
  have mem : t ∈ P := by
    rcases ht.dvd_mul.mp hd with h | h
    · rcases ht.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0<2) (ht.dvd_of_dvd_pow h)
        omega
      · change t ∣ 3^4 at h
        have := Nat.le_of_dvd (by decide : 0<3) (ht.dvd_of_dvd_pow h)
        omega
    · obtain ⟨s,hs,div⟩ := (ht.prime.dvd_finsetProd_iff _).mp h
      have same := (Nat.prime_dvd_prime_iff_eq ht (pr s hs)).mp div
      exact same.symm ▸ hs
  refine ⟨mem,?_⟩
  obtain ⟨u,hu⟩ := root
  obtain ⟨v,hv⟩ : 3 ∣ t+1 := by omega
  rw [←mul_prod_erase P (fun s : ℕ => s+1) mem,
      ←mul_prod_erase P (fun s : ℕ => s) mem, hu,hv] at bal
  have rem : (u*v)*(∏s∈P.erase t,(s+1)) = 2^(b-7)*3^3*(∏s∈P.erase t,s) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3*t) (by positivity)
    linear_combination bal
  exact rem ▸ dvd_mul_left _ _

/-- With a root of the cofactor of the original binary shift, the remaining
successor product divides a number with only three factors of three available
outside its prime support. -/
theorem terminal_removal {b t : ℕ} {P : Finset ℕ} (ob : Odd b)
    (pr : ∀ p ∈ P, p.Prime) (ht : t.Prime) (big : 3<t)
    (root : t ∣ (2^b+1)/3) (res : t%3=2)
    (bal : (2^b+1)*(∏s∈P,(s+1))=2^(b-7)*243*(∏s∈P,s)) :
    t ∈ P ∧
    (∏s∈P.erase t,(s+1)) ∣ 2^(b-7)*3^3*(∏s∈P.erase t,s) := by
  have dv : 3 ∣ 2^b+1 := by simpa using ob.nat_add_dvd_pow_add_pow 2 1
  have eq : 2^b+1 = 3*((2^b+1)/3) := (Nat.mul_div_cancel' dv).symm
  apply terminal_removal_normalized pr ht big root res
  rw [eq] at bal
  apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
  linear_combination bal

end OMA.ShiftedCofactor


namespace OMA.ShiftedCofactor
open Finset

private theorem successor_coprime {N p : ℕ} (hp : p.Prime) (large : 3 < p) :
    p.Coprime (2^N*3^3) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro div
  rcases hp.dvd_mul.mp div with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
    omega

/-- A prime above three dividing a successor must appear in the remaining support. -/
theorem successor_prime_mem {R : Finset ℕ} {N p s : ℕ} (pr : ∀ z ∈ R, z.Prime)
    (hd : (∏ z ∈ R, (z+1)) ∣ 2^N*3^3*(∏ z ∈ R, z))
    (hp : p.Prime) (large : 3 < p) (hs : s ∈ R) (div : p ∣ s+1) : p ∈ R := by
  have whole := div.trans ((Finset.dvd_prod_of_mem (fun z : ℕ => z+1) hs).trans hd)
  have pure := (successor_coprime hp large).dvd_of_dvd_mul_left whole
  obtain ⟨z,hz,dp⟩ := (hp.prime.dvd_finsetProd_iff _).mp pure
  exact ((Nat.prime_dvd_prime_iff_eq hp (pr z hz)).mp dp).symm ▸ hz

/-- No prime above three can contribute two factors to the entire successor product. -/
theorem successor_prime_sq_not_dvd {R : Finset ℕ} {N p : ℕ} (pr : ∀ z ∈ R, z.Prime)
    (hd : (∏ z ∈ R, (z+1)) ∣ 2^N*3^3*(∏ z ∈ R, z))
    (hp : p.Prime) (large : 3 < p) : ¬p^2 ∣ ∏ z ∈ R, (z+1) := by
  have sf : Squarefree (∏ z ∈ R, z) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun z hz w hw ne => ?_)
      (fun z hz => (pr z hz).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr z hz) (pr w hw)).mpr ne)
  intro sq
  have dvd := ((successor_coprime hp large).pow_left 2).dvd_of_dvd_mul_left (sq.trans hd)
  exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (by simpa only [pow_two] using dvd)

/-- Two distinct successors cannot share a prime above three. -/
theorem successor_prime_unique {R : Finset ℕ} {N p s t : ℕ} (pr : ∀ z ∈ R, z.Prime)
    (hd : (∏ z ∈ R, (z+1)) ∣ 2^N*3^3*(∏ z ∈ R, z))
    (hp : p.Prime) (large : 3 < p) (hs : s ∈ R) (ht : t ∈ R)
    (ds : p ∣ s+1) (dt : p ∣ t+1) : s = t := by
  classical
  by_contra ne
  apply successor_prime_sq_not_dvd pr hd hp large
  rw [← Finset.mul_prod_erase R (fun z : ℕ => z+1) hs, pow_two]
  exact Nat.mul_dvd_mul ds
    (dt.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) (Finset.mem_erase.mpr ⟨Ne.symm ne, ht⟩)))

end OMA.ShiftedCofactor

/- Valuation budgets in the residual support after one seed is removed. -/

namespace OMA.ShiftedCofactor
open Finset

theorem residual_valuations {Q : Finset ℕ} {N : ℕ}
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (hd : (∏ s ∈ Q, (s+1)) ∣ 2^N*3^3*(∏ s ∈ Q, s)) :
    ((∑ p ∈ Q, (p+1).factorization 3) ≤ 3) ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  classical
  have nonzero (p : ℕ) (hp : p ∈ Q) := (pr p hp).1.ne_zero
  have ppos : 0 < ∏ p ∈ Q, p := prod_pos fun p hp => (pr p hp).1.pos
  have spos : 0 < ∏ p ∈ Q, (p+1) := prod_pos fun p _ => Nat.succ_pos p
  have raw := (Nat.factorization_le_iff_dvd spos.ne'
    (Nat.mul_ne_zero (by positivity) ppos.ne')).mpr hd
  have count (r : ℕ) : (∏ p ∈ Q, p).factorization r =
      if r ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply nonzero]
    calc
      _ = ∑ p ∈ Q, (if p = r then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(pr p hp).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have bound (r : ℕ) := raw r
  have formula (r : ℕ) :
      (∑ p ∈ Q, (p+1).factorization r) ≤
        ((if 2=r then N else 0) + (if 3=r then 3 else 0)) + (if r ∈ Q then 1 else 0) := by
    have h := bound r
    rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
      Nat.factorization_mul (by positivity) ppos.ne', Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, count] at h
    exact h
  have h3 : 3 ∉ Q := fun hp => (Nat.lt_irrefl 3) (pr 3 hp).2
  constructor
  · simpa [h3] using formula 3
  · intro r _ hr
    have n2 : 2 ≠ r := by omega
    have n3 : 3 ≠ r := by omega
    simpa [n2,n3] using formula r

end OMA.ShiftedCofactor

/- Removing a prime from the support changes its abundancy by an explicit factor. -/

namespace OMA.ShiftedWeight

open Finset

theorem relative_gap {x t H : ℚ} (hH : 1 ≤ H) (hx : 2*H ≤ x) (ht : 2*H ≤ t) :
    1 - 1/H ≤ (x/(x+1))*(t/(t+1)) := by
  have hpos : 0 < H := by linarith
  have hxp : 0 < x+1 := by linarith
  have htp : 0 < t+1 := by linarith
  have h1 : 1/(x+1) ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1/(t+1) ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have xeq : x/(x+1) = 1 - 1/(x+1) := by field_simp; ring
  have teq : t/(t+1) = 1 - 1/(t+1) := by field_simp; ring
  have sum : 1/(2*H) + 1/(2*H) = 1/H := by field_simp; ring
  rw [xeq,teq]
  nlinarith only [h1,h2,sum,mul_nonneg (le_of_lt (one_div_pos.mpr hxp)) (le_of_lt (one_div_pos.mpr htp))]

theorem interval_after_erasing {b t H : ℕ} {P : Finset ℕ} (large : 7 ≤ b)
    (nonzero : ∀ p ∈ P, 0<p) (tm : t ∈ P) (hH : 1 ≤ H)
    (hx : 2*H ≤ 2^b) (ht : 2*H ≤ t)
    (bal : (2^b+1)*(∏ p ∈ P,(p+1))=2^(b-7)*243*(∏ p ∈ P,p)) :
    let w := ∏ p ∈ P.erase t, (((p:ℚ)+1)/p)
    (243/128 : ℚ)*(1-1/(H:ℚ)) ≤ w ∧ w < (243/128 : ℚ) := by
  classical
  dsimp only
  let D : ℚ := ∏ p ∈ P.erase t, (p:ℚ)
  let N : ℚ := ∏ p ∈ P.erase t, ((p:ℚ)+1)
  have dpos : 0 < D := Finset.prod_pos fun p h => (by exact_mod_cast nonzero p (Finset.mem_of_mem_erase h))
  have htp : 0 < (t:ℚ) := by exact_mod_cast nonzero t tm
  have x0 : 0 < (2:ℚ)^b := by positivity
  have double : (2:ℚ)^b = 128*(2:ℚ)^(b-7) := by
    conv_lhs => rw [show b=7+(b-7) by omega,pow_add]
    norm_num
  have eq : ((2:ℚ)^b+1)*(((t:ℚ)+1)*N) = (2:ℚ)^(b-7)*243*((t:ℚ)*D) := by
    rw [←Finset.mul_prod_erase P (fun p:ℕ => p+1) tm,
      ←Finset.mul_prod_erase P (fun p:ℕ => p) tm] at bal
    have cast := congrArg (fun z : ℕ => (z:ℚ)) bal
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,
      Nat.cast_ofNat,N,D] using cast
  have weight : N/D = (243/128 : ℚ)*(((2:ℚ)^b/((2:ℚ)^b+1))*((t:ℚ)/(t+1))) := by
    field_simp
    linear_combination 128*eq - 243*t*D*double
  rw [Finset.prod_div_distrib]
  change (243/128 : ℚ)*(1-1/(H:ℚ)) ≤ N/D ∧ N/D < (243/128 : ℚ)
  rw [weight]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply relative_gap <;> exact_mod_cast (by assumption)
  · have a : (2:ℚ)^b / ((2:ℚ)^b+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have z : 0 ≤ (2:ℚ)^b / ((2:ℚ)^b+1) := by positivity
    have c : (t:ℚ)/(t+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have v := (mul_le_of_le_one_right z c).trans_lt a
    nlinarith

end OMA.ShiftedWeight

namespace OMA.ShiftedCofactor

/-- For a sufficiently large prime exponent, deleting a large root produces a
support with three powers of 3 available and abundancy in a specified interval.
Any verified exclusion of that interval therefore bounds the input exponent. -/
theorem shifted_of_gap {H : ℕ} (hH : 0 < H)
    (table : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H1)
    (gap : ∀ (R : Finset ℕ) (N : ℕ),
      (∀ p ∈ R, p.Prime ∧ 3<p ∧ p ∉ ({23,137,547}:Finset ℕ)) →
      (∏ p ∈ R,(p+1)) ∣ 2^N*3^3*(∏ p ∈ R,p) →
      (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ R, (((p:ℚ)+1)/p)) →
      (∏ p ∈ R, (((p:ℚ)+1)/p)) < (243/128 : ℚ) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H1 := by
  refine ⟨10004+4*H, ?_⟩
  intro a P ha oa pa _ _ pr hbal
  by_contra! large
  let b := a-2
  have hb : 10000 ≤ b := by dsimp [b]; omega
  have size : 4*H ≤ b := by dsimp [b]; omega
  have ab : a = b+2 := by dsimp [b]; omega
  have odda := Nat.odd_iff.mp oa
  have ob : Odd b := Nat.odd_iff.mpr (by omega)
  have bal : (2^b+1)*(∏ p ∈ P,(p+1)) = 2^(b-7)*243*(∏ p ∈ P,p) := by
    simpa only [b,Nat.sub_sub] using hbal
  have pp := OMA.ShiftedPrime.stripped_odd_prime table hb ob pr bal
  obtain ⟨t,hm,prime,root,res,_,lower⟩ := OMA.ShiftedSeed.large_root (by omega) pp (ab ▸ pa)
    (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) bal
  obtain ⟨_,dvd⟩ := terminal_removal ob (fun p hp => (pr p hp).1) prime
    ((pr t hm).2.1) root res bal
  have expE : b < 2^b := Nat.lt_two_pow_self
  obtain ⟨lo,hi⟩ := OMA.ShiftedWeight.interval_after_erasing (by omega : 7 ≤ b)
    (fun p hp => (pr p hp).1.pos) hm (show 1 ≤ 2*H by omega)
    (by omega) (by omega) bal
  apply gap (P.erase t) (b-7) (fun p hp => pr p (Finset.mem_of_mem_erase hp)) dvd _ hi
  refine le_trans ?_ lo
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp : 0 < (H:ℚ) := by exact_mod_cast hH
  have one : 1 ≤ (H:ℚ) := by exact_mod_cast hH
  push_cast
  have hden : 1/(2*(H:ℚ)) ≤ 1/(H+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have exact_ratio : (H:ℚ)/(H+1) = 1-1/(H+1) := by field_simp; ring
  linarith

end OMA.ShiftedCofactor

/- The merged Search243 prefix language with its two-special-root pruning leaf disabled. -/

open Finset

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N).log2 (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ (2*N).log2 := (Nat.le_log2 (by omega)).mpr hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547

  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

end Search243


namespace Search243
open Finset
theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _


end Search243

/- A uniform upper bound for the unseen factors, adapted from the merged Search243 proof of the seven-three component step. -/

open Finset

namespace OMA.ShiftTreeTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end OMA.ShiftTreeTail

namespace OMA.ShiftTreeTail

/-- A unit-cost ordinary label in the global ledger can appear in at most one
successor; if it appears, it belongs to the finite support. -/
theorem ordinary_label {Q : Finset ℕ} {r : ℕ} (pr : r.Prime)
    (ledger : (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0) :
    (∀ p ∈ Q, r ∣ p+1 → r ∈ Q) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q := by
  classical
  have positive {p : ℕ} (dv : r ∣ p+1) : 1 ≤ (p+1).factorization r :=
    pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  constructor
  · intro p hp dv
    by_contra miss
    rw [if_neg miss] at ledger
    have lower := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization r)
      (fun _ _ => Nat.zero_le _) hp
    have := positive dv
    omega
  · intro p hp q hq dp dq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ Q :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => (s+1).factorization r)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at pair
    have lp := positive dp
    have lq := positive dq
    split at ledger <;> omega

/-- Bound the full abundance from a processed set X. The open ordinary labels O
may overapproximate the labels of X not used by any successor in X.
The global ternary cost is bounded by K and the processed cost is deducted. -/
theorem prefix_bound {Q X O : Finset ℕ} {N K : ℕ} (hN : 4 ≤ N)
    (pr : ∀ p ∈ Q, p.Prime) (sub : X ⊆ Q) (floor : ∀ p ∈ Q \ X, N ≤ p)
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ K)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (unused : ∀ r ∈ X, (∀ p ∈ X, ¬r ∣ p+1) → r ∈ O) :
    (∏ p ∈ Q, (1 + 1/(p:ℚ))) ≤ (∏ p ∈ X, (1 + 1/(p:ℚ))) *
      ((((N:ℚ)+1)/((N:ℚ)-1))^(O.card + (K - ∑ p ∈ X, (p+1).factorization 3)) *
        (((N:ℚ)+1)/((N:ℚ)-3))) := by
  classical
  have budget : (∑ p ∈ Q \ X, (p+1).factorization 3) ≤ K - ∑ p ∈ X, (p+1).factorization 3 := by
    have split := Finset.sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub
    omega
  have cap := bound (Q \ X) O N _ hN (fun p hp => pr p (Finset.mem_sdiff.mp hp).1) floor budget
  have tail := cap (by
    intro c pc lo p hp dp
    obtain ⟨pq,px⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨inside,unique⟩ := ordinary_label pc (ledger c pc lo)
    constructor
    · by_cases inX : c ∈ X
      · right
        apply unused c inX
        intro s sx ds
        exact px ((unique s (sub sx) p pq ds dp) ▸ sx)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨inside p pq dp, inX⟩)
    · intro s hs ds
      exact unique s (Finset.mem_sdiff.mp hs).1 p pq ds dp)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1/(p:ℚ)) sub, mul_comm (∏ _ ∈ Q \ X, _)]
  exact mul_le_mul_of_nonneg_left tail (Finset.prod_nonneg fun _ _ => by positivity)

end OMA.ShiftTreeTail

namespace OMA.TailGap

/-- A necessary integer inequality for the prefix numerator A and denominator B. -/
theorem integer_tail {A B H N c : ℕ} {total : ℚ}
    (hB : 0 < B) (hH : 1 < H) (hN : 4 ≤ N)
    (lower : (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) ≤ total)
    (upper : total ≤ (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c *
      (((N : ℚ) + 1) / (N - 3))) :
    243 * (H-1) * B * (N-1)^c * (N-3) ≤ 128 * H * A * (N+1)^(c+1) := by
  have Hpos : 0 < (H : ℚ) := by exact_mod_cast (show 0 < H by omega)
  have Bpos : 0 < (B : ℚ) := by exact_mod_cast hB
  have Ng : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have N1pos : 0 < (N : ℚ) - 1 := by linarith
  have N3pos : 0 < (N : ℚ) - 3 := by linarith
  have low :
      (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) = 243 * (H - 1 : ℚ) / (128 * H) := by
    field_simp
  have high :
      (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c * (((N : ℚ) + 1) / (N - 3)) =
      ((A : ℚ) * (N + 1 : ℚ) ^ (c+1)) / ((B : ℚ) * (N - 1 : ℚ)^c * (N - 3 : ℚ)) := by
    simp only [div_pow, div_mul_div_comm, pow_succ, mul_assoc]
  have bound := lower.trans upper
  rw [low, high] at bound
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have Q : 243 * (H - 1 : ℚ) * B * (N - 1 : ℚ)^c * (N - 3 : ℚ) ≤
      128 * H * (A : ℚ) * (N+1 : ℚ)^(c+1) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using cross
  have H1 : 1 ≤ H := by omega
  have N1 : 1 ≤ N := by omega
  have N3 : 3 ≤ N := by omega
  exact_mod_cast Q

/-- A prefix of weight A/B cannot already reach the strict upper bound. -/
theorem integer_prefix {A B : ℕ} {total : ℚ} (hB : 0 < B)
    (weight_le : (A : ℚ) / B ≤ total) (upper : total < 243 / 128) :
    128 * A < 243 * B := by
  have pos : 0 < (B : ℚ) := by exact_mod_cast hB
  have cross := (div_lt_div_iff₀ pos (by norm_num : (0 : ℚ) < 128)).mp (weight_le.trans_lt upper)
  exact_mod_cast (show 128 * (A : ℚ) < 243 * B by linarith)

end OMA.TailGap

/- Search semantics for the residual ordinary-prime and ternary budgets. -/
namespace Search243
open Finset

/-- The clipped cost in the search equals the true ternary valuation on a
prefix because the entire residual support has at most three factors of 3. -/
theorem prefix_cost_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 3 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  norm_num at d1 d2 d3
  unfold cost
  split_ifs <;> omega

theorem prefix_budget_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ budget X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [budget, prefix_cost_sum hn hX ternary]
  omega

theorem ledger_avail {X : List ℕ} {c : ℕ} (cx : c ∈ X.toFinset)
    (unused : ∀ r ∈ X.toFinset, ¬ c ∣ r+1) : c ∈ (avail X).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_toFinset.mp cx, List.all_eq_true.mpr ?_⟩
  intro r hr
  exact bne_iff_ne.mpr fun h => unused r (List.mem_toFinset.mpr hr) (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem ledger_frontier_child {Q : Finset ℕ} {X : List ℕ} (hX : X.toFinset ⊆ Q)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ p ∈ Q, (p+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨closed, one⟩ := OMA.ShiftTreeTail.ordinary_label hc (ledger c hc hc5)
  have cq := closed p hpQ hd
  have unique (r : ℕ) (hr : r ∈ Q) (dv : c ∣ r+1) : r = p := one r hr p hpQ dv hd
  refine ⟨?_,fun r hr dv => unique r (mem_sdiff.mp hr).1 dv⟩
  by_cases cx : c ∈ X.toFinset
  · exact Or.inr (ledger_avail cx fun r hr dv => hpX (unique r (hX hr) dv ▸ hr))
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem ledger_shape_factors {N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => hl.not_gt ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := ledger_frontier_child hX ledger hc hc5 pn hd
  have nc : c < N := by
    have hodd := (pr p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · obtain ⟨cq,miss⟩ := mem_sdiff.mp outside
      exact False.elim (miss (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := ledger c hc hc5
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c :=
    Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  have cap : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by split at hbal <;> omega
  exact ⟨ch, le_antisymm (hs.trans cap) hv⟩

theorem ledger_scan {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0) :
    ∀ X N, 4≤N → Prefix Q X N → ∀ p∈Q, N≤p → p<2*N-1 → p ∈ raw N (budget X) (avail X) := by
  intro X N hN pref p hp hl hu
  have sub : X.toFinset ⊆ Q := fun q hq => ((pref.2 q).mp (List.mem_toFinset.mp hq)).1
  apply shape (pr p hp) hl hN hu
  · apply le_trans _ (prefix_budget_le pref.1 sub ternary)
    apply Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
    exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hh)).2⟩
  · exact ledger_shape_factors pr pref.2 ledger hp hl hu hN

end Search243

/- Soundness hypotheses for the residual 243/128 search after erasing one large terminal. -/

namespace Search243
open Finset

private theorem weight_form (X : Finset ℕ) (pos : ∀ p ∈ X, 0 < p) :
    (∏ p ∈ X, (1 + 1/(p:ℚ))) = ∏ p ∈ X, (((p:ℚ)+1)/p) := by
  apply prod_congr rfl
  intro p hp
  have hp' : (0:ℚ) < p := by exact_mod_cast pos p hp
  field_simp

private theorem prefix_value {X : List ℕ} (nodup : X.Nodup)
    (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  rw [weight_form _ pos, Finset.prod_div_distrib]
  have numerator : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ nodup
  have denominator : (∏ p ∈ X.toFinset, p) = X.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) nodup
  have numQ := congrArg (Nat.cast : ℕ → ℚ) numerator
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at numQ
  have denQ := congrArg (Nat.cast : ℕ → ℚ) denominator
  simp only [Nat.cast_prod] at denQ
  rw [numQ, denQ]

/-- The checker requires only an ordinary-label ledger, at most three ternary
charges, the allowed-prime restrictions and a two-sided abundance interval. -/
theorem residual_rules {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < 243/128) : Rules Q := by
  classical
  have prime (p) (hp : p ∈ Q) := (allowed p hp).1
  have locus {X N} (pref : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have full := weight_form Q (fun p hp => (prime p hp).pos)
  have dpos {X N} (pref : Prefix Q X N) : 0 < X.prod := by
    apply List.prod_pos
    intro p hp
    exact (prime _ ((pref.2 p).mp hp).1).pos
  refine ⟨?_,prime,?_,?_,?_,ledger_scan prime ternary ledger⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro p
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hp
    have lo := (allowed p hp).2.1
    have ne : p ≠ 4 := fun e => by subst p; exact (by decide : ¬Nat.Prime 4) (prime _ hp)
    omega
  · intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using (allowed p hp).2.2
  · intro X N pref
    apply OMA.TailGap.integer_prefix (dpos pref) _ upper
    rw [← full, ← prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos)]
    exact Finset.prod_le_prod_of_subset_of_one_le (locus pref)
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  · intro X N n4 pref
    have lo : ∀ p ∈ Q \ X.toFinset, N ≤ p := by
      intro p hp
      obtain ⟨pq,px⟩ := mem_sdiff.mp hp
      by_contra! lt
      exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
    have cap := OMA.ShiftTreeTail.prefix_bound (O := (avail X).toFinset)
      n4 prime (locus pref) lo ternary ledger (fun _ cx free => ledger_avail cx free)
    rw [full, prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos),
      List.toFinset_card_of_nodup (avail_nodup pref.1), ← prefix_cost_sum pref.1 (locus pref) ternary] at cap
    have lo' : (243/128 : ℚ) * (1-1/((2^64+1 : ℕ):ℚ)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p) := by
      norm_num at lower ⊢
      exact lower
    have cross := OMA.TailGap.integer_tail (A := num X) (B := X.prod) (H := 2^64+1)
      (c := (avail X).length+budget X) (dpos pref) (by decide) n4 lo'
      (by simpa only [budget, mul_assoc] using cap)
    exact fun h => (Nat.not_lt_of_ge (by simpa using cross)) h

end Search243

namespace CombinedPrimeScreen

private def bank0 (i : ℕ) : ℕ :=
  if i < 63 then
    if i < 31 then
     if i < 15 then
      if i < 7 then
       if i < 3 then
        if i < 1 then
         1806296895999313
        else
         if i < 2 then
          1279742288295208047668814967342360593697587582446365923297180408515120465159158190793511033216868075616191523
         else
          21500475796516356094144048994162636901576425593027962419251664910458137928528714373535675621035691403850640491484053
       else
        if i < 5 then
         if i < 4 then
          78473314303016191070738556066913061000080924637419059277722348887892482476789756810967463890149193060499759517965683501
         else
          77057679809823938558553008842630149651618884674274761273458872244701256300479217382148414427875694659290194076726721
        else
         if i < 6 then
          12883634762044334403979841710981272992328683283574305666128621557969173811785509521357200562446447918869447113245273085283445600871515567249
         else
          143825952857394619260985238586303676785126177545418461494868872827126162311767168860581406168339200687027977
      else
       if i < 11 then
        if i < 9 then
         if i < 8 then
          122642342429789677170447870108059668784621486494403900598145103295376849725885628133784614079846054644709153648655281739976103437129023263571065
         else
          8591925544588709058989942809693110084122576581901300838206821792755857694006010979864849789705603509441
        else
         if i < 10 then
          200097230746172639134613548031667338835690382535667246780719479183641689
         else
          25063503415466212221238811106009079459341439758910412885988547498408421398435658973387
       else
        if i < 13 then
         if i < 12 then
          445385534325979394616130049750781183439831375646102717757262500884032878120961347373685579698999090029941779
         else
          1110272510908085295394324638210106626888569196760565022162447486273459066845395888963
        else
         if i < 14 then
          24736165850559253732243485453174812119119821334810505663589356407749250938281810954921037431
         else
          3093010148120972117287953930274437525480066237325486792083312647290726130730896514235320204251235000035031
     else
      if i < 23 then
       if i < 19 then
        if i < 17 then
         if i < 16 then
          530954596522566354537161342972382594744424415685985128251569033696653582079947673584353561525016789778969154645841635517
         else
          15209825424280592262797068169806158519749831555749499971011363903868566371447363097842296033407872047
        else
         if i < 18 then
          34701192169036161293704657420432694093383444592543318346081291039717352298994868896571180349454079113072069767999
         else
          1546135098341836576578154671601937896173323455608472407239441054275507240194246789759013564345582990767771235
       else
        if i < 21 then
         if i < 20 then
          31695104220158903664221711832187122104185125181413145173198142735380342917359217753903289421
         else
          318178041299106801376057515778628164313526929660582591911799522622210504653216148811950806508053
        else
         if i < 22 then
          4543781942970861274545690772480131093830560014791070850792631614001513698320554040652604061028355858601020060378641261411113759
         else
          8351502286880856851364575123302411725612793125678486992417388471370995972310555332161962212743219025786779
      else
       if i < 27 then
        if i < 25 then
         if i < 24 then
          16161092400006022957665233920948212320216575930502227782144579761862101903874703066348943794337659763188623163
         else
          650582070697222108676930334058244407638929866467448655021157759259237381399146986210055298290943347451914996065823145890876384191
        else
         if i < 26 then
          2883916739064393555628276374404375358832520474197626976334098796761595169643221953543918358997
         else
          4198786677029197831141109839708951404644425065473905159842165755345972907107506011673050875754061152490972499
       else
        if i < 29 then
         if i < 28 then
          43263335080916541741766730890942073616001581909550653290329527890167898368091728791804950878135419193638739357347089
         else
          28892667151382496892862738840511470738468882951229713356757226515
        else
         if i < 30 then
          4205132862550628417901862752652093052841083500016076541821845773510130448347492713562878002179752000005788129379519081273546203656993604943405
         else
          57067607037561086582173385531084306326253098625006414349551045798440727359602086471227444535053004406903493722205
    else
     if i < 47 then
      if i < 39 then
       if i < 35 then
        if i < 33 then
         if i < 32 then
          5607524792214777416789563039895274247561535186115815021573210331677790050900115097949455760292490217159205885
         else
          224823802999544397315833722652037007181551172444306985082156996270466303327497995740920444499764075308667
        else
         if i < 34 then
          31620511821275180711230873521880454421587738551858473677657364436719880505609447706768694065105087530606727
         else
          3511332312289499062348159292305345654095028851919510500652695236824419086093713784685201624002144934892070019
       else
        if i < 37 then
         if i < 36 then
          124270412454439845582515251813736711754344223265677749250092313976280494974097493650311680157865054508055
         else
          936950064161816044648371198973602620098883405349027653718615445032043699190567876875081552160089907932291591
        else
         if i < 38 then
          89305787820536385020924601536266642374864962491507142124766218756099129787051207697
         else
          7937786077567128843491363756865162074402139106601030403445251490326274597214414998882240316481838361644093274587707
      else
       if i < 43 then
        if i < 41 then
         if i < 40 then
          519396197595915545677276083341397466427447660596242718893984999802811680389448375568219221207426451811321
         else
          53984554799326811032199415719055031908818113054576364884315197941109717859861042121112982783687648182639009686950899
        else
         if i < 42 then
          15050274804799677636531215190077617466228215377693525974028167673201045953941
         else
          7110892095920561177322514492658819988901448208171561933773659922683182811109917226447565683236872661820907556190901349
       else
        if i < 45 then
         if i < 44 then
          10093601316376221920555691659995239116952770031223916277378255306839685694906106998306961108393209311503493893212917693350588404447709084155
         else
          670266564758163498754340016948474909614194712234105127441526185708699502168044680078564276755
        else
         if i < 46 then
          362001159504595824234258107330374830081427845960431191011452890174562411696659587895830468328783007
         else
          15879704949112542038854257627548278301387473592068378584961170679226611600519116268831759153616080964169623953310828897491204972029332117
     else
      if i < 55 then
       if i < 51 then
        if i < 49 then
         if i < 48 then
          515280301828384823525767127813845640706750359903833595131389295080495303936784066953124621250583
         else
          5206717104543598554835114996433030240051272093636303704844927632228157498046111265937258096974610777643367835287
        else
         if i < 50 then
          474139123515719613268479733066458197812428357607634153840481552108393536792270166528205423
         else
          21790485931471254781539363949175033196691429092797247430875785727156767605277808068761020465961799854615690602339564739018795545698293
       else
        if i < 53 then
         if i < 52 then
          76972502409328546779312720740334301169874735391272005286801248140309214713293
         else
          682250146539117380749762134603934527160283594489283689876733680368146534652705654476791660801560077316223361683300014296722994433
        else
         if i < 54 then
          2646009257292354710163658836177724880681203663572446249997603457993506577228105944673342766728590045580957903498603436270852917
         else
          441826302236296876061093836980819451154118045431281762503481325555513794420676410233046853921584930859
      else
       if i < 59 then
        if i < 57 then
         if i < 56 then
          1005935474335820185088573662315324963486113142550848013369194219722193741233177312766211225516022170054655428271840777580409829024128940732495
         else
          461907566202295208759102022345902043733066364254547675932620882693430237966153978530649421500847
        else
         if i < 58 then
          15928691155588257165323830916159379103753376228190730918738394527465509085154249018889171987
         else
          116917644347783532396731065340768841431786489406206970887513607141613237656017717913967831321712875179395602143171977166293676566905
       else
        if i < 61 then
         if i < 60 then
          13682479794962375848422909137947709128788223059530003715451649874707153171219917633544769014759443761398164740088400623436410812467217
         else
          690434383922573882057773813890916100576037930971643762555312665532406364688156081708662435592039
        else
         if i < 62 then
          5364239865470818373237473388925978846233902184323185587556632491441981551922991993752891676019219227414281509094320803095043072658876445638223
         else
          2188371871172282718272744677940875282477547029303240239565404817981976305180853065023617966600896907370077202563328613178661012262394417721268439
   else
    if i < 95 then
     if i < 79 then
      if i < 71 then
       if i < 67 then
        if i < 65 then
         if i < 64 then
          1925001928590870492397207989437043812925178280763883825475721513261783064719418662023648297825099306485899
         else
          6780961829342479821127001960589719800020629339134041346642478402473764724993257996762719011558173232638478367810410302226527175395877
        else
         if i < 66 then
          1049327726234793018061707391825225020652060647148777489011147994346140348970686679340265
         else
          20089352213062256773232897222522155647692663410059284031370655646316859013474196574247286341847389743
       else
        if i < 69 then
         if i < 68 then
          54460077381568275979580993182872587945676472580524501700737127103856153423245033073259552882273996600398742302404189551
         else
          646026622713120756239592038063912580678594658878090009176929568105120939137443567825022241394282719390037186347
        else
         if i < 70 then
          9437047202172746272527849409991474915555361173898513675343858510148196984328965
         else
          9969609497718731045113591066354156030165334424191873827958442992161435140334933925962545782394261909367711495011058530072236075019390499831
      else
       if i < 75 then
        if i < 73 then
         if i < 72 then
          75463461270087424423223199462644479522280484032594950147216926441712892216649241353006007755161521884438013139619013
         else
          366734847983641822570733216465459738059299010567981572888404959896196151115321771726336862388804057197921
        else
         if i < 74 then
          6624761586560834345895921729140109982901764953779391735625229748832226093701278124478510346558704519079518139
         else
          4929701258968649713711047716507958282319856181131305927909557095435948504225541714485911864661406417283627470496863495035
       else
        if i < 77 then
         if i < 76 then
          3080369731977835212902061869733237798274915443624497793251980165875468976053256245523
         else
          573234217206112684193127261087393820105149963715578624056722242361890741763722711828605918497685966128207
        else
         if i < 78 then
          39412892888128529760447547627402478416577900765709669711680215878481064244648207553253223367737
         else
          626008171110522637901861820510701209037334731759885787019597017004089299990764274722766862223993802292047935179320222053397197238021674263408757113555
     else
      if i < 87 then
       if i < 83 then
        if i < 81 then
         if i < 80 then
          11694828801415256363290818983117740544572110796435745170186850470411239794611349320295162803
         else
          113881447958928086806109456437903680905810654044617860249616743897889
        else
         if i < 82 then
          865570393778186394363529261559147987150637716115819180721043000900523059874458180827107287380356784256286523
         else
          5465131527267026993628958213533230657750296744536993873209851055554445666719325711024665833
       else
        if i < 85 then
         if i < 84 then
          11009207473394178307143719338986492711629028261576667814173591867045901768506693582995633847390597
         else
          184375785445428957875821243241630157882997033666881242381549098522768552220779188296971454152888173677
        else
         if i < 86 then
          1399391736373915468648093378668042166768646430876456198739945306928111443355554811682088072001701268681010197442136437205
         else
          3111179367612053312215251761084534276960559823738778939754644534480766064592526360327769701824470884925338428615489066161922566097
      else
       if i < 91 then
        if i < 89 then
         if i < 88 then
          13557503843294050983355650175166769989286200012561949066562202755233901652074502951967804783800899252881811973705065230863491175881377060786719173376569721259939727671
         else
          637020210402351459812357552460270981081169887421000043501507097006667562319660859396168704608904986379145158125987832933
        else
         if i < 90 then
          4273233163650314637489329591423225529950123913908844013836318227289254342550253890675177542760612663966279591748079
         else
          60631486155409082357441604476379237921910967425315067372008970541445408503291553485288297688275134929028387840366250091260346819
       else
        if i < 93 then
         if i < 92 then
          1129012727568857908654438151458211671088145339579818234655419644532122377371975442766442716550806105878879544791
         else
          69433595261895246742419087820655580204958025659621601222772204713549304593501132691136256674300505
        else
         if i < 94 then
          35831032436822856308224553247432362500281487851633216986520112137013570704794366701753880319911124624567
         else
          4519207155169988247617053324072143256680936745945561667075243321787698656090566889183778576023574026083589072637560041996704528778958296640559713002446909333569395970041
    else
     if i < 111 then
      if i < 103 then
       if i < 99 then
        if i < 97 then
         if i < 96 then
          1074256707301128633544261910768292073837119080862744703537322075077103333054619559869940652605024344588599858361447530251629685
         else
          419920956006642321786365878390860939359063745184737452315259476475742240310381167133515014777982185984276541562087353771651
        else
         if i < 98 then
          1056995469547577382917639698182770408225015502196275575652537581658744242854968219060512963
         else
          19617698248150904853489411737832892727491766457568841764330758812262294352984882274448715348662090314822808272322538229928136971
       else
        if i < 101 then
         if i < 100 then
          4337752619608759224868542035497266524140150045833844316443037935102750958175327367032062226993651204224655993513287
         else
          199835515027267178899517107621278079379203672389652466391374349384525855134625957237943296091018764407269297
        else
         if i < 102 then
          122191735084644437058861357431456194473560471348836217422273224194776919552516620798828210152864574861262258647491
         else
          35548505456644788912078334810373758068042799762984198234795564857577456349773673642071294169156233300257683363680641493452624639332914388725191741879492053787855481
      else
       if i < 107 then
        if i < 105 then
         if i < 104 then
          341418377911979760933967870510350398660032829966909966994050550031024824361
         else
          80751656452571834327772227195419350222580982126857219925160943050115139168115562604183841499116922541568963
        else
         if i < 106 then
          2065423361856663741231213457571773918417098071347209467130544182167374810551073329105222214407619415570881031036878941931
         else
          1356805898577616397258882059743998422682184800919141671439033920063421840702422250940942200085666089842229287971955148580059962045537
       else
        if i < 109 then
         if i < 108 then
          281348327340465860337549690733392401640677089827511917934142806917403186314637759214312543186103778180903192721843132175811499
         else
          16412597146420715524526952486556334960299652709476432984319264521109460236888924221464552244661563984998741776970549162955
        else
         if i < 110 then
          104747278526338509445068766214237993355285679220519055241044863773022936247620024645358473527062806181780168559129657717124357258443959
         else
          5933691803342966083365221425877270819018035570798800056893563133351468213978053372662620513514222669752214125236919846974033622044192681
     else
      if i < 119 then
       if i < 115 then
        if i < 113 then
         if i < 112 then
          21660828886406317149563132773648485930688400259526361381733623860286691679165803
         else
          497453191998026296187362263038053376847650660933235526492249998239637013162731882665506841297615742592326301576857245947942539
        else
         if i < 114 then
          4750067517267832446229392365919220535532435492567609465152844996385641226581689229949
         else
          139663605710463492685218717552671189830055349883662458915408825606213140534312850077398996050774512810109100690053564603932952222805554368897
       else
        if i < 117 then
         if i < 116 then
          6886660769830913059790320324391974108288918667411311757985419426374935704909592066848557235
         else
          4561474376727380065291508363204899491721212249776298444054463231792654722576943008383087302424398979294891
        else
         if i < 118 then
          9385773545671698547860939050146411418979561241994193925087966982311363779001159600529634822622175079951368575770833
         else
          7161649514172099397838295422620206523761311340225438343871327650592738366991789185768010949295001448919243662099992200343543036721511871522420264962460560753221837465409606233903871857024667607863606641
      else
       if i < 123 then
        if i < 121 then
         if i < 120 then
          6126583290187605375770222942787434065154227615989530315097641019970576937009537790858473562231934710979808998864697587059037
         else
          5737731029027838602747457444542961394382881370983032173708490806704021125782359098374848481126297580026354111868710762700214741082631301771999138175763043
        else
         if i < 122 then
          2751519138028988179544781598631178895739557722446898697471908909514537130982037878894248679982752994261358366802043651796965
         else
          6356698803240329183428290543378647738045543111482603153274660501773009939131823185641550526528961081220420503497489910629646025114893571416123637058181730145524557827863829
       else
        if i < 125 then
         if i < 124 then
          19639459631882296117407892361872767600120604327880525018699797682255964615182945843774053659881369856116930971696436591170842280240478564675032344250747354304806187134384101
         else
          357693531200696201679857177444111513932534046994806858065331653610096846446422895026730317675300717769919043114606038676711531262238392822555164604379149431378179497905126906159948620876241552146394516331554998370988573741161596106474839445976734834138124656360560754645780939
        else
         if i < 126 then
          4767735200921196084892911847772473812894063352442085768866731982503998854871675779513249296549391284463420540668617911361839897083813203168407483472805
         else
          17100441489201650041883299730061171945453786642830833363100552150570471225615351073202234524544680628755383520468123127798224051074746852046694394009165801035108544125165489960641374128498558975287435887606846640154037124774540008097113971485858918355607877424971486829818185971312253843267256560569965977293268836313871844180590134148899808735154379577375702985303624032673745371266254918365253803660990750415530017004153369834234729128612584343199723821098618738472660038345318037110256299061014024505737973262901483488637511945333907849042657563437231074337362948618259536642912457160782226979302380401237950573546752205311201293187907940203036112631907632337560504471930729146998670522651799863197596897325960703383756033315459176674722592310130740744150138080146040148304482109989048386137997897714789619702847417501916312499286313346389572824385875035950196823185614630195523839118534689507361023735928399564462195481026555901704914261214393369774543367828112133353655959025815053095685595793067336846385536068472363656723907678875685695151407186812083112164149086898963087521038571765034803217458301203109121444254390759545288414861162711191720818104314081055263721770418141955971585587939424028459015191437593634209523021019374275495

private def bank1 (i : ℕ) : ℕ :=
  if i < 63 then
    if i < 31 then
     if i < 15 then
      if i < 7 then
       if i < 3 then
        if i < 1 then
         1
        else
         if i < 2 then
          1
         else
          1
       else
        if i < 5 then
         if i < 4 then
          1
         else
          1
        else
         if i < 6 then
          1
         else
          1
      else
       if i < 11 then
        if i < 9 then
         if i < 8 then
          83
         else
          1
        else
         if i < 10 then
          1
         else
          1
       else
        if i < 13 then
         if i < 12 then
          1
         else
          1
        else
         if i < 14 then
          1
         else
          1
     else
      if i < 23 then
       if i < 19 then
        if i < 17 then
         if i < 16 then
          1
         else
          173
        else
         if i < 18 then
          1
         else
          1
       else
        if i < 21 then
         if i < 20 then
          1
         else
          1
        else
         if i < 22 then
          67
         else
          1
      else
       if i < 27 then
        if i < 25 then
         if i < 24 then
          1
         else
          1
        else
         if i < 26 then
          1
         else
          1
       else
        if i < 29 then
         if i < 28 then
          1
         else
          1
        else
         if i < 30 then
          1
         else
          1
    else
     if i < 47 then
      if i < 39 then
       if i < 35 then
        if i < 33 then
         if i < 32 then
          1
         else
          1
        else
         if i < 34 then
          1
         else
          1
       else
        if i < 37 then
         if i < 36 then
          73
         else
          1
        else
         if i < 38 then
          1
         else
          1
      else
       if i < 43 then
        if i < 41 then
         if i < 40 then
          216943
         else
          1
        else
         if i < 42 then
          773
         else
          1
       else
        if i < 45 then
         if i < 44 then
          1
         else
          277
        else
         if i < 46 then
          1
         else
          1
     else
      if i < 55 then
       if i < 51 then
        if i < 49 then
         if i < 48 then
          1
         else
          1
        else
         if i < 50 then
          71
         else
          1
       else
        if i < 53 then
         if i < 52 then
          1
         else
          1
        else
         if i < 54 then
          1
         else
          1
      else
       if i < 59 then
        if i < 57 then
         if i < 56 then
          29299
         else
          1
        else
         if i < 58 then
          1
         else
          1
       else
        if i < 61 then
         if i < 60 then
          1
         else
          1
        else
         if i < 62 then
          113
         else
          1
   else
    if i < 95 then
     if i < 79 then
      if i < 71 then
       if i < 67 then
        if i < 65 then
         if i < 64 then
          1291
         else
          1
        else
         if i < 66 then
          1
         else
          1
       else
        if i < 69 then
         if i < 68 then
          1
         else
          1
        else
         if i < 70 then
          1
         else
          1
      else
       if i < 75 then
        if i < 73 then
         if i < 72 then
          17359
         else
          1
        else
         if i < 74 then
          1
         else
          1
       else
        if i < 77 then
         if i < 76 then
          1
         else
          1
        else
         if i < 78 then
          1
         else
          1
     else
      if i < 87 then
       if i < 83 then
        if i < 81 then
         if i < 80 then
          1
         else
          1
        else
         if i < 82 then
          1
         else
          1
       else
        if i < 85 then
         if i < 84 then
          1
         else
          1
        else
         if i < 86 then
          1
         else
          1
      else
       if i < 91 then
        if i < 89 then
         if i < 88 then
          67
         else
          1
        else
         if i < 90 then
          1
         else
          1
       else
        if i < 93 then
         if i < 92 then
          1
         else
          1
        else
         if i < 94 then
          1
         else
          1
    else
     if i < 111 then
      if i < 103 then
       if i < 99 then
        if i < 97 then
         if i < 96 then
          22019
         else
          1
        else
         if i < 98 then
          1
         else
          1
       else
        if i < 101 then
         if i < 100 then
          1
         else
          1
        else
         if i < 102 then
          1
         else
          1
      else
       if i < 107 then
        if i < 105 then
         if i < 104 then
          1
         else
          1
        else
         if i < 106 then
          1
         else
          1
       else
        if i < 109 then
         if i < 108 then
          1
         else
          1
        else
         if i < 110 then
          1
         else
          53
     else
      if i < 119 then
       if i < 115 then
        if i < 113 then
         if i < 112 then
          109
         else
          1
        else
         if i < 114 then
          1
         else
          59
       else
        if i < 117 then
         if i < 116 then
          1
         else
          1
        else
         if i < 118 then
          1
         else
          1
      else
       if i < 123 then
        if i < 121 then
         if i < 120 then
          41273
         else
          1
        else
         if i < 122 then
          1
         else
          1
       else
        if i < 125 then
         if i < 124 then
          1
         else
          83
        else
         if i < 126 then
          1
         else
          398847964969

private def witnessed (p d : ℕ) : Bool := decide (1 < d ∧ d < p ∧ p % d = 0)

private theorem witnessed_false {p : ℕ} (hp : p.Prime) (d : ℕ) : witnessed p d = false := by
  simp only [witnessed, decide_eq_false_iff_not]
  rintro ⟨hd, hu, dv⟩
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero dv) with h | h <;> omega

private def bad (p m : ℕ) : Bool :=
  let g := Nat.gcd p m
  decide (1 < g ∧ g < p)

private theorem bad_false {p : ℕ} (hp : p.Prime) (m : ℕ) : bad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with h | h <;> simp [bad, h]

private def smallBlock (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
     if i < 4 then
      if i < 2 then
       if i < 1 then
        294240295513978742184425713079719238212634892697423839232
       else
        7738470224632942734419630829167352078871647372722581509
      else
       if i < 3 then
        4862772553868067502982641461785008279856846211306516483
       else
        311097793688119071090131293771360587498208573156545790144
     else
      if i < 6 then
       if i < 5 then
        1078948696772207990119114320162666612965277912897945612736
       else
        4602368048124015378416612123705949788747168323390428227
      else
       if i < 7 then
        301902745723652529574356841890539081576864562796554354885
       else
        686631709032680880764668634362181486481955370812510057152
    else
     if i < 12 then
      if i < 10 then
       if i < 9 then
        494996077694492443225864273232634244473930821076224094531
       else
        305087462836940692459628443254524932628135047182408249536
      else
       if i < 11 then
        1863592803380879890272822732628713250200541728558995746816
       else
        1279801410868022230366547106341162833008670782345670558147
     else
      if i < 14 then
       if i < 13 then
        294240266284215346754470004726081661558669452116581679296
       else
        519590443366981111278334316397491301839803035558378221895
      else
       if i < 15 then
        691275233870210667810085338584680378636241179877147744067
       else
        294240295513829258957271467881401397132573620057113907423
   else
    if i < 24 then
     if i < 20 then
      if i < 18 then
       if i < 17 then
        7742995034348841756388287095689774025079614091424707397
       else
        5341678074058894752052969002615045056361952704497188867
      else
       if i < 19 then
        294407982822406530477109520435081763426526504487784075456
       else
        79125982780005788727534423479956466635177987271570880
     else
      if i < 22 then
       if i < 21 then
        1672266562637802949753962768697289813436605951683509112835
       else
        302453485578061025793483215903292153057210292195372642501
      else
       if i < 23 then
        19996189678600197972030319556650725881748305459765589056
       else
        495000193283101277813678510932366344556441123158789747011
    else
     if i < 28 then
      if i < 26 then
       if i < 25 then
        294360209439680832974190330751791349903631274027987857629
       else
        16929316201001577484757565626821238582878728899774132672
      else
       if i < 27 then
        1083474366490261806480693080859881556033155029892476960771
       else
        294240267471261713561098450013453666627164092777211625671
     else
      if i < 30 then
       if i < 29 then
        516538921511612846430147808624311353792925251742795051339
       else
        1868231810168647652980690172486532033779479815836045935299
      else
       if i < 31 then
        304967764300131607472839648238855056641412018775865446609
       else
        2263572613746437524553850285827414888653049051178479661061

private def screen (p : ℕ) : Bool :=
  if p < 2048 then witnessed p (((smallBlock (p/64)) >>> (6*((p/2)%32)))%64)
  else bad p 307444891294245705 || bad p (bank0 ((p/1)%127)) || bad p (bank1 ((p/32)%127))

def reject (p : Nat) : Bool := p == 23 || p == 137 || p == 547 || screen p

theorem reject_false {p : Nat} (hp : p.Prime) (h23 : p ≠ 23) (h137 : p ≠ 137)
    (h547 : p ≠ 547) : reject p = false := by
  simp only [reject, beq_eq_false_iff_ne.mpr h23, beq_eq_false_iff_ne.mpr h137,
    beq_eq_false_iff_ne.mpr h547, Bool.false_or, screen]
  split
  · exact witnessed_false hp _
  · simp [bad_false hp]

end CombinedPrimeScreen

/- The checker skips a gap only after inspecting every candidate supplied by the scan rule.
Fuel exhaustion leaves the branch unverified. -/

namespace Search243

def firstAllowed (reject : ℕ → Bool) (N : ℕ) : ℕ → List ℕ → ℕ
  | stop, [] => stop
  | stop, p :: ps =>
    if N ≤ p ∧ p < stop ∧ reject p = false then firstAllowed reject N p ps
    else firstAllowed reject N stop ps

theorem firstAllowed_le_stop (reject : ℕ → Bool) (N stop : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      exact (ih p).trans hp.2.1.le
    · exact ih stop

theorem firstAllowed_bounds (reject : ℕ → Bool) {N stop : ℕ} (h : N ≤ stop)
    (ps : List ℕ) : N ≤ firstAllowed reject N stop ps ∧ firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact ⟨h, le_rfl⟩
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      have b := ih hp.1
      exact ⟨b.1, b.2.trans hp.2.1.le⟩
    · exact ih h

theorem firstAllowed_le {reject : ℕ → Bool} {N stop p : ℕ} {ps : List ℕ}
    (hp : p ∈ ps) (hn : N ≤ p) (hr : reject p = false) : firstAllowed reject N stop ps ≤ p := by
  induction ps generalizing stop with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hq
    · simp only [firstAllowed]
      by_cases lt : p < stop
      · rw [if_pos ⟨hn, lt, hr⟩]
        exact (firstAllowed_bounds reject hn qs).2
      · rw [if_neg (fun e => lt e.2.1)]
        exact (firstAllowed_le_stop reject N stop qs).trans (by omega)
    · simp only [firstAllowed]
      split <;> exact ih hq

def nextAllowed (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (raw N (budget X) (avail X))

theorem prefix_jump {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {N : ℕ} {X : List ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) : Prefix Q X (nextAllowed reject X N) := by
  have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
    (raw N (budget X) (avail X))
  change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2]
  constructor
  · exact fun ⟨hq, hp⟩ => ⟨hq, hp.trans_le b.1⟩
  rintro ⟨hq, hp⟩
  refine ⟨hq, ?_⟩
  by_contra! hn
  have hm := R.scan X N hN h p hq hn (hp.trans_le b.2)
  exact (not_le_of_gt hp) (firstAllowed_le hm hn (hr p hq))

theorem prefix_include {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∈ Q) : Prefix Q (N::X) (N+1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2, h.1⟩, ?_⟩
  intro q
  simp only [List.mem_cons, h.2]
  constructor
  · rintro (rfl | ⟨hq, lt⟩)
    · exact ⟨hn, by omega⟩
    · exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    by_cases he : q=N
    · exact Or.inl he
    · exact Or.inr ⟨hq, by omega⟩

theorem prefix_exclude {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∉ Q) : Prefix Q X (N+1) := by
  refine ⟨h.1, ?_⟩
  intro q
  rw [h.2]
  constructor
  · rintro ⟨hq, lt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    have : q ≠ N := fun e => hn (e ▸ hq)
    exact ⟨hq, by omega⟩

def autoCheck (reject : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, X, N =>
    if 243*X.prod ≤ 128*num X then true else
    if goodUpper X N then true else
    let M := nextAllowed reject X N
    if M=N then autoCheck reject f (N::X) (N+1) && autoCheck reject f X (N+1)
    else autoCheck reject f X M

theorem autoSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ)
    (hN : 4 ≤ N) (h : Prefix Q X N) (v : autoCheck reject fuel X N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [autoCheck] at v
  | succ f ih =>
    simp only [autoCheck] at v
    split at v
    · rename_i hh
      exact (Nat.not_le.mpr (R.excess X N h)) hh
    split at v
    · rename_i hh
      exact R.deficit X N hN h hh
    split at v
    · obtain ⟨ha, hb⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using v)
      by_cases hn : N ∈ Q
      · exact ih (N::X) (N+1) (by omega) (prefix_include h hn) ha
      · exact ih X (N+1) (by omega) (prefix_exclude h hn) hb
    · have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
          (raw N (budget X) (avail X))
      exact ih X _ (hN.trans b.1) (prefix_jump R hr hN h) v

def NoPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) → Prefix Q X N → False

theorem closeAuto {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : autoCheck reject fuel X N = true) : NoPrefix reject X N :=
  fun _ R hr h => autoSound R hr fuel X N hN h checked

theorem closeJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : nextAllowed reject X N = M) (child : NoPrefix reject X M) : NoPrefix reject X N := by
  intro Q R hr h
  apply child Q R hr
  rw [← step]
  exact prefix_jump R hr hN h

theorem closeSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : NoPrefix reject (N::X) (N+1)) (no : NoPrefix reject X (N+1)) : NoPrefix reject X N := by
  intro Q R hr h
  by_cases hn : N ∈ Q
  · exact yes Q R hr (prefix_include h hn)
  · exact no Q R hr (prefix_exclude h hn)

end Search243

/- Evaluate the first doubling above the bound with a quotient and one binary shift. -/

namespace Search243

def fastDouble (N b : ℕ) : ℕ :=
  if N < b then b else b <<< ((N / b).log2 + 1)

theorem firstDouble_fast (N b : ℕ) :
    firstDouble (N+1) (2*N).log2 b = fastDouble N b := by
  by_cases hb : N < b
  · rw [fastDouble, if_pos hb]
    cases (2*N).log2 <;> simp [firstDouble, show N+1 ≤ b by omega]
  rw [fastDouble, if_neg hb, Nat.shiftLeft_eq, Nat.mul_comm b]
  by_cases b0 : b = 0
  · subst b
    have zero (f : ℕ) : firstDouble (N+1) f 0 = 0 := by
      induction f with
      | zero => rfl
      | succ f ih => simpa [firstDouble] using ih
    simp [zero]
  have bp : 0 < b := Nat.pos_of_ne_zero b0
  have bn : b ≤ N := Nat.le_of_not_gt hb
  have n0 : N ≠ 0 := by omega
  have dv : 0 < N / b := Nat.div_pos bn bp
  have bound := Nat.log2_self_le dv.ne'
  have lower : 2^(N/b).log2 * b ≤ N := (Nat.le_div_iff_mul_le bp).mp bound
  have upper : N < 2^((N/b).log2+1)*b := (Nat.div_lt_iff_lt_mul bp).mp Nat.lt_log2_self
  apply firstDouble_eq
  · rw [Nat.log2_two_mul n0]
    exact Nat.add_le_add_right ((Nat.le_log2 n0).mpr (bound.trans (Nat.div_le_self _ _))) 1
  · omega
  · calc
      2 ^ ((N/b).log2 + 1) * b = 2 * (2 ^ (N/b).log2 * b) := by rw [pow_succ]; ac_rfl
      _ < 2 * (N + 1) := by omega

def fastRaw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => (List.range (k+1)).map fun j =>
    fastDouble N (2*(3^j*z)) - 1

theorem raw_eq_fastRaw (N k : ℕ) (O : List ℕ) : raw N k O = fastRaw N k O := by
  simp only [raw, fastRaw, firstDouble_fast]

theorem fastRaw_eq {N : ℕ} (_hN : 4 ≤ N) (k : ℕ) (O : List ℕ) : fastRaw N k O = raw N k O :=
  (raw_eq_fastRaw N k O).symm

end Search243

/- Carry the prefix products, remaining factors and ternary budget through the search.
The correctness proof identifies the carried values with the original scan rules. -/

namespace Search243

structure Cache where
  avail : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ

def cacheFrom (X : List ℕ) : Cache := ⟨avail X, budget X, 128*num X, 243*X.prod⟩

def cacheInsert (s : Cache) (p : ℕ) : Cache :=
  ⟨p :: s.avail.filter (fun q => (p+1)%q != 0), s.budget - cost (p+1),
   (p+1)*s.num, p*s.den⟩

theorem avail_prefix_cons {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    avail (N::X) = N :: (avail X).filter (fun q => (N+1)%q != 0) := by
  have hodd := (R.prime N hn).odd_of_ne_two (by omega)
  have all : X.all (fun p => (p+1)%N != 0) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have ⟨hq,lt⟩ := (h.2 p).mp hp
    have hne : p ≠ N-1 := by
      have pn := R.prime p hq
      by_cases hp2 : p = 2
      · omega
      obtain ⟨u,hu⟩ := pn.odd_of_ne_two hp2
      obtain ⟨v,hv⟩ := hodd
      omega
    rw [Nat.mod_eq_of_lt (show p+1<N by omega)]
    simp
  have one : (N+1)%N = 1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp [avail, List.all_cons, all, one, List.filter_filter]

theorem cacheInsert_eq {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    cacheInsert (cacheFrom X) N = cacheFrom (N::X) := by
  simp only [cacheInsert,cacheFrom,avail_prefix_cons R hN h hn,num,List.map_cons,List.prod_cons,
    budget,List.sum_cons]
  congr 1 <;> first | omega | ac_rfl

def upperTest (s : Cache) (N : ℕ) : Bool :=
  let m := s.avail.length+s.budget
  decide (s.num*(2^64+1)*(N+1)^(m+1) < s.den*2^64*(N-1)^m*(N-3))

set_option maxRecDepth 4000 in
theorem upperTest_eq (X : List ℕ) (N : ℕ) :
    upperTest (cacheFrom X) N = true ↔ goodUpper X N := by
  rw [upperTest, decide_eq_true_eq]
  unfold goodUpper
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_*(N-3) ↔ _
  rw [Nat.mul_right_comm 128, Nat.mul_right_comm 243]
  rfl

def cacheNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (fastRaw N s.budget s.avail)

theorem cacheNext_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheNext reject (cacheFrom X) N = nextAllowed reject X N := by
  simp only [cacheNext, nextAllowed, cacheFrom, raw_eq_fastRaw]

def cacheCheck (reject : ℕ → Bool) : ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | f+1, s, N =>
    if s.den ≤ s.num then true else
    if upperTest s N then true else
    let M := cacheNext reject s N
    if 2*N-1 ≤ M then cacheCheck reject f s M else
    if N<M && upperTest s M then true else
    cacheCheck reject f (cacheInsert s M) (M+1) && cacheCheck reject f s (M+1)

theorem cachedSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N)
    (h : Prefix Q X N) (checked : cacheCheck reject fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [cacheCheck] at checked
  | succ f ih =>
    have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
      (raw N (budget X) (avail X))
    change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
    let M := nextAllowed reject X N
    have hp : Prefix Q X M := prefix_jump R hr hN h
    have hl : 4 ≤ M := hN.trans b.1
    simp only [cacheCheck,cacheNext_eq] at checked
    split at checked
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at checked
    · rename_i hu
      exact R.deficit X N hN h ((upperTest_eq X N).mp hu)
    split at checked
    · exact ih X M hl hp checked
    split at checked
    · rename_i hu
      have t : upperTest (cacheFrom X) M = true := by
        exact (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
      exact R.deficit X M hl hp ((upperTest_eq X M).mp t)
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using checked)
      by_cases hm : M ∈ Q
      · change cacheCheck reject f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeCached {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : cacheCheck reject fuel (cacheFrom X) N = true) : NoPrefix reject X N :=
  fun _ R hr h => cachedSound R hr fuel X N hN h checked

end Search243

/- A common soundness theorem for a fast scanner and a sharper upper-bound test.
The context predicate can express additional information about the surviving support. -/

namespace Search243

def stateCheck (next floor : Cache → ℕ → ℕ) (upper : Cache → ℕ → Bool) :
    ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, N =>
    if s.den ≤ s.num then true else
    let L := floor s N
    if upper s L then true else
    let M := next s L
    if 2*L-1 ≤ M then stateCheck next floor upper fuel s M else
    if L<M && upper s M then true else
    stateCheck next floor upper fuel (cacheInsert s M) (M+1) &&
      stateCheck next floor upper fuel s (M+1)

theorem stateSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {floor : Cache → ℕ → ℕ}
    (hfloor : ∀ X N, Prefix Q X N → N ≤ floor (cacheFrom X) N ∧ Prefix Q X (floor (cacheFrom X) N))
    {upper : Cache → ℕ → Bool}
    (hupper : ∀ X N, 4 ≤ N → Prefix Q X N → upper (cacheFrom X) N = true → False)
    (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N) (h : Prefix Q X N)
    (ok : stateCheck next floor upper fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [stateCheck] at ok
  | succ f ih =>
    let L := floor (cacheFrom X) N
    have ⟨nl, hL⟩ := hfloor X N h
    have l4 : 4 ≤ L := hN.trans nl
    have b := firstAllowed_bounds reject (N := L) (stop := 2*L-1) (by omega)
      (raw L (budget X) (avail X))
    change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
    let M := nextAllowed reject X L
    have hp : Prefix Q X M := prefix_jump R hr l4 hL
    have hl : 4 ≤ M := l4.trans b.1
    simp only [stateCheck,hnxt,cacheNext_eq] at ok
    split at ok
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at ok
    · rename_i hu
      exact hupper X L l4 hL hu
    split at ok
    · exact ih X M hl hp ok
    split at ok
    · rename_i hu
      exact hupper X M hl hp (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using ok)
      by_cases hm : M ∈ Q
      · change stateCheck next floor upper f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeStateCheck {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next (fun _ n => n) upperTest fuel (cacheFrom X) N = true) :
    NoPrefix reject X N := by
  intro Q R hr h
  apply stateSound R hr hnxt (fun _ _ hx => ⟨le_rfl,hx⟩) _ fuel X N hN h ok
  intro xs n hn hx hu
  exact R.deficit xs n hn hx ((upperTest_eq xs n).mp hu)

end Search243

/- Integer comparison for a product of separately bounded height-one chain tails. -/

namespace Search243
open Finset

def tailNumer (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·+1)).prod * (u+1)^k * (m+1)

def tailDenom (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·-1)).prod * (u-1)^k * (m-3)

def floorDeficit (X : List ℕ) (lo : ℕ → ℕ) : Bool :=
  let v := (avail X).map lo
  let u := lo 3
  let m := lo 0
  decide (128*(2^64+1)*num X*tailNumer v u m (budget X) <
    243*2^64*X.prod*tailDenom v u m (budget X))

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

theorem floorDeficit_false {Q : Finset ℕ} {X : List ℕ} {N : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N) (lo : ℕ → ℕ) (lc : ∀ t, 4 ≤ lo t)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤
      (∏ r ∈ (avail X).toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^(budget X) * (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3)) :
    floorDeficit X lo = false := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  rw [tailFraction (avail X) lo _ (avail_nodup pref.1) lc] at tail
  let v := (avail X).map lo
  let A := tailNumer v (lo 3) (lo 0) (budget X)
  let D := tailDenom v (lo 3) (lo 0) (budget X)
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3; have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ((A:ℚ)/D)*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  have lc' : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) = (243*2^64)/(128*(2^64+1)) := by norm_num
  rw [lc',div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have c := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have c' : 243*2^64*X.prod*D ≤ 128*(2^64+1)*num X*A := by
    exact_mod_cast (show 243*2^64*(X.prod:ℚ)*D ≤ 128*(2^64+1)*(num X:ℚ)*A by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using c)
  simpa [floorDeficit,A,D,v] using not_lt.mpr c'

end Search243

/- Distinct open labels supply separate lower bounds on the first prime in each chain. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def ordinary (p : ℕ) := (p+1).primeFactors.filter (fun t => 5 ≤ t)

def top (p : ℕ) : ℕ := if h : (ordinary p).Nonempty then (ordinary p).max' h else 0

theorem top_mem {p : ℕ} (ht : top p ≠ 0) : top p ∈ ordinary p := by
  by_cases h : (ordinary p).Nonempty
  · simpa [top,h] using (Finset.max'_mem (ordinary p) h)
  · simp [top,h] at ht

theorem le_top {p q : ℕ} (hq : q ∈ ordinary p) : q ≤ top p := by
  rw [top, dif_pos ⟨q,hq⟩]
  exact Finset.le_max' _ q hq

def B (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

private theorem one_le_B {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (h0 : 4 ≤ lo 0)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, B p :=
    path_bound top B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq ht => B_step (hQ _ ht).two_le (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, B q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => B_nonneg (hQ q (LQ (AL hq))).pos) (fun q hq => by
          apply B_anti (hlo _ (outside hq))
          simpa [(mem_filter.mp hq).2] using headL (AL hq))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B (hlo _ (outside hq))))
        (fun r hr _ => one_le_B (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, B q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos)
    intro q hq
    apply B_anti h3
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq))
  have mBound : (∏ q ∈ M, B q) ≤ (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply tail_bound _ _ _ rfl h0 (fun q hq => by
      simpa [not_not.mp (mem_filter.mp (MC hq)).2,(mem_filter.mp hq).2] using headL (CL (MC hq)))
    intro p hp q hq hpq
    have ep := pure hp
    have eq := pure hq
    have ex : (p+1).primeFactorsList.length < (q+1).primeFactorsList.length := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ex)
    rw [pow_succ] at e
    omega
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) B]
  change (∏ p ∈ A, B p) * (∏ p ∈ C, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  have ad0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos
  have am0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (MC hq)))).pos
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B h3)) k
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

/- Factor a suffix root without an upper bound on its size. -/

namespace Search243
open Finset

/-- When the largest ordinary factor is in the processed prefix, every ordinary
factor is an available label. Each is used exactly once in this successor. -/
theorem suffix_root_shape {Q : Finset ℕ} {X : List ℕ} {N p : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let n := p+1
    let F := n.primeFactors.filter (fun r => 5 ≤ r)
    F ⊆ (avail X).toFinset ∧ (∀ r ∈ F, n.factorization r = 1) ∧
    0 < n.factorization 2 ∧ n.factorization 3 ≤ budget X ∧
    n = 2^n.factorization 2 * (3^n.factorization 3 * (∏ r ∈ F, r)) := by
  classical
  let n := p+1
  let F := n.primeFactors.filter (fun r => 5 ≤ r)
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp hp
  have members {r : ℕ} (hr : r ∈ F) :
      r ∈ (avail X).toFinset ∧ n.factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have prime := Nat.prime_of_mem_primeFactors rf
    have divides := Nat.dvd_of_mem_primeFactors rf
    have ne : F.Nonempty := ⟨r,hr⟩
    have max_in := (List.mem_filter.mp (List.mem_toFinset.mp (top ne))).1
    have rlt : r < N := (le_max' F r hr).trans_lt (((pref.2 _).mp max_in).2)
    have front := (ledger_frontier_child sub ledger prime r5 hp divides).1
    have available : r ∈ (avail X).toFinset := by
      rcases front with suffix | done
      · obtain ⟨rq,rx⟩ := mem_sdiff.mp suffix
        exact (rx (List.mem_toFinset.mpr ((pref.2 r).mpr ⟨rq,rlt⟩))).elim
      · exact done
    have htotal : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r prime r5).trans (by split <;> omega)
    have upper : n.factorization r ≤ 1 :=
      (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
        (fun _ _ => Nat.zero_le _) pq).trans htotal
    exact ⟨available, le_antisymm upper (prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) divides)⟩
  have pN : N ≤ p := by
    by_contra! lo
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lo⟩))
  have even : 2 ∣ n := by
    obtain ⟨k,hk⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨k+1,by dsimp [n]; omega⟩
  have positive := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have budget_bound : n.factorization 3 ≤ budget X :=
    (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp).trans (prefix_budget_le pref.1 sub ternary)
  refine ⟨fun _ hr => (members hr).1, fun _ hr => (members hr).2, positive, budget_bound, ?_⟩
  have cover : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h3 : c = 3
    · simp [h3]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have c5 : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,c5⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [F]), Finset.prod_insert (by simp [F])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [(members hr).2]

end Search243

/- Lower bounds for the least suffix root having each ordinary, ternary, or Mersenne label. -/

namespace Search243.RootFloor

open Finset

/-- Keep the largest selected factor with each truncated subset product. -/
def tagged (cap : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | r :: rs =>
    let ps := tagged cap rs
    ps ++ ((ps.map fun s => (r * s.1, max r s.2)).filter fun s => s.1 ≤ cap)

theorem tagged_mem {cap : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r) (size : ∏ r ∈ F,r ≤ cap) :
    ((∏ r ∈ F,r), F.sup id) ∈ tagged cap O := by
  classical
  induction O generalizing F with
  | nil =>
    have h : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by simpa using sub r hr
    simp [h, tagged]
  | cons r rs ih =>
    by_cases hr : r ∈ F
    · let G := F.erase r
      have hprod := Finset.mul_prod_erase F (fun t : ℕ => t) hr
      have hsup : max r (G.sup id) = F.sup id := by
        rw [← Finset.insert_erase hr]; simp [G]
      have ss : ∀ t ∈ G, t ∈ rs := fun t ht =>
        (List.mem_cons.mp (sub _ (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
      have sg : ∏ t ∈ G,t ≤ cap := (Nat.le_mul_of_pos_left _ (pos r hr)).trans
        (show r * (∏ t ∈ G,t) ≤ cap from hprod ▸ size)
      have mem := ih G ss (fun t ht => pos t (mem_of_mem_erase ht)) sg
      apply List.mem_append_right
      apply List.mem_filter.mpr ⟨?_, by simpa using size⟩
      exact List.mem_map.mpr ⟨_,mem,Prod.ext hprod hsup⟩
    · apply List.mem_append_left
      apply ih F _ pos size
      intro t ht
      exact (List.mem_cons.mp (sub t ht)).resolve_left (fun e => hr (e ▸ ht))

/-- Examine at most `fuel` successive powers of two in one shape. -/
def series (reject : ℕ → Bool) (N cap : ℕ) : ℕ → ℕ → ℕ
  | 0, s => min cap (max N (s-1))
  | f+1, s =>
    if cap ≤ s-1 then cap else
    if N ≤ s-1 ∧ reject (s-1) = false then s-1 else series reject N cap f (2*s)

theorem series_lo (reject : ℕ → Bool) {N cap : ℕ} (h : N ≤ cap) (fuel s : ℕ) :
    N ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => simp [series,h]
  | succ f ih =>
    simp only [series]
    split
    · exact h
    · split
      · rename_i a; exact a.1
      · exact ih _

theorem series_sound {reject : ℕ → Bool} {N cap p : ℕ} (hp : N ≤ p) (ok : reject p = false)
    (fuel s d : ℕ) (he : p+1 = 2^d*s) : series reject N cap fuel s ≤ p := by
  have hs : s-1 ≤ p := by
    have t := Nat.le_mul_of_pos_left s (by positivity : 0 < 2^d)
    omega
  induction fuel generalizing s d with
  | zero => exact (min_le_right _ _).trans (max_le hp hs)
  | succ f ih =>
    simp only [series]
    split
    · omega
    split
    · exact hs
    · rename_i hn
      cases d with
      | zero => simp only [pow_zero, one_mul] at he; exact (hn (by simpa [←he] using And.intro hp ok)).elim
      | succ d =>
        have e : p+1 = 2^d*(2*s) := by rw [he,pow_succ]; ring
        have big := Nat.le_mul_of_pos_left (2*s) (by positivity : 0 < 2^d)
        exact ih (2*s) d e (by omega)

def baseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  let l := ((N+1)/v).log2
  series reject N cap fuel (2^l*v)

theorem baseFloor_sound {reject : ℕ → Bool} {N cap p a u : ℕ} (fuel : ℕ)
    (hp : N ≤ p) (ok : reject p = false) (ha : 0 < a) (he : p+1 = 2^a*u) :
    baseFloor reject N cap fuel u ≤ p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hu : 0 < 2*u := by
    by_contra! h
    have hu : u=0 := by omega
    simp [hu] at he
  have eq : p+1 = 2^d*(2*u) := by rw [he,pow_succ]; ring
  let l := ((N+1)/(2*u)).log2
  have divle : (N+1)/(2*u) ≤ 2^d := by
    have := Nat.div_le_div_right (c:=2*u) (show N+1 ≤ p+1 by omega)
    simpa [eq,Nat.mul_div_cancel _ hu] using this
  have hh : l ≤ d := by
    by_cases h : (N+1)/(2*u) = 0
    · simp [l,h]
    have hl := (Nat.log2_lt h).mpr (show (N+1)/(2*u) < 2^(d+1) by
      rw [pow_succ]
      have p2 : 0<2^d := by positivity
      omega)
    change ((N+1)/(2*u)).log2 ≤ d
    omega
  apply series_sound hp ok fuel _ (d-l)
  change p+1 = 2^(d-l)*(2^l*(2*u))
  calc p+1 = 2^d*(2*u) := eq
       _ = 2^(d-l)*(2^l*(2*u)) := by
         have e : (2:ℕ)^d = 2^(d-l)*2^l := by rw [← pow_add, Nat.sub_add_cancel hh]
         exact (congrArg (· * (2*u)) e).trans (mul_assoc ..)

def label (t j : ℕ) : ℕ := if t=0 ∧ j≠0 then 3 else t

/-- Each row gives a valid lower bound for its own shape, classified by its largest ordinary label. -/
def table (reject : ℕ → Bool) (N cap fuel : ℕ) (O : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (tagged cap O).flatMap fun zu => (List.range (k+1)).map fun j =>
    (label zu.2 j, baseFloor reject N cap fuel (3^j*zu.1))

def lookup (cap tag : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => cap
  | s :: ss => if s.1 = tag then min s.2 (lookup cap tag ss) else lookup cap tag ss

theorem lookup_le_cap (cap tag : ℕ) (rows : List (ℕ × ℕ)) : lookup cap tag rows ≤ cap := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [lookup]; split <;> [exact (min_le_right _ _).trans ih; exact ih]

theorem lookup_le_of_mem {cap tag b : ℕ} {rows : List (ℕ × ℕ)} (h : (tag,b) ∈ rows) : lookup cap tag rows ≤ b := by
  induction rows with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with h|h
    · subst s; simp [lookup]
    · simp only [lookup]; split <;> [exact (min_le_right _ _).trans (ih h); exact ih h]

theorem root_floor {reject : ℕ → Bool} {N cap fuel p a j k : ℕ} {O : List ℕ} (F : Finset ℕ)
    (hp : N ≤ p) (ok : reject p = false) (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r)
    (ha : 0 < a) (hj : j ≤ k) (he : p+1 = 2^a*(3^j*(∏ r ∈ F,r))) :
    lookup cap (label (F.sup id) j) (table reject N cap fuel O k) ≤ p := by
  by_cases hcap : cap ≤ p
  · exact (lookup_le_cap ..).trans hcap
  have size : ∏ r ∈ F,r ≤ cap := by
    have h : (∏ r ∈ F,r) ≤ 2^a*(3^j*(∏ r ∈ F,r)) :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0<3^j)).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
    omega
  have hm : (label (F.sup id) j, baseFloor reject N cap fuel (3^j*(∏ r ∈ F,r))) ∈
      table reject N cap fuel O k := by
    unfold table
    apply List.mem_flatMap.mpr
    refine ⟨_,tagged_mem O F sub pos size, ?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (show j < k+1 by omega), rfl⟩
  exact (lookup_le_of_mem hm).trans (baseFloor_sound fuel hp ok ha he)

theorem floor_lo {reject : ℕ → Bool} {N cap fuel k tag : ℕ} (O : List ℕ) (hc : N ≤ cap) :
    N ≤ lookup cap tag (table reject N cap fuel O k) := by
  have all : ∀ r ∈ table reject N cap fuel O k, N ≤ r.2 := by
    intro r hr
    obtain ⟨zu,_,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact series_lo _ hc _ _
  generalize table reject N cap fuel O k = rows at *
  induction rows with
  | nil => exact hc
  | cons r rs ih =>
    have it := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
    simp only [lookup]; split <;> [exact le_min (all r List.mem_cons_self) it; exact it]

theorem label_eq {F : Finset ℕ} (pos : ∀ r ∈ F, 0 < r) (j : ℕ) :
    label (F.sup id) j = if h : F.Nonempty then F.max' h else if j=0 then 0 else 3 := by
  classical
  by_cases h : F.Nonempty
  · have he : F.sup id = F.max' h := (Finset.sup'_eq_sup h id).symm
    have hn : F.max' h ≠ 0 := (pos _ (F.max'_mem h)).ne'
    simp [h,he,hn,label]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    by_cases hj : j=0 <;> simp [he,hj,label]

/-- The complete certificate interface for a suffix root whose largest ordinary factor is available. -/
theorem suffix_floor {Q : Finset ℕ} {X : List ℕ} {N cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset) (ok : reject p = false)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
    let t := if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3
    lookup cap t (table reject N cap fuel (avail X) (budget X)) ≤ p := by
  classical
  let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
  have pos : ∀ r ∈ F, 0 < r := fun r hr => Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have hpN : N ≤ p := by
    by_contra! lt
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    exact px (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨pq,lt⟩))
  obtain ⟨sub,_,ha,hj,he⟩ := suffix_root_shape pr n4 pref hp ternary ledger top
  change lookup cap (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3)
    (table reject N cap fuel (avail X) (budget X)) ≤ p
  rw [←label_eq pos]
  exact root_floor F hpN ok (fun r hr => List.mem_toFinset.mp (sub hr)) pos ha hj he

end Search243.RootFloor

/- A decidable heterogeneous deficit rule for the residual prime ledger. -/

namespace Search243
open Finset OMA.HeteroTail

def heteroUpper (reject : ℕ → Bool) (N cap fuel : ℕ) (X : List ℕ) : Bool :=
  let rows := RootFloor.table reject N cap fuel (avail X) (budget X)
  floorDeficit X (fun t => RootFloor.lookup cap t rows)

theorem heteroDeficit {Q : Finset ℕ} {reject : ℕ → Bool} {N cap fuel : ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (ok : ∀ p ∈ Q, reject p = false) (n4 : 4 ≤ N) (capLe : N ≤ cap) (pref : Prefix Q X N) :
    heteroUpper reject N cap fuel X = false := by
  classical
  let lo t := RootFloor.lookup cap t (RootFloor.table reject N cap fuel (avail X) (budget X))
  have lc t : 4 ≤ lo t := n4.trans (RootFloor.floor_lo (avail X) capLe)
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have ge {p : ℕ} (hp : p ∈ Q \ X.toFinset) : N ≤ p := by
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    by_contra! h
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,h⟩))
  apply floorDeficit_false pr pref lo lc lower
  apply OMA.HeteroTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) lo n4
    (fun r _ => (by omega : 2 ≤ 4).trans (lc r)) ((by omega : 2 ≤ 4).trans (lc 3)) (lc 0)
    (fun _ hp => pr _ (mem_sdiff.mp hp).1) (fun _ hp => ge hp) (prefix_budget_le pref.1 sub ternary)
    (fun _ pc lc _ hp dv => ledger_frontier_child sub ledger pc lc hp dv)
  intro p hp htop
  let F := ordinary p
  have ha : ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset := by
    intro ne
    have ht : top p = F.max' ne := by simp [top,F,ne]
    obtain ⟨inF,lt⟩ := Finset.mem_filter.mp (Finset.max'_mem F ne)
    have c := (ledger_frontier_child sub ledger (Nat.prime_of_mem_primeFactors inF) lt hp
      (Nat.dvd_of_mem_primeFactors inF)).1
    exact c.resolve_left (ht ▸ htop)
  have floor := RootFloor.suffix_floor (cap:=cap) (fuel:=fuel) pr n4 pref hp
    (ok _ (mem_sdiff.mp hp).1) ternary ledger ha
  change lo (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3) ≤ p at floor
  by_cases ne : F.Nonempty
  · have ht : top p = F.max' ne := by simp [top,F,ne]
    have nz : F.max' ne ≠ 0 := by
      have hl : 5 ≤ F.max' ne := (mem_filter.mp (Finset.max'_mem F ne)).2
      omega
    simpa [ne,ht,nz] using floor
  · have ht : top p = 0 := by simp [top,F,ne]
    by_cases dv : 3 ∣ p+1
    · have pv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,pv.ne'] using floor
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using floor

end Search243

/- A necessary lower bound on every prime beyond a processed Search243 prefix. -/

open Finset

namespace Search243

/-- Any next prime must leave the new prefix below the strict abundance threshold. -/
def metricFloor (X : List ℕ) (N : ℕ) : ℕ :=
  max N (128*num X/(243*X.prod-128*num X)+1)

theorem prefix_metric {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (h : Prefix Q X N) : Prefix Q X (metricFloor X N) := by
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := R.excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := R.excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243

/- Semantic interface for a cached checker using the label-dependent tail estimate. -/

namespace Search243

def cacheMetric (s : Cache) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def cacheHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  let cap := 16*N
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem cacheHetero_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheHetero reject (cacheFrom X) N = heteroUpper reject N (16*N) 6 X := by
  unfold cacheHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def cacheTight (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  upperTest s N || cacheHetero reject s N

def TightPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    (∀ xs n, 4 ≤ n → Prefix Q xs n → heteroUpper reject n (16*n) 6 xs = false) →
    Prefix Q X N → False

theorem tightClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next cacheMetric (cacheTight reject) fuel (cacheFrom X) N = true) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply stateSound R hr hnxt _ _ fuel X N hN h ok
  · intro xs n hx
    exact ⟨Nat.le_max_left .., prefix_metric R hx⟩
  · intro xs n hn hx hu
    have hh := ht xs n hn hx
    have hcoarse : upperTest (cacheFrom xs) n = false := by
      by_contra! hne
      exact R.deficit xs n hn hx ((upperTest_eq xs n).mp (by simpa using hne))
    simp [cacheTight,hcoarse,cacheHetero_eq,hh] at hu

theorem tightJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : TightPrefix reject X M) : TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem tightSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : TightPrefix reject (N::X) (N+1)) (no : TightPrefix reject X (N+1)) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem tightMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : TightPrefix reject X M) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

/- A certificate may use a different cutoff for the label floors at each leaf. -/

namespace Search243

def flexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem flexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (X : List ℕ) (N : ℕ) :
    flexHetero reject cap (cacheFrom X) N = heteroUpper reject N cap 6 X := by
  unfold flexHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def FlexibleOracle (Q : Finset ℕ) (reject : ℕ → Bool) : Prop :=
  ∀ xs n cap, 4 ≤ n → n ≤ cap → Prefix Q xs n → heteroUpper reject n cap 6 xs = false

def FlexiblePrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    FlexibleOracle Q reject → Prefix Q X N → False

theorem flexHetero_false {Q : Finset ℕ} {reject : ℕ → Bool} (ht : FlexibleOracle Q reject)
    {X : List ℕ} {N cap : ℕ} (hn : 4 ≤ N) (hl : N ≤ cap) (h : Prefix Q X N) :
    flexHetero reject cap (cacheFrom X) N = false :=
  (flexHetero_eq ..).trans (ht X N cap hn hl h)

theorem flexJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : FlexiblePrefix reject X M) : FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem flexSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : FlexiblePrefix reject (N::X) (N+1)) (no : FlexiblePrefix reject X (N+1)) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem flexMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : FlexiblePrefix reject X M) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

theorem OMA.ShiftedCofactor.target_of_flexible_prefix
    (eliminate : Search243.FlexiblePrefix CombinedPrimeScreen.reject [] 5) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H1 := by
  apply OMA.ShiftedCofactor.shifted_of_gap (H := 2^64) (by decide) SevenComponents.component_input
  intro R N allowed divides lower upper
  obtain ⟨ternary,ledger⟩ := OMA.ShiftedCofactor.residual_valuations
    (fun p hp => ⟨(allowed p hp).1,(allowed p hp).2.1⟩) divides
  have rules := Search243.residual_rules allowed ternary ledger (by exact_mod_cast lower) upper
  have ok : ∀ p ∈ R, CombinedPrimeScreen.reject p = false := by
    intro p hp
    obtain ⟨h23,h137,h547⟩ := rules.clean p hp
    exact CombinedPrimeScreen.reject_false (rules.prime p hp) h23 h137 h547
  apply eliminate R rules ok _ rules.start
  intro xs n cap hn hc pref
  exact Search243.heteroDeficit rules.prime ternary ledger (by exact_mod_cast lower) ok hn hc pref

/- Packed finite certificates can select a cutoff independently at each leaf. -/

namespace Search243

def flexCap (n tag : ℕ) : ℕ := n + match tag with
  | 0 => n/4 | 1 => n/2 | 2 => n | 3 => 3*n | 4 => 7*n | _ => 15*n

def flexTapeWith (next : Cache → ℕ → ℕ) (test : ℕ → Cache → ℕ → Bool) : ℕ → Cache → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel+1, s, n, tape =>
    let L := cacheMetric s n
    let rest := tape / 8
    let tag := tape%8
    if tag < 6 then
      if test (flexCap L tag) s L then rest else 0
    else if tag = 6 then flexTapeWith next test fuel s (next s L) rest
    else
      let a := flexTapeWith next test fuel (cacheInsert s L) (L+1) rest
      if a = 0 then 0 else flexTapeWith next test fuel s (L+1) a

theorem flexTapeWithClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s n, next s n = cacheNext reject s n) {test : ℕ → Cache → ℕ → Bool}
    (htest : ∀ cap s n, test cap s n = flexHetero reject cap s n) (fuel n tape : ℕ)
    (X : List ℕ) (hn : 4 ≤ n) (checked : flexTapeWith next test fuel (cacheFrom X) n tape ≠ 0) :
    FlexiblePrefix reject X n := by
  intro Q R hr ht hx
  induction fuel generalizing X n tape with
  | zero => exact checked rfl
  | succ f ih =>
    let L := cacheMetric (cacheFrom X) n
    have le : n ≤ L := Nat.le_max_left ..
    have hl := hn.trans le
    have hL : Prefix Q X L := prefix_metric R hx
    simp only [flexTapeWith] at checked
    split at checked
    · split at checked
      · rename_i hdeficit
        have hb : L ≤ flexCap L (tape%8) := Nat.le_add_right ..
        rw [htest, flexHetero_false ht hl hb hL] at hdeficit
        contradiction
      · exact checked rfl
    · split at checked
      · have b := firstAllowed_bounds reject (N:=L) (stop:=2*L-1) (by omega)
            (raw L (budget X) (avail X))
        change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
        rw [hnxt, cacheNext_eq] at checked
        exact ih _ _ _ (hl.trans b.1) checked (prefix_jump R hr hl hL)
      · split at checked
        · exact checked rfl
        · rename_i yes
          by_cases hmem : L ∈ Q
          · change flexTapeWith next test f (cacheInsert (cacheFrom X) L) (L+1) (tape/8) ≠ 0 at yes
            rw [cacheInsert_eq R hl hL hmem] at yes
            exact ih _ _ _ (by omega) yes (prefix_include hL hmem)
          · exact ih _ _ _ (by omega) checked (prefix_exclude hL hmem)

abbrev flexTape (next : Cache → ℕ → ℕ) (reject : ℕ → Bool) := flexTapeWith next (flexHetero reject)

theorem flexTapeClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s n, next s n = cacheNext reject s n) (fuel n tape : ℕ) (X : List ℕ) (hn : 4 ≤ n)
    (checked : flexTape next reject fuel (cacheFrom X) n tape ≠ 0) : FlexiblePrefix reject X n :=
  flexTapeWithClose hnxt (fun _ _ _ => rfl) fuel n tape X hn checked

end Search243

/- Scan candidates in subset order and then increasing powers of three. -/

namespace Search243

def scanCandidate (reject : ℕ → Bool) (N stop p : ℕ) : ℕ :=
  if N ≤ p ∧ p < stop ∧ reject p = false then p else stop

theorem firstAllowed_cons_scan (reject : ℕ → Bool) (N stop p : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop (p :: ps) = firstAllowed reject N (scanCandidate reject N stop p) ps := by
  simp only [firstAllowed, scanCandidate]
  split <;> rfl

theorem firstAllowed_skip {reject : ℕ → Bool} {N stop : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, ¬ (N ≤ p ∧ p < stop)) : firstAllowed reject N stop ps = stop := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [firstAllowed, if_neg (fun hp => h p (by simp) ⟨hp.1, hp.2.1⟩)]
    exact ih (fun v hv => h v (by simp [hv]))

theorem fastDouble_ge (N b : ℕ) : b ≤ fastDouble N b := by
  rw [fastDouble]
  split
  · exact le_rfl
  · rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

def scanThrees (reject : ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | count+1, base, stop =>
    if stop ≤ N ∨ stop < base then stop else
      scanThrees reject N count (3*base) (scanCandidate reject N stop (fastDouble N base - 1))

theorem scanThrees_eq (reject : ℕ → Bool) (N count base stop : ℕ) :
    scanThrees reject N count base stop = firstAllowed reject N stop
      ((List.range count).map fun j => fastDouble N (3^j*base) - 1) := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [scanThrees]
    split
    · rename_i h
      symm
      apply firstAllowed_skip
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have hb : base ≤ 3^j*base := Nat.le_mul_of_pos_left _ (by positivity)
      have hg := fastDouble_ge N (3^j*base)
      omega
    · rw [ih, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, pow_zero, one_mul, firstAllowed_cons_scan]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [pow_succ, Nat.mul_assoc]

theorem firstAllowed_append_scan (reject : ℕ → Bool) (N stop : ℕ) (xs ys : List ℕ) :
    firstAllowed reject N stop (xs ++ ys) = firstAllowed reject N (firstAllowed reject N stop xs) ys := by
  induction xs generalizing stop with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append, firstAllowed_cons_scan, ih]

theorem threes_fold_eq (reject : ℕ → Bool) (N k : ℕ) (zs : List ℕ) (stop : ℕ) :
    zs.foldl (fun m z => scanThrees reject N (k+1) (2*z) m) stop = firstAllowed reject N stop
      (zs.flatMap fun z => (List.range (k+1)).map fun j => fastDouble N (2*(3^j*z)) - 1) := by
  induction zs generalizing stop with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons, List.flatMap_cons, firstAllowed_append_scan, ih, scanThrees_eq]
    simp only [Nat.mul_left_comm (3^_) 2]

def foldNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  (products N s.avail).foldl (fun stop z => scanThrees reject N (s.budget+1) (2*z) stop) (2*N-1)

theorem foldNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    foldNext reject s N = cacheNext reject s N :=
  threes_fold_eq reject N s.budget (products N s.avail) (2*N-1)

def subsetScan (f : ℕ → ℕ → ℕ) (N : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, s => f a s
  | q :: qs, a, s =>
      let after := subsetScan f N qs a s
      if a*q ≤ N then subsetScan f N qs (a*q) after else after

theorem scanProdBounds {N : ℕ} (hn : 0<N) {O : List ℕ} (hp : ∀ q ∈ O, 0<q) :
    ∀ z ∈ products N O, 0<z ∧ z≤N := by
  induction O with
  | nil => simp [products]; omega
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail := ih (fun u hu => hp u (List.mem_cons_of_mem q hu))
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact tail z hm
    · obtain ⟨hm,hz⟩ := List.mem_filter.mp hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.mul_pos hq (tail w hw).1, of_decide_eq_true hz⟩

theorem scanFoldCong (D : List ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ s z, z ∈ D → f s z = g s z) (s : ℕ) : D.foldl f s = D.foldl g s := by
  induction D generalizing s with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [h s z (List.mem_cons_self ..)]
    exact ih (fun a u hu => h a u (List.mem_cons_of_mem z hu)) _

theorem subsetScan_spec (f : ℕ → ℕ → ℕ) (N : ℕ) (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (a s : ℕ) (ha : 0<a) (ac : a≤N) :
    subsetScan f N O a s = (products N O).foldl (fun t z => if a*z≤N then f (a*z) t else t) s := by
  induction O generalizing a s with
  | nil => simp [subsetScan, products, ac]
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail : ∀ z ∈ qs, 0<z := fun z hz => hp z (List.mem_cons_of_mem q hz)
    simp only [subsetScan, products, List.foldl_append, List.foldl_filter, List.foldl_map,
      decide_eq_true_eq]
    rw [← ih tail a s ha ac]
    have norm (t z : ℕ) :
        (if q*z≤N then if a*(q*z)≤N then f (a*(q*z)) t else t else t) =
        (if (a*q)*z≤N then f ((a*q)*z) t else t) := by
      by_cases h : a*(q*z)≤N
      · have h' := (Nat.le_mul_of_pos_left (q*z) ha).trans h
        simp [Nat.mul_assoc,h,h']
      · simp [Nat.mul_assoc,h]
    simp only [norm]
    split
    · rename_i cap
      exact ih tail _ _ (Nat.mul_pos ha hq) cap
    · rename_i cap
      have keep (t z : ℕ) (hz : z ∈ products N qs) :
          (if a*q*z≤N then f (a*q*z) t else t) = t := by
        have pos := (scanProdBounds hn tail z hz).1
        have large := Nat.le_mul_of_pos_right (a*q) pos
        rw [if_neg (by omega)]
      rw [scanFoldCong (products N qs) keep]
      simp

theorem subsetScan_eq (f : ℕ → ℕ → ℕ) {N : ℕ} (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (s : ℕ) :
    subsetScan f N O 1 s = (products N O).foldl (fun t z => f z t) s := by
  rw [subsetScan_spec f N hn O hp 1 s (by decide) hn]
  apply scanFoldCong
  intro t z hz
  simp [(scanProdBounds hn hp z hz).2]

def fusedNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  if N = 0 ∨ 0 ∈ s.avail then foldNext reject s N else
    subsetScan (fun z stop => scanThrees reject N (s.budget+1) (2*z) stop) N s.avail 1 (2*N-1)

theorem fusedNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fusedNext reject s N = cacheNext reject s N := by
  rw [← foldNext_eq, fusedNext]
  split
  · rfl
  · rename_i h
    apply subsetScan_eq
    · omega
    · intro q hq
      by_contra! he
      exact h (Or.inr (show 0 ∈ s.avail by simpa [show q = 0 by omega] using hq))

end Search243

/- Bounds for scanning one power-of-two series with a decreasing cap. -/

namespace Search243.RootFloor

theorem series_ge_of_start (reject : ℕ → Bool) (N : ℕ) {lower cap : ℕ}
    (hc : lower ≤ cap) (fuel s : ℕ) (hs : lower ≤ s-1) :
    lower ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hc (hs.trans (le_max_right ..))
  | succ f ih =>
    rw [series]
    split
    · exact hc
    split
    · exact hs
    · exact ih (2*s) (by omega)

theorem series_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel s : ℕ) : series reject N c fuel s = min c (series reject N cap fuel s) := by
  induction fuel generalizing s with
  | zero => simp only [series, ← min_assoc, min_eq_left hc]
  | succ f ih =>
    by_cases early : c ≤ s-1
    · rw [min_eq_left (series_ge_of_start reject N hc (f+1) s early)]
      simp [series, early]
    · have later : ¬ cap ≤ s-1 := fun h => early (hc.trans h)
      simp only [series, if_neg early, if_neg later]
      split
      · exact (min_eq_right (by omega)).symm
      · exact ih _

theorem baseFloor_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel u : ℕ) : baseFloor reject N c fuel u = min c (baseFloor reject N cap fuel u) :=
  series_cap_min reject N hc fuel _

def shiftBaseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  series reject N cap fuel (v <<< ((N+1)/v).log2)

theorem shiftBaseFloor_eq (reject : ℕ → Bool) (N cap fuel u : ℕ) :
    shiftBaseFloor reject N cap fuel u = baseFloor reject N cap fuel u := by
  simp only [shiftBaseFloor, baseFloor, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2*u)]

end Search243.RootFloor

/- A new largest ordinary label contributes exactly its own rows to the floor table. -/

namespace Search243.RootFloor

def groupRows (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((tagged cap rs).filter (fun zu => r*zu.1 ≤ cap)).flatMap fun zu =>
    (List.range (k+1)).map fun j => (r, baseFloor reject N cap fuel (3^j*(r*zu.1)))

theorem tagged_lt_largest {r cap : ℕ} (hr : 0 < r) (rs : List ℕ)
    (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ tagged cap rs, u.2 < r := by
  induction rs with
  | nil => simpa [tagged] using hr
  | cons q qs ih =>
    have hq := hs q (List.mem_cons_self ..)
    have htail := ih (fun v hv => hs v (List.mem_cons_of_mem q hv))
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact htail u h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact max_lt hq (htail v hv)

theorem table_cons_group (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : table reject N cap fuel (r :: rs) k =
      table reject N cap fuel rs k ++ groupRows reject N cap fuel r rs k := by
  simp only [table, tagged, List.flatMap_append, groupRows, List.filter_map, List.flatMap_map,
    Function.comp_def]
  apply congrArg (List.append (table reject N cap fuel rs k))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have b := tagged_lt_largest (by omega : 0 < r) rs hs u (List.mem_filter.mp hu).1
  simp only [max_eq_left b.le, label, show r ≠ 0 by omega, false_and, if_false]

theorem groupRows_tag (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) :
    ∀ s ∈ groupRows reject N cap fuel r rs k, s.1 = r := by
  intro s hs
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  rfl

theorem table_lt_largest (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ table reject N cap fuel rs k, u.1 < r := by
  intro u hu
  obtain ⟨z, hz, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  have b := tagged_lt_largest (by omega : 0 < r) rs hs z hz
  change label z.2 j < r
  unfold label
  split <;> assumption

theorem group_lookup_append (cap t : ℕ) (xs ys : List (ℕ × ℕ)) :
    lookup cap t (xs ++ ys) = min (lookup cap t xs) (lookup cap t ys) := by
  induction xs with
  | nil => simp [lookup, min_eq_right (lookup_le_cap cap t ys)]
  | cons x xs ih =>
    by_cases h : x.1 = t <;> simp [lookup, h, ih, min_assoc]

theorem group_lookup_missing (cap t : ℕ) (xs : List (ℕ × ℕ)) (h : ∀ x ∈ xs, x.1 ≠ t) :
    lookup cap t xs = cap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (h x (List.mem_cons_self ..))]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem lookup_cons_other (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) (t : ℕ) (hne : t ≠ r) :
    lookup cap t (table reject N cap fuel (r :: rs) k) = lookup cap t (table reject N cap fuel rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap t (groupRows reject N cap fuel r rs k)
      (fun u hu => (groupRows_tag reject N cap fuel r rs k u hu) ▸ Ne.symm hne)]
  exact min_eq_left (lookup_le_cap ..)

theorem lookup_cons_self (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    lookup cap r (table reject N cap fuel (r :: rs) k) = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap r (table reject N cap fuel rs k)
      (fun u hu => (table_lt_largest reject N cap fuel r rs k hr hs u hu).ne)]
  exact min_eq_right (lookup_le_cap ..)

end Search243.RootFloor

/- Compute the floor for subsets with a prescribed largest ordinary prime. -/

namespace Search243

open RootFloor

def floorStream (reject : ℕ → Bool) (N fuel : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | j+1, base, stop =>
    floorStream reject N fuel j (3*base) (shiftBaseFloor reject N stop fuel base)

theorem floorStream_eq (reject : ℕ → Bool) (N cap fuel count base stop : ℕ) (hc : stop ≤ cap) :
    floorStream reject N fuel count base stop =
      (List.range count).foldl (fun acc j => min acc (baseFloor reject N cap fuel (3^j * base))) stop := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N hc]
    rw [ih _ _ ((min_le_left ..).trans hc), List.range_succ_eq_map]
    simp only [List.foldl_cons, List.foldl_map, pow_zero, one_mul, pow_succ, Nat.mul_assoc]

theorem floorStream_le (reject : ℕ → Bool) (N fuel count base stop : ℕ) :
    floorStream reject N fuel count base stop ≤ stop := by
  induction count generalizing base stop with
  | zero => exact le_rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N (le_refl stop)]
    exact (ih _ _).trans (min_le_left ..)

theorem floor_lookup_min (c s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup (min c s) t rows = min c (lookup s t rows) := by
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [lookup, ih]; split <;> simp [min_left_comm]

theorem floor_lookup_fold (s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup s t rows = rows.foldl (fun c p => if p.1=t then min p.2 c else c) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, List.foldl_cons]
    split
    · rw [← ih, floor_lookup_min]
    · exact ih _

theorem tagged_products (cap : ℕ) (rs : List ℕ) :
    (tagged cap rs).map Prod.fst = products cap rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tagged, products, List.map_append, ← ih]
    congr 1
    generalize tagged cap rs = D
    induction D with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      split <;> simp_all

theorem group_scan_fold (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) :
    lookup cap r (groupRows reject N cap fuel r rs k) =
      (products cap rs).foldl (fun s z => if r*z ≤ cap then
          floorStream reject N fuel (k+1) (r*z) s else s) cap := by
  rw [floor_lookup_fold, groupRows, List.foldl_flatMap, List.foldl_filter, ← tagged_products, List.foldl_map]
  generalize tagged cap rs = D
  suffices hs : ∀ s ≤ cap,
    D.foldl (fun w z => if r*z.1 ≤ cap then (List.range (k+1)).foldl
      (fun a j => min a (baseFloor reject N cap fuel (3^j*(r*z.1)))) w else w) s =
    D.foldl (fun w z => if r*z.1 ≤ cap then floorStream reject N fuel (k+1) (r*z.1) w else w) s by
    simpa only [List.foldl_map, decide_eq_true_eq, if_true, min_comm] using hs cap le_rfl
  induction D with
  | nil => intros; rfl
  | cons z zs ih =>
    intro s hs
    simp only [List.foldl_cons]
    by_cases hz : r*z.1 ≤ cap
    · simp only [if_pos hz, ← floorStream_eq reject N cap fuel (k+1) (r*z.1) s hs]
      exact ih _ ((floorStream_le ..).trans hs)
    · simpa only [if_neg hz] using ih s hs

def ordinaryFloor (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if r ≤ cap then subsetScan (fun u s => floorStream reject N fuel (k+1) u s) cap rs r cap
  else cap

theorem ordinaryFloor_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (hr : 0 < r) (hs : ∀ q ∈ rs, 0 < q) :
    ordinaryFloor reject N cap fuel k r rs = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [group_scan_fold, ordinaryFloor]
  split
  · rename_i h
    exact subsetScan_spec _ _ (hr.trans_le h) _ hs _ _ hr h
  · rename_i h
    have pos : ∀ z ∈ products cap rs, 0 < z := by
      induction rs with
      | nil => simp [products]
      | cons q qs ih =>
        intro z hz
        rcases List.mem_append.mp hz with hm | hm
        · exact ih (fun y hy => hs y (by simp [hy])) z hm
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          exact Nat.mul_pos (hs _ (by simp)) (ih (fun y hy => hs y (by simp [hy])) _ hx)
    have skip (t z : ℕ) (hz : z ∈ products cap rs) :
        (if r*z ≤ cap then floorStream reject N fuel (k+1) (r*z) t else t) = t := by
      have := Nat.le_mul_of_pos_right r (pos z hz)
      rw [if_neg (by omega)]
    rw [scanFoldCong (products cap rs) skip]
    simp

end Search243

/- Evaluate each ordinary floor only on subsets whose largest label is the requested one. -/

namespace Search243

def groupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => ordinaryFloor reject N cap fuel k r rs :: groupedFloors reject N cap fuel k rs

theorem groupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (O : List ℕ)
    (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    groupedFloors reject N cap fuel k O =
      O.map (fun t => RootFloor.lookup cap t (RootFloor.table reject N cap fuel O k)) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    have ht : ∀ q ∈ rs, 3 < q := fun q hq => hp q (List.mem_cons_of_mem r hq)
    simp only [groupedFloors, List.map_cons]
    congr 1
    · rw [RootFloor.lookup_cons_self reject N cap fuel r rs k hr hhead]
      apply ordinaryFloor_eq
      · omega
      · intro q hq; exact lt_trans (by decide) (ht q hq)
    · rw [ih htail ht]
      apply List.map_congr_left
      intro t htr
      exact (RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead t (hhead t htr).ne).symm

theorem floor_small_label (reject : ℕ → Bool) (N cap fuel k tag : ℕ) (hsmall : tag ≤ 3)
    (O : List ℕ) (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    RootFloor.lookup cap tag (RootFloor.table reject N cap fuel O k) =
      RootFloor.lookup cap tag (RootFloor.table reject N cap fuel [] k) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    rw [RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead tag (by omega)]
    exact ih htail (fun q hq => hp q (List.mem_cons_of_mem r hq))

def fastFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let emptyRows := RootFloor.table reject N cap 6 [] s.budget
    let v := groupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 emptyRows
    let m := RootFloor.lookup cap 0 emptyRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem fastFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    fastFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    simp only [flexHetero, groupedFloors_eq _ _ _ _ _ _ h.1 hp,
      floor_small_label reject N cap 6 s.budget 3 (by decide) s.avail h.1 hp,
      floor_small_label reject N cap 6 s.budget 0 (by decide) s.avail h.1 hp]
  · rfl

def fastHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  fastFlexHetero reject (16*N) s N

theorem fastHetero_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fastHetero reject s N = cacheHetero reject s N := fastFlexHetero_eq reject (16*N) s N

end Search243

/- Bounded numerical certificates for every surviving support prefix. -/

namespace GroupedFixedSearch243
open Search243

abbrev State := FlexiblePrefix CombinedPrimeScreen.reject

theorem c (fuel tape : ℕ) {X : List ℕ} {N : ℕ} (hN : 4 ≤ N := by decide)
    (ok : flexTapeWith (fusedNext CombinedPrimeScreen.reject) (fastFlexHetero CombinedPrimeScreen.reject)
      fuel (cacheFrom X) N tape ≠ 0 := by decide +kernel) : State X N :=
  flexTapeWithClose (fusedNext_eq _) (fastFlexHetero_eq _) fuel N tape X hN ok

theorem j {X : List ℕ} {N : ℕ} (M : ℕ) (ch : State X M) (hN : 4 ≤ N := by decide)
    (eq : fusedNext CombinedPrimeScreen.reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M :=
      by decide +kernel) : State X N := flexJump hN ((fusedNext_eq ..).symm.trans eq) ch

theorem s {X : List ℕ} {N : ℕ} (M : ℕ) (yes : State (M::X) (M+1)) (no : State X (M+1))
    (eq : cacheMetric (cacheFrom X) N = M := by decide +kernel) : State X N := by
  intro Q R hr ht hx
  apply flexSplit yes no Q R hr ht
  rw [←eq]
  exact prefix_metric R hx

theorem p0 : State [2293,103,47,43,37,31,19,13,11,7,5] 2294 :=
  c 29 59496232600239449228870207289315029443471003566204991289708519009643078959749059997741801913797179219494646999562549250244770101425432486066809571131766163485081809020036126246303606667701463101614751201524724012141466224202720441262893960335038038833310272154720867822042558

theorem p1 : State [3181,103,47,43,37,31,19,13,11,7,5] 3182 :=
  c 37 47292940898798194442357871127245173525876946072847316325322985831181686841654521328403728458728227197654039922681003974348221177977295476492103811851185510862469833703985438784667783512156014534859331395993910814465884515700915810990504475910238788219787352858189921614527182359404489047119598449702683514023649484246594365567519158442479169762101265185005551325759862871649366658985292463607471186494056380194126721103105804419667158081498484962603864075006854492950467214125746129306527512032070270627606462

theorem p2 : State [126943,13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 126944 :=
  c 24 2740498789191363139491026087050906113244606420411592711971320065398526171159952665546243845657484191660077905973296287783315401704873786569846648766

theorem p3 : State [131071,13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 262112 :=
  c 39 10879973579520370839762700059520336128923841419900177093770061578209676233692779376141551400107764723830253825522186664945858155071501578136466654739781388324013106321883964553121609985092033366096648945028103025490019561839080322034260159023103603420325701060702943297781135704737240554745885080312283432387360387315854825429163329399441205752117741288114077288562852291947252850694272262173725267842879923510209621560577300792341824698568594857895805008403825326334984463267935127932164648670389924564181088752285701875747703865362160720823049188870349547320382628667104574708682835771341938196504026282145109261640816676488515673565414103503169548206817179010121647222718

theorem p4 : State [13183,8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 131072 :=
  c 19 63059731016750287527628519577072924543616414516119829803157254983175089897264595352235988708832579665260478

theorem p5 : State [8191,5503,3967,103,47,43,37,31,19,13,11,7,5] 13184 :=
  c 40 509853959105678581948120202674864892139858965885049986579177881576338573663368474544457959010646785757279925593568682146004823087590934095606774083463264139151689746316203279853735272818731587745365780752838046016144925861705612814337600728358749529793064900985411493530471814865583550

theorem p6 : State [5503,3967,103,47,43,37,31,19,13,11,7,5] 7621 :=
  flexSplit (c 17 35604421589194357541052556033093566) (j 7933 (flexSplit (c 17 407520957138836230960764804189500493867416528948697398143448501411357278455984062) (j 8191 (flexSplit (j 13183 (flexSplit (j 126943 (flexSplit p2 (j 131071 (flexSplit (j 262111 (flexSplit (c 19 6367415957028898839226282001913729671040039785569017199281439744548680257994174) p3)) p4)))) p5)) (c 4 56254)))))

theorem p7 : State [131071,8191,7933,7621,3967,103,47,43,37,31,19,13,11,7,5] 131072 :=
  c 41 70250166370966823159455391962355993466570104668193399424651195963191934117816844490948924519858279847358669768484767219273445684871463075039575145611970124931378988866294453579221798933896824482999159942180087816378040945489690472229058157705180598952818004455602744866016479484370607832547084280324786531791614873665282008501886830825397797464083417619332951987053498026109984104962367326246653284185002414344236894252240804700279355748722189923915080460843202635319838019878359332177681533389028410840174472195291519139724603462502323213492134015346835984717646716617544745595838387853613573518427245181152560594727036225567920036792070473248702

theorem p8 : State [8191,7933,7621,3967,103,47,43,37,31,19,13,11,7,5] 131072 :=
  c 25 25639231918835593434799460207325235072929316931126085995830885904153892732742065420939445235771568936117952699556389104656676861575366072981541937766812785613966790964534234461911009293312719540385253067957442998367053179494270198806687706605258128413255555868726424094716733509241056780406813052685886518879368383055093320081345580413757419454

theorem p9 : State [7621,3967,103,47,43,37,31,19,13,11,7,5] 7934 :=
  c 37 9864618117279286013385135219014026929044485287293155501213561974912092445873373008865424538711794784107954490375011812678860810443175913118920848719237668079482993114724802118460090997014208524213485180450625521847775340491297883105600633142080806879706030007172840323705424746580636979966707971301719542591422

theorem p10 : State [3967,103,47,43,37,31,19,13,11,7,5] 7622 :=
  c 32 18473174770012604213653588661376758649348072001339386359474581217298571291720870218756534686311396572846938187221153072443252741042986185766042260310804083320577315243556426858761017254764269178535201374842950250430

theorem p11 : State [103,47,43,37,31,19,13,11,7,5] 3968 :=
  c 17 1920371274276753791355204933482672237499887991966657784057144541078657148824095922277291973282520362942

theorem p12 : State [103,47,43,37,31,19,13,11,7,5] 2294 :=
  j 3181 (flexSplit p1 (j 3967 (flexSplit (j 5503 (flexSplit (j 7621 p6) (j 7621 (flexSplit (j 7933 (flexSplit (j 8191 (flexSplit (j 131071 (flexSplit p7 p8)) (c 5 449982))) p9)) p10)))) p11)))

theorem p13 : State [991,751,127,47,43,37,31,19,13,11,7,5] 992 :=
  c 40 1023436251400720309625880196998929180211664104757508884296105604579982492985097778464641870055234827160333693107133130710285173234947147578479591921882506070544476959183070410603569926417127663751861175208430290811534478071536393290282774591899719339623670028250647432423716865468323587135160364567882937590539021596669471072371106680140721638427893252952311759295081982920316938968588126446081999242886137855110991101019127651649293456179241312217086438109016491418795477750360280594016784902227232866853546566235563065974763098831438317752561708430255724561217122450483562860973080542089800270183942606472688828686510187177171088273342

theorem p14 : State [9397,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 9398 :=
  c 46 121041063610586189629771689729877859153818313186061842771756071290793940874719607659446008183032453083440633733058802198082034386339916138291504454825904706168919407333806515319332290936058972473981193476061809233305811511564501930962772578396406586926176539771954163255580411451281181751631700250251806416393528280209400067957631261732355131567492310448171298582462

theorem p15 : State [63487,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 63488 :=
  c 34 526161636924132156715824719791789320524411091025059439829456099491870980887371156960153033666002674852036962203469526896524697142148458327511984461383120665025634525159256872327151785090323781630524862

theorem p16 : State [507901,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 507902 :=
  c 20 15498580871955920086628406936732551753021352772595460292950191303937359339011072298091983535615084818366

theorem p17 : State [2405791,524287,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 2405792 :=
  c 22 2380001609084886439726792931288338381630222018880749914645728707089667174391330517943284742317261449275676657515363520461426913214

theorem p18 : State [524287,253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 2405792 :=
  c 35 115841299448328414378687105494097125211605178133536374436704535115408158914740650846115394011110170063035740307405016278399099982101480035546875068309113155198661810109067600286708098856557490454439450415343150612031056686155894167688723429217879666471578769588656773988725215430558446992780686341881392301879329005411739617901290526122090992777938524911652843328880792171191401767509739157207133677438408240221043348076258372613308489252748351575935460882592741980196347190926592556293704403893855395761677097257725401002244076365342581265040987761812607943269489651348214297682395235711929920672163595355820626240551999751298403773407155160859157312816596242006025456950713279720087025707773956333566816939966

theorem p19 : State [253951,131071,75181,37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 524288 :=
  c 34 180232334422260758475581234525519566290671610725203478754807069294067171287880515572422881794975538472300926117128638039903483663749189164001448404124887680341531533541270788896917747471249038697428562620582621816643094630048987111557819816775599352472422533824155220079047949220677947158755161607784636346591410933970644894133659251204900079880313636138947627843509910720923862611324000329414376462009075600331603253054695855791097000449870241011485393418281385353080996480824101075458723023113024171966

theorem p20 : State [37591,16381,8191,1117,751,127,47,43,37,31,19,13,11,7,5] 75181 :=
  flexSplit (j 131071 (flexSplit (j 186247 (flexSplit (c 15 69552224222753618308728235195894) (j 253951 (flexSplit (j 507901 (flexSplit p16 (j 524287 (flexSplit (j 2405791 (flexSplit p17 p18)) p19)))) (c 15 17132287435438051219145194998))))) (c 11 518267867734781200399806))) (c 9 483696798818238)

theorem p21 : State [1117,751,127,47,43,37,31,19,13,11,7,5] 7873 :=
  flexSplit (c 2 110) (j 8191 (flexSplit (j 9397 (flexSplit p14 (j 16381 (flexSplit (j 37113 (j 37591 (flexSplit (j 63487 (flexSplit p15 (j 75181 p20))) (c 14 2452633988438144775584867009835668360549625790)))) (c 6 28769782))))) (c 8 14726164414)))

theorem p22 : State [3181,1663,751,127,47,43,37,31,19,13,11,7,5] 3182 :=
  c 40 2812926396702796030507992968572863782750754857766050509010458301334060105232654239994463092063232202056498249272335477738989273062309804263549992136590111010461219356665803960234321520720408062457532899637325070704276949361826669178522325354278800812660859794920223587479194514527572155745425207926310990852859525496482802971162545082409864216198231921641535264784485264346610801468929989985934509893311952819539050200065170582228867694117053625197127474413349152995468109123241142516673154981308395454

theorem p23 : State [37591,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 37592 :=
  c 30 165689286013646684978373512152160728677031190330246801317176563892027678395603737121051413678871365147360347014083670491602038566477256670515125384947171706332974157407595950838926808592623086526318175053823635503431584529588681917051756682396727928773645698049128844237075983129757670502726469204388622137898990824894

theorem p24 : State [190753,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 190754 :=
  c 22 670577609660420745487482784257357465982771992880670677459631339902406942372965702078644306604634904604280960393386947473204577116232563688435646

theorem p25 : State [524221,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 524222 :=
  c 18 114462507609518761032015854157753106392173440724047321925629588829588410140007577272717510700990

theorem p26 : State [3405823,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 3405824 :=
  c 28 108223519251125073575312023203488687683266722677107784666397852375760139973176875725274623915540512428680720985709009046242406234462680604937125719782788233711706349146743791736264063515587276739427700856630052534203534660270698076026684009863251475493374002163646

theorem p27 : State [4696261,4194271,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 4696262 :=
  c 19 58671569305692949994951278787179292296582973633091687256720885383534583826822752593322399198051774

theorem p28 : State [6152191,4194271,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 6152192 :=
  c 30 44576839868233607686720053546820122326876636913885753329866545267404273674261292860688925715339054191650516828585150214942277131315706109062230822664653897833353024470953260738186996353051047894129174117351816899242168123615197244304959624813687123245247296248591864252669777155318479101870609047138163855384004765314267861343948655455871684960556126107510654032454166293836775822710653144415464338105467941072011774731590271770918855885643682255409771580831156583559264724484845843922411246655267996430288462962329196758378730320974695363553794447562037493468062848220718443648034630394365748110569322625213849845435976482512058474076769840979771203607511445284123377793757118

theorem p29 : State [4194271,1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 6152192 :=
  c 20 1792272733149498937506813862493616554741670968892200807540884877027756622223878642604170801086

theorem p30 : State [1048573,524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 4194272 :=
  c 26 2178668648297267331639732443053547030976593245711889427433941612282259228403060409397181024869061389501906825343327773934731675038961560759562592085953489932684687066612518437573014018445390703288650311927776221249140887679016077893755771042048443306578788839350754170933125500620536074832421023109972611643903757795979783187226058424169801062056900968140389294697700566266745188286

theorem p31 : State [524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574 :=
  c 32 564950803952764107256369015616189523216289760475086532659242836334553973429734044637126087167668087634933065679180982488150342597626482022496775737458696951372370497714923484235012484181898418801302072352275902

theorem p32 : State [524287,262111,131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 699008 :=
  j 1048573 (flexSplit (j 2288287 (flexSplit (c 9 7541811273150) (j 3405823 (flexSplit p26 (j 4194271 (flexSplit (j 4696261 (flexSplit p27 (j 5457817 (flexSplit (c 13 265915265357890757051477950) (j 6152191 (flexSplit p28 p29)))))) p30)))))) p31)

theorem p33 : State [131071,63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 262112 :=
  c 21 58728916416524634759943606566054081473800387599410571495203248921105581918073215577744129608380350

theorem p34 : State [63463,8191,7933,3967,1663,751,127,47,43,37,31,19,13,11,7,5] 131071 :=
  flexSplit (j 190753 (flexSplit p24 (j 262111 (flexSplit (j 404113 (flexSplit (c 9 60462097989110) (j 524221 (flexSplit p25 (j 524287 (flexSplit (j 699007 (flexSplit (c 6 1843355070) p32)) (c 7 1857547710))))))) p33)))) (c 19 5930133035037437042066781847560061636156553813594521797522096530386878)

theorem p35 : State [3967,1663,751,127,47,43,37,31,19,13,11,7,5] 5503 :=
  flexSplit (c 6 28769782) (j 6007 (flexSplit (c 8 483706426850750) (j 7933 (flexSplit (j 8191 (flexSplit (j 37591 (flexSplit p23 (j 63463 (flexSplit (j 131071 p34) (c 12 265915127041367499591351798))))) (c 9 951032970686))) (c 12 16982681611188431964925030334)))))

theorem p36 : State [63487,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 63488 :=
  c 22 7390412796994109302609532157156627579174468533076344568950537828752168876194651348306529357885374

theorem p37 : State [507901,262111,253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 507902 :=
  c 32 1752551687483670929257814366251254538292406263477202764404901551015464366285439790792662990104685210873526136934426515345725213418289652380599754485017846397594756341699067215294

theorem p38 : State [1048573,524287,524221,262111,253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574 :=
  c 34 24928617989310494655325158668467957778593545582221157102829560874474831752044853045028952187109301308840595860580733821480171991698282679071517882405133219763651649544226656458431742005110059898903602087388793497819516732435381553138229296226898375547747095130053761656867589933921199440181985142683659302660949424275411685725746073031148910090524667090747492141522671749531505371773418083868371675112537838271156080665561656766

theorem p39 : State [524287,524221,262111,253951,131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574 :=
  c 36 11373180957291991270824369661824518613241579067416417000664233613938824970758701891611590234659461392358397327119863746443410766916262005550671093763288162116294370460472604214511877919796211726478111392112542093507606118985853452927443637447315173210282002519573224585011586665701677942208028548965415797342147266119505929010678

theorem p40 : State [131071,75181,37591,8191,6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 131072 :=
  j 253951 (flexSplit (j 262111 (flexSplit (j 507901 (flexSplit p37 (j 524221 (flexSplit (j 524287 (flexSplit (j 1048573 (flexSplit p38 p39)) (c 2 110))) (c 10 7539544518590))))) (c 10 3869574122172350))) (c 7 942723821502))

theorem p41 : State [6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 8192 :=
  c 33 1921968476317552418013861966688551620962381912625897187832659150327478614632127930223897530142629294014

theorem p42 : State [6007,5503,1663,751,127,47,43,37,31,19,13,11,7,5] 7873 :=
  flexSplit (c 7 230157814) (j 8191 (flexSplit (j 33067 (j 37591 (flexSplit (j 63487 (flexSplit p36 (j 75181 (flexSplit (j 131071 (flexSplit p40 (c 11 247063954268614590))) (c 4 56254))))) (c 6 118092135870)))) p41))

theorem p43 : State [5503,1663,751,127,47,43,37,31,19,13,11,7,5] 6008 :=
  c 47 7421311833462966308417493651649736894195263408232628076077594895574445257540116876089378766356251894396560021234610871888767805563363216762439775194453557063770490925810035050746013011914097232034020505576176813314334517855195438242685509560841965915003359428089926546878398

theorem p44 : State [1048573,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574 :=
  c 39 27059379804037985506869109211033925915866061152162223347688219326747632307309247496611554981719331776609584098748502619535404435405919476026342662133544831467132474730640642581850595055555845381237896218594025475127686374571728526023179486669679740522131167188386927863799632778262318357705016511892365619642844138802465012732342008581548070914275272683202015882510463306086707415535756131064537284606644225289496758301675298527990231362709842392409168080355447356935671829685871244569316134702425326955660695874175579159650385618219802368494910246647833032296648268105262179706225478973589088121775606473264983486

theorem p45 : State [3405823,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 3405824 :=
  c 32 1421647618892593955941586417673008072279090079539923759888464989603835629244718361582961034053624261790023331806746004652707241256023141625857219251901914121425936675641555723204646869446961021161726789049265280024587258415006843845526395309835656716284748025293174752833622553744599456612546432028038447761077179341460880486334

theorem p46 : State [9621943,8126431,4194271,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 9621944 :=
  c 30 2207133651430919937961412490853761871770742261374358429976254962048046631742242678703402503720749410946575808498870679145550191732299206505010881081884514535015774154579073455296143776267823969334373147671781076462028604248016781540740258956956520481563297797106561172455276057712477609381138860078220741845914579095619150787455168040095629848887305130609023395263469284393572128749151874100253696776715122343417911034060248453332763168384850996344688609592028421008506213866882682598649335252176517172818161016141030873405025083406252693169024837287503720382

theorem p47 : State [8126431,4194271,1202743,524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 9621944 :=
  c 21 4209209162783317606093057953112668392790720098678996577180651576598528803060808394920362331231291407569614017806499655059868508427690598598201513253836509298620551284448204008448297857817127119155359678

theorem p48 : State [524287,253951,150343,131071,18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 1048574 :=
  j 1202743 (flexSplit (j 2288287 (flexSplit (c 18 12424188054649516214040725976297662894603247091198939085938987560615552740798) (j 3405823 (flexSplit p45 (j 4194271 (flexSplit (j 8126431 (flexSplit (j 9621943 (flexSplit p46 p47)) (c 18 6352267285448477812410076638364975670835012615343704051733240989242695637266366))) (c 10 1014386231378303512510))))))) (c 6 14746836926))

theorem p49 : State [18793,16381,9397,8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 131071 :=
  flexSplit (j 150343 (flexSplit (j 253951 (flexSplit (j 507901 (flexSplit (c 21 5522866783963655488425956777947914761854581352571681189621694) (j 524287 (flexSplit (j 1048573 (flexSplit p44 p48)) (c 4 56310))))) (c 8 14726168054))) (c 7 942723821502))) (c 9 482546789642174)

theorem p50 : State [8191,6007,1663,751,127,47,43,37,31,19,13,11,7,5] 9397 :=
  flexSplit (j 10663 (flexSplit (c 6 232193526) (j 16381 (flexSplit (j 18793 (flexSplit (j 63487 (flexSplit (c 5 450038) (j 126975 (j 131071 p49)))) (c 3 886))) (c 6 28769726))))) (c 13 15849775528062971838)

theorem p51 : State [1663,751,127,47,43,37,31,19,13,11,7,5] 3967 :=
  flexSplit (j 5503 p35) (j 5503 (flexSplit (j 6007 (flexSplit (j 7873 p42) p43)) (j 6007 (flexSplit (j 7873 (flexSplit (c 11 60316354310078) (j 8191 (flexSplit (j 9397 p50) (c 7 1840771006))))) (c 13 33169145673954363356929982)))))

theorem p52 : State [3967,3301,3181,751,127,47,43,37,31,19,13,11,7,5] 3968 :=
  c 62 924623268803666431540423118278774169749262062310884814550810282550143191195115296236679842023258416332706830818036253884979601441716502235576911464997018358146406960024622867060229812646447586252971414564104429493329355211373081438241332883343260017540794659153457847748945390533459466851525646784235618503467564671517526554113633723387547476821108384383101511375510946557616193449396196844583946708312262476624674993459023274837953139708562399175278478078759911195307448370218361975480208002754154913380049357540587392311892451579881908771228797293704929166525261731842617824998349487144498147779879947910745324142630743275172311081147803643488144276480972212571238999204705439174995962996655787683335743962558

theorem p53 : State [3301,3181,751,127,47,43,37,31,19,13,11,7,5] 3968 :=
  c 41 11546122191768576241018811449793453725753937493206359493645332995469080237734079722447138152810326268546059270251531250377156749405378169236501469341145773984900242792829290322676456181571248579908743005250717919089116468835435391143581131576205787364073263518411268042065718128579218400948718855326927331509846984633852615741610290249481228891944120522309741165109481650255045500778109557036992222910140408308650047195704601419415976593618068767838137250270546915528258834156098816194557022244103058616254

theorem p54 : State [3181,751,127,47,43,37,31,19,13,11,7,5] 3302 :=
  c 27 1103419528962982580971429543461899029882163599208256776439698024644338991827079173539596012071123562718095210939226939008295822690241736191206954820324104018174264930020756873394265104509226136174524840538046

theorem p55 : State [751,127,47,43,37,31,19,13,11,7,5] 3182 :=
  c 42 1061749470663928080452765602637013634475779795075832788342810133229133256907688255426313921729415622380977900419206558351120572960958314628721255646727073802349299978143680558856218361126541044172330185049580530352365530829897823760266012606854619311288379575462834754777074393455645635153838585344439486884733058888280515066894368345285736579210813859926362208416533335644496597337816216992859582672796597902639065743043499434509307135318417949100236423923215771248151912204199545360652408090445484241130074439744917274420380068672554168713947419242430

theorem p56 : State [751,127,47,43,37,31,19,13,11,7,5] 1663 :=
  flexSplit (j 2293 (flexSplit (c 1 13) (j 3181 (flexSplit p22 (j 3967 p51))))) (j 2293 (flexSplit (c 18 99280868036863185642309303882017009854834471086263410389941065991539822161854) (j 3181 (flexSplit (j 3301 (flexSplit (j 3967 (flexSplit p52 p53)) p54)) p55))))

theorem p57 : State [127,47,43,37,31,19,13,11,7,5] 752 :=
  c 20 188748349016222526762598054697269709260566212283780139851714421082709933875666914011114491785977479990892658895894219288627490898821356196349004818840247037886

theorem p58 : State [47,43,37,31,19,13,11,7,5] 103 :=
  flexSplit (j 2293 (flexSplit p0 p12)) (j 127 (flexSplit (j 751 (flexSplit (j 991 (flexSplit p13 (j 1117 (flexSplit (j 6007 (flexSplit (c 17 598787634140680164913462743088399162244598) (j 7873 p21))) (j 1663 p56))))) p57)) (c 2 110)))

theorem p59 : State [1031,73,61,43,37,31,19,13,11,7,5] 1032 :=
  c 29 11226503046580131804972468922270956478918577817341970944668225741288232927164999223026277058578056309391270310656724461367800410810654141011176762109886

theorem p60 : State [1117,73,61,43,37,31,19,13,11,7,5] 1118 :=
  c 35 261667181369119171663489287577477254930757729921551616976721514852482435951264463292118732855143512537412517813415967264315997188408642046237560409284206535303370769166408992025593442196936854673765366610433464993240779825463349358736967994161910273135126626051951963643775118710478434238

theorem p61 : State [131071,8191,4127,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072 :=
  c 39 1083211238427893648619982254095685866929755198032889513691246664859841573600627899515095763303820658535068544238462011964391693498740199982444886236482640628196961668413063603628735426230359882916643557586578358834855260508701526852396826565692918599270096741634367913473600088546640461143845717770369663256672399669318784054666522662031033741929686824229854227177123512451315528195929962947011934099829980548176520520547047893101535144574953214592956550073823138905534

theorem p62 : State [8191,4127,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072 :=
  c 22 4709172743479106004478034797446489063339837059989410228753172054466490864675536649200527945498498323821233923181199031747558071083133765037211019663853763347873030871621249363527382410575963397723302319705159769640183661936659794446424714096455872980834154537266156865580809108356590457392147491119165374

theorem p63 : State [499423,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 499424 :=
  c 33 11004005217523437754643513627099203502623552273897921088179800704786656473478059486788665542590776055673708804692071836112170197333559156049766371824693409087136724102218144890768689601671293227998841651935547566451725372266582686793150

theorem p64 : State [1048447,524287,131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 1048574 :=
  c 40 51335366590065978568628741096635574906453332214199240526228744058914583755727709580958376701963140283234483671622545989503942105539154904760285925721721250228499285534504198631549360217761311787582286103350470183073257563771162787385164615763982298449676746979998056950539937217599196409407098624027490925364912984237119346433800084783253821278056756199642062885505452100007174744152634102865201340261946479681329397572322381000610993649622658116204702515584625858045405843117741992452114213537065527689640643980157571356839828907060742744245917905038555451371289472435171634383195147527972189095073066898591749736413659078968221232072475950833438878517923126489863165678284505817683517027348414

theorem p65 : State [131071,15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 262111 :=
  flexSplit (c 14 739700108295777163845287369912191243448524701174780551645606684098038) (j 499423 (flexSplit p63 (j 524287 (flexSplit (j 786431 (flexSplit (c 14 10024786639036296323959293506576109379046049021430) (j 1048447 (flexSplit (j 1048573 (flexSplit (c 13 168543822151081801868142184210032967944178193057785544182) p64)) (c 16 92658329421111373634021419626220474959767589344870773578918149455294))))) (c 11 33160382479652648254173118)))))

theorem p66 : State [15607,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072 :=
  c 31 3489601312587292464162167840430030827964064178928575015088737344044247600612244869712583383799718927478019710299885842322601564156673308345987005152202577400371448387723678381557011611048858039452937441761774487906992727674359826468837172862963709189623054906551689784206689192802091780644924659398481405200338631920634690874956146842238260195155729419154164756350496970030884126792417616452877769217693249778039419530494770834233276185756354171173295480673351314334475062222128217625830736425179712758529709251253388871802286014

theorem p67 : State [242797,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 242798 :=
  c 26 240318765327692122492666062954106667753197602884645811672553019988202906944006695331374471881279664062

theorem p68 : State [33548287,1048573,524287,249727,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 33548288 :=
  c 28 1660462808814451853347554050631969688910482756458238772540218499276742989872647029112417500799626078621266938541135092620362394466587632740326276708771797920216509992619451356789496864903803141582177109415510436086239702035047130053102423916348778270759490397002442239820885848999420690924104744927375387452405116488083572548608837303405395796176183010178134391637812738680178933875745846537724600570279027858555431766635060258878983632284306881252937620524523131335777810855746304785729289851034642948048653661863255994302

theorem p69 : State [1048573,524287,249727,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 33548288 :=
  c 33 53708328581409216966855065391445114265305002020377862353149293650743918057823967159729629177533918780285974142514297505927718098184399360461788667986354383806411114433109386639775596758944049341079034814325375948429664326222117681151003906446261581306862612155997648898240414619336199182573242097828591760185196903114994835286805680079839392702361534

theorem p70 : State [524287,249727,131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 1048574 :=
  c 26 2309157741995035414375210890033969993909843707295195433985166520158856184511240169711043914976877142495729800394788264930836650083933707617425926340956466664569147977888917173803320141038199852002205182078456950718

theorem p71 : State [131071,16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 149504 :=
  j 242797 (flexSplit p67 (j 249727 (flexSplit (j 393143 (flexSplit (c 13 1011974558725912886718) (j 524287 (flexSplit (j 1048573 (flexSplit (j 32372443 (j 33548287 (flexSplit p68 p69))) p70)) (c 5 28830654))))) (c 12 4461325139826556908683719993978814))))

theorem p72 : State [16381,8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 131072 :=
  c 22 10177290845799600759387577862593195374944443199213130937941447948337971307948293577149963274948652468478188996130771399090692189637655655931198741073843586775289096140055255896236817241373070668006665386324451502156826585853886

theorem p73 : State [8191,5503,1951,1663,73,61,43,37,31,19,13,11,7,5] 8192 :=
  j 15607 (flexSplit (j 131071 (flexSplit (j 262111 p65) p66)) (j 16381 (flexSplit (j 79823 (flexSplit (c 18 4780177358855023485153688116306715535703486) (j 131071 (flexSplit (j 149503 (flexSplit (c 4 7094) p71)) p72)))) (c 8 483699061157310))))

theorem p74 : State [6143,1951,1663,73,61,43,37,31,19,13,11,7,5] 6144 :=
  c 46 6799198517787936290219257024899318830726716112202104443891702700160237021180707796309995054965874821731024864822042848743796964747849301022552348553586948756490496934202087979319106023757184204473238241408751852749437544357405822016381949337644417511902350679084493242276069730978907668548289715356585179820825686619327127047779175226232189826371758022858708677340866533548226093016865207938980910570251234505387019664991167765627499470455237291473081145662334627334680240621779105371728954462835945730931886040211775222149054

theorem p75 : State [262111,249727,131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 262112 :=
  c 40 2471707992898157757295038421404008955957346883759585335071353318752295115033568752782028313842682721839252694815819857708523802431045947934086624203876700630122692681733360171534265836683369037550502636274775169581324424582546984537059526574504129844405343157010080913650717055470529256980777749747043160497495802924589288109852928630009315366889809959321502147189773633855186433931764381044446184780438790492741566008375379957233841220899820904315475536776455498407245591868979263626117356364273908522108626951561775929242905278311093377016283115097907381855512169587289364123306020643999486002570894391410875543043496630292741277881768859727398025633346613182

theorem p76 : State [249727,131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 262112 :=
  c 21 4333449565791419124975618544266648429036615966199412065813961586770308707245125065457288632901712403296742468277468662

theorem p77 : State [131071,12553,8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 249728 :=
  c 27 27201391541669766888641205821646805489134679143647389376783576372646673014603962675712638221196346355970442411317775425048097799555256507773342574089365422023464094220248936382

theorem p78 : State [8191,6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 12554 :=
  c 18 30069805951073380103728426119944374274820222544007456833744362366240551861522730264740947873054555582

theorem p79 : State [6277,1951,1663,73,61,43,37,31,19,13,11,7,5] 8191 :=
  flexSplit (j 12553 (flexSplit (j 79823 (flexSplit (c 16 1253094894368822197538440962556305503513862467518) (j 131071 (flexSplit (j 196583 (flexSplit (c 13 285159260111215930321683591731314110) (j 249727 (flexSplit (j 262111 (flexSplit p75 p76)) p77)))) (c 15 41149103596917419938561139118833456002168029412552638))))) p78)) (c 6 232189886)

theorem p80 : State [1951,1663,73,61,43,37,31,19,13,11,7,5] 6278 :=
  c 41 19877428862217451879516737103055248345287144266533387525455236523127604018983448139737459879053222889482986837318731769396221506521035449823112658117855848752467166636552400643874852118875462468558470796259385683308204257214

theorem p81 : State [1951,1663,73,61,43,37,31,19,13,11,7,5] 4127 :=
  flexSplit (j 8191 (flexSplit (j 131071 (flexSplit p61 p62)) (c 8 7557762481598))) (j 5503 (flexSplit (j 6143 (flexSplit (c 8 944722407350) (j 8191 (flexSplit p73 (c 17 156637591363965979621850721722271259987642642366))))) (j 6143 (flexSplit p74 (j 6277 (flexSplit (j 8191 p79) p80))))))

theorem p82 : State [1663,73,61,43,37,31,19,13,11,7,5] 1952 :=
  c 17 3500518265080139362192932981797684982423583079348109071805808775563686579873627503245360574

theorem p83 : State [73,61,43,37,31,19,13,11,7,5] 1664 :=
  c 19 1135987802974830219895584328636604911150337367742641451740016302329350924145916379960704614935631857810748005290656283979710

theorem p84 : State [194101,131071,13183,8191,191,103,61,43,37,31,19,13,11,7,5] 194102 :=
  c 30 32218483701270546164162773017926373737980991446912921509102793303431704316082927561953538400778641740107054526

theorem p85 : State [262111,131071,13183,8191,191,103,61,43,37,31,19,13,11,7,5] 262112 :=
  c 46 15528140072505296292545946842282160452440059806697664552533368408800635901998267754127998086716358095831846127791902754259524045764758950947941157221229240475919961990453334073270145879539029159368711416921607738990244482935378954611129674987189144677744425243203763519882871800328146345631514029437158979654711433916763224328350333026208360287571637823262366780381599681560083294012870041550237243137189939759897387645909075551995782035614910486290692637571128948154737315004590707159849483784301087760719457122305012885016074173807281410675378955200562736699607659319333504733385947108917832531023970199599670679033841760036939537394125217980497971650735313159182031706445184933743144014963671080396946714059012304830

theorem p86 : State [8191,191,103,61,43,37,31,19,13,11,7,5] 13184 :=
  c 19 9758061013425850937773750457259265572615027304571168693938002741876290442797657236195322191721055747545104983294570388453789661917118

theorem p87 : State [191,103,61,43,37,31,19,13,11,7,5] 7622 :=
  j 8191 (flexSplit (j 13183 (flexSplit (j 72223 (flexSplit (c 17 169693194523362879161896851529945097024386878967316737982) (j 131071 (flexSplit (j 194101 (flexSplit p84 (j 262111 (flexSplit p85 (c 11 2125243020458969132814823358))))) (c 13 74848492799112795811854983172193045442494))))) p86)) (c 5 3596222))

theorem p88 : State [487,383,103,61,43,37,31,19,13,11,7,5] 488 :=
  c 25 165851377531770668959667518790126869102340861908109238377876223025824448016444135060518563599300343451880891124391311504256666211405191291472240125257342696416929276932585918674342036966596013950567005292105189808443894209963625326929620311007858958065038029939465693219650896425453085510422234004177689253285832945598

theorem p89 : State [3181,1951,1531,823,383,103,61,43,37,31,19,13,11,7,5] 3182 :=
  c 44 216416839248315150215625893248774029357290625841999479211221041692177793797861185296334301456092610232431423374893983644859173863109927817264635464143300865329962724821945855721369154447796971179518721269448680223322522049990637455284133908567936419063331705861513701494343619601639350732741934533083874130262825151443715730094382236678875821554369089155415458762143313502098498368872557210773343886672672440337966307646575140108825881868799737488582714845797514340376417719183155936440273269452889737807684264396702386786881311690054984322822010345295198658435961410842488355865407873426664258267688463140399083454

theorem p90 : State [1951,1531,823,383,103,61,43,37,31,19,13,11,7,5] 3182 :=
  c 32 45983756472882652929484045361065339398831304858311202649474695215995441404470954073413502389064009759138038235443318687827555340948726604113734059935133630

theorem p91 : State [3181,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 3182 :=
  c 57 96104747601784803398702652466954273843577090166607086820270209842093194284539694232019124252688437045043293017328744810646763788787940927902165723346409248233548738250965740739351671520538231506646395144229135289896554064988100528230585652497829002285382781237716458387588486137392431539583030212371980878811300259873716456304368773354018228551631763227637692228953871809373074033439779206211408608507524935762923757702328339393494030699118083610059483145446957474768864211660571191737787514789688330819607757365069268354822031893302747837574162053937237031159591444043653717363441876509612540686270

theorem p92 : State [4513,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 4514 :=
  c 29 42916205238587968297736269577365985415093163497951061527430540889057676675691403126977820177438429584120972974391006501780448332409647506938355646

theorem p93 : State [16381,12241,8191,6121,5503,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 16382 :=
  c 41 2262797496766136148757161557378308018230725924909108315368940952689597605172256520093631708300162953249494974914618444275963228781734201576306958291206228794432558703764147081779321510353601911654319468353906459278039012381289051422585775350285677966452107016576216332900288908833627700032975105982

theorem p94 : State [24481,12241,8191,6121,5503,3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 24482 :=
  c 49 115841300505832775113015275621867500238542113292939657976109984392788654682494919512920168871728329073245684584050369304950974806264231946903679449313375272538437084747087950056017508611430323292120141743788146655943155837345387320501343899291077881214768858851563112481842381674241018657900618959569218103778896402523421025727765781732461016316729829578623257573045027756642993027137354285476115120510319908029348766117484278006504773951588860058877054118320225536363450670910026595887383971219058535753854258432481051916964705150004848319061437079929638258007412778700713265880045624281455848993323141580302833788028950978012201280215288609259957179726453520065841049970216529424620616158367220248466899595198

theorem p95 : State [3061,1531,823,383,103,61,43,37,31,19,13,11,7,5] 5503 :=
  flexSplit (j 6121 (flexSplit (j 8191 (flexSplit (j 12241 (flexSplit (j 16381 (flexSplit p93 (j 24481 (flexSplit p94 (c 9 33239545227537384658956222))))) (c 7 14742450110))) (c 5 3596222))) (c 3 7038))) (c 13 64920680593052713873342)

theorem p96 : State [823,383,103,61,43,37,31,19,13,11,7,5] 1531 :=
  flexSplit (j 1951 (flexSplit (j 3061 (flexSplit (c 17 10764032692366974972263221736023582530140602421701167017918) (j 3181 (flexSplit p89 p90)))) (j 3061 (flexSplit (j 3181 (flexSplit p91 (j 4513 (flexSplit p92 (j 5503 p95))))) (c 9 33239390914189972955983806))))) (c 9 483696767135678)

theorem p97 : State [103,61,43,37,31,19,13,11,7,5] 384 :=
  c 21 3500518236915457559549652287401819146886282484454358544333473943542566031274818449515966398

theorem p98 : State [103,61,43,37,31,19,13,11,7,5] 191 :=
  flexSplit (j 5503 (flexSplit (c 18 193907945387962564482257322333595645121445923703615133990784540898420845502) (j 7621 (flexSplit (c 13 69708055133904327841473418198462) p87)))) (j 257 (flexSplit (c 17 106602023916748633880639517716253489637494287877828283974019820475419661600904777265086) (j 383 (flexSplit (j 487 (flexSplit p88 (j 823 (flexSplit (j 1531 p96) (c 23 2820971877813230139411976626631808660479961786091669345516908478))))) p97))))

theorem p99 : State [191,127,61,43,37,31,19,13,11,7,5] 192 :=
  c 20 3500532685515235837951694031358074280134845498384160438923726386120751628710138098107514358

theorem p100 : State [257,127,61,43,37,31,19,13,11,7,5] 258 :=
  c 48 17187465667098239931421492980183137763650138289234783109230193733780163795148456357297489034033151250595925893681309721383016256765480137061138822234514224699149851267854459661478573066269502292599610486766168411542138285426195327564067598469660269146709843947130635711075877984640529059817380628974893261785915388146193481123190825238649537790304331899753900056949248562162894385428756831922334809707072849145614931281444591219094830478534497145242333329973880733608383448692340563224096430812499532073839608039979478031079995246869773904011004330505304548033482491802761439806985759872774475420117002418574253954127820681389212710977813577150

theorem p101 : State [3061,1663,1531,487,383,127,61,43,37,31,19,13,11,7,5] 3062 :=
  c 57 15515162548160485546275177909238535195306225313432265099629087213884463078877098089288353274239999666504339063308976233500835315327153688562072671411273877860571367365828490077421535319225475796518254683091757338068181387233858325832955111169270819195822827887944454528327708774456386294318487330190526809500919166456456894552376007578233626139948842308797572955119951018524719806051834547781866337960617819792636256107945208948388720295797268786115083644481545169103803486381709470093314965718154951757458541164708544784988634797600553838412468936113070299765824791503671214792073513155733568551612347581160750120842561137948004444771864240906644788693427957016255428328077912648835552324368274918921044806135604572094

theorem p102 : State [383,127,61,43,37,31,19,13,11,7,5] 384 :=
  j 487 (flexSplit (j 975 (j 1117 (flexSplit (c 28 6352263530885932995634795220647626854879757098084817728249987562786334877413310) (j 1531 (flexSplit (j 1663 (flexSplit (j 3061 (flexSplit p101 (c 4 56254))) (c 19 5143570495779225212835452790041580157027271248179134))) (c 3 7038)))))) (c 9 117943561206))

theorem p103 : State [61,43,37,31,19,13,11,7,5] 74 :=
  j 103 (flexSplit (j 191 p98) (j 127 (flexSplit (j 191 (flexSplit p99 (j 257 (flexSplit p100 (j 311 (flexSplit (c 4 56254) (j 383 (flexSplit p102 (c 13 146189066065969274334790412380151967678))))))))) (c 9 944724704638))))

theorem p104 : State [4127,127,103,73,43,37,31,19,13,11,7,5] 4128 :=
  c 26 773109647615962742065482566552254778468391208429291880115532839750496217089186276012265557977440045390201982791442219511758943502952662990088875034132343339056510

theorem p105 : State [4943,127,103,73,43,37,31,19,13,11,7,5] 4944 :=
  c 30 7656511112412705813839263808696715227610197943981052505485552859602089234656595021091878801839562981007242565943931431587368048223755560412511269275411074263567890574319506662700454598143934

theorem p106 : State [131071,18541,5503,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 33 2059906599753696281031130639392143623052697647593175434319949595470015853940306857329164151869638513069524695379606515315827040305769453291270874079061843368164615390899473511741242969258804483800744809377163278511691022307011766339482916404925168005010692388653976853693922399947757790489343115982331148755042695320275091080709143056851384339982475350645168696753680900697035018746905698271910122600117975158510276054412568129053762767194145687742788809747076585484665431431728203884965528510227071329614838951825580028528699725189935166180770672574

theorem p107 : State [18541,5503,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 25 526151437267891794923809851380997002994277359698860516880585884372089962181179316602549569654634869772049862146592692899138325800040503419210413196064479130771681586266675096373252127637389412465897406

theorem p108 : State [26161,5503,127,103,73,43,37,31,19,13,11,7,5] 26162 :=
  c 32 145386151365817212038057707493293829682213811570062790788466757776554147016915483159461792613954360082153186096935244141529682278344641502826683461989184589907097705320175421577779470187910140931345154713236499913679804121286427568843769540423084605698783099682636188500954527282588818225068966942172780737989876645245334106096337984338281923746860318235726237192533887865803472291235451260130810048580307543286686798262358460616149202414963696235648777705206436400714724667326

theorem p109 : State [5503,127,103,73,43,37,31,19,13,11,7,5] 26162 :=
  c 29 28370029375200842752487579464482019474947380146660705031915843173567253273470886438848573224401082232768899782290853890741056484215921504380429068900704368808587633873795870887367932174780008595183486368093044705389877879847953844340166255245721400701073870913378447294

theorem p110 : State [6428671,524287,131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 6428672 :=
  c 19 624512999899526437825329990375121257795247796791029643356230099558542934803316650997341101468469301181492825344034122820543371550650302

theorem p111 : State [524287,131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 6428672 :=
  c 29 12559590807461681347997846689148127853860373141804503890154544148501478157203716550809619353598695610861758600600937969114309150559769536215032407091346884027182177793339714352535608866639339064936537329898606779575032892672017539039813215309841831975637679763363180714751458477824164516298079799427002306624141727269667290760510959743787807588533275716308725986025941904794686373865832416922724974906122701273928600465528769151685189198011902225851254361485168386898663797771312478391367546325912521419709654071911389861864772911710744257687007110460597931838767385467488724475924593505363258008028075376590056380869688294126191406223995591961206825498455341991302685211147017865341108187070

theorem p112 : State [131071,13183,6143,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 22 1406278993695194291581514988687023236913609739330334626481668671630962801817112825824757078628886540213444683331991433110296640830238683569472640348094

theorem p113 : State [13183,6143,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 24 3911849228595100116678826035368544272109837068038334781517574801427094023666363378687535150059249112099606831600817468140779654492268016699503106275037704816492856610496129139365996727405113278

theorem p114 : State [18541,6143,127,103,73,43,37,31,19,13,11,7,5] 18542 :=
  c 36 250358219166785222592075654704362345905798563121086174056753599186323204435475448717343367933139030493739893768239756849654031419027217430063743874457483987467984288581509466946847199566166224374

theorem p115 : State [6143,127,103,73,43,37,31,19,13,11,7,5] 18542 :=
  c 34 18999206664783378008815511030007126358174696621019444428215263360466616860532667106172133939793759771191256620310494474211927142919736306066257414967925715674367990235798656062280535081691172672600874152363435190328802589927350190302717300988244496100739991640936776484603805030270192877596030685598919154080508783868722403567604135514354955706774772861369139101816863066909332854679675073575095372713758255876488434820910544781217163182689928634334278052675712733840407236666629735731332153234474932594887716121780411031843477095188488876536240930010137200724465676222

theorem p116 : State [12553,6277,127,103,73,43,37,31,19,13,11,7,5] 12554 :=
  c 44 640938866549195988498570109630661475540558345128784378617898241766368643591786335076897993104889638196736306466396331338153994352394868357504879857655939161350523222301102462861245498927454002849309229196899632901004264996303285886085668081417740576079009659520800791063949981676783896655814611447526742370672705546428730407935267713621444753631570393158991256933247444526206046557638431460940282180575828664750894710976010653608461852878414462982761768776847943774783129080405743917068222

theorem p117 : State [6277,127,103,73,43,37,31,19,13,11,7,5] 12554 :=
  c 31 13704686947882247073156792518844883272674691620647184502115606919844474735495098758883915513410824185796746586893397651302170797202697881299814891911537384115826380285598585438757660183226832013005378502678601593191648688039036427162453809754342539124442187573666144986526818703681124923529098668849314115149638941280676070095921502240935787040065655951440646380531118350843180597737443307534579453396215880868628164062308054851494898036670

theorem p118 : State [9343,7873,127,103,73,43,37,31,19,13,11,7,5] 9344 :=
  c 43 4980527991533221365945297332903088045355274551920432500840639566723185924692001554158953515078763841222725557561816163350294404923100190456470054575457201122258117770261232534048532024729068088480270256928708985439599998740507974242311564180581420499050022571012408687767265449809705660456047473376387972884390533522079458921418655805615784336315122317516824091560507634246103030389178638324244264003414569189346576165670000208702798983739340584111450193105627004629201508251264779055593519507287323493940595621152685753202142213237126352353181248177350707116680834388062142

theorem p119 : State [7873,127,103,73,43,37,31,19,13,11,7,5] 9344 :=
  c 31 939788652541539273455464281576635864354209907248747450794364119239420162173368554011098086729017034761387200361121094783897001812762403588085220597304610565026466365787976320503696295921165378535028655854741029713806818901082971481300952071639237435348351580725524582808990495072345890297752574261131461345841426572323779743341172714151298420096164013287632872735037625861801743193793047900408017245004236221170444351692393947805009133267545090912190

theorem p120 : State [524287,63487,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008 :=
  c 43 100476726461278576890986833403743790994225684689284225002697838889326986573618281481477258347058056507141514071846035191705089586686308903867193153998699908694878156977196794375426737195664220945395359403881355536940598937600187258241393880949929495711163671508898077447889229980872538925831099320669882716430337729966394894917287878636022680800968367493185565857732370585077942290221117062898840641428143240093794308448303309553038685424056913918516749563290628529756454048502542876621737148710089613303749928333548303277940629572141012532740401610428702965809360523273947527294706881395529148603780246820947583182579184257755764206247486013996941545129847068300457796173803727003051630755262

theorem p121 : State [63487,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 23 394995622397707903920436976222707737708577228475320280181898486321304207633646155431370752479249340673812655915604306871288646359208123967988849518171964698735144894

theorem p122 : State [79103,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 79104 :=
  c 26 19877428269671032925885783206810737583867974494025538080186231388798002395075117638990588996844825486828926697006097587851560863508285264362860913400812966500600270550124564605403515105804079301134976722822091566684575854526

theorem p123 : State [95231,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 95232 :=
  c 28 750948418800649849752075204665540066109519370445418596919378077788707205164912399639383370285827917536257668193090253934229784922444444271404070119501657001293473531623153406812009439649393664272417652856659205198796291568595388584164875216613310

theorem p124 : State [131063,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 131064 :=
  c 36 9993547015721197812901849008868752739046779409879855240286916750817875855400816110977452497937874350523765331642559073913668592191130676307647460760572287795330924367936646436789034948177833713066515415823621556881572209214105474479298365383279396514526225839353906766618609421902793691701762362336258375045389714498850047760678315241992013660050211728710192354612885099841992385375343160194824908639411413455745891011493069286750653988830080080459394781480879354207415666394959605362622

theorem p125 : State [156971,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 156972 :=
  c 23 395832343408220809480812024466238474759286626611869847332080760924271514682583441348943384097720191076071745303956849666220534482137794090085662322046961804633927614

theorem p126 : State [210943,195071,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 210944 :=
  c 22 19207635429941577536780140844182946942299973257650719180930554824079299590513088302412546462217937914695924394417760195974010731966

theorem p127 : State [253951,195071,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 40 2731563864429044159679962845780047759358436529818674073303401141666501222706368580831721124656032132218090389723028578056886892276699076666407525214894587038758672770793615754058704332544951253389567763392542250954917027242809699400494879348896315224158971514454629320913106725196103210005040605727034103951775159000646758782933114339708673001257213171895659308236018378797920701941334191685821329669875290340105341011105454741512831697173080350282138658397262482373210985664984012984951845902207181241395938868551274503161429540198580135394736986240223964898754864084755170779570601406

theorem p128 : State [195071,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 32 178082294027195640604913294849108896099134258826905073785369198804559296315546194587154737715654700397965993238451425444783263378353100909211648293763447338105440528080679724872562882904686871233147612886072118857862307218368043290543094454230171340980001333760708222061837410217819944754052944613370321541803701467771540598718

theorem p129 : State [33554167,8126431,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 33554168 :=
  c 31 356963564233742124347462413886604166658222129552898860789609683983413576836218451238856683244010657470755233988359723407873749429631487604968381213097425713921795590417476455225035221448924187557409344293358652558282636956044787231941342421107216338636403604962026536003557971179789793196287274506781854608003750456594423357722215050797587796996315063556836707952556394310881900134105837264992690811916257851628837607543575267796883409348940974253735273460798405792258326797547828416087641335721288731564233100306526291769804339568646566813491463200691996951316358146433233248322177383259298148785763799326585004206768665387805117174040727296422322602683790229644221743162453950

theorem p130 : State [8126431,4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 33554168 :=
  c 17 27945080018486071292888918652243533015681271935252965015619355255663562615961129258086821822

theorem p131 : State [4194271,3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 8126432 :=
  c 21 163367120733193461442152379057795902639771224922005048905239091213987789334630837399956852315642368574593763117171431135142628210162278559678

theorem p132 : State [3145327,524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 30 124650768953998999603851084408962148619376229326071652047318929906514659889654966983353987213116476415539813391583990249329129447360173047397048462459677575130474939047314831592778548225891135561947610572222696825814556565833990293758008502226678883249385248587014134515696567840702

theorem p133 : State [524287,253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3145328 :=
  c 30 357324852990311248499902746690416829795461227269844550870696032811816975242728010837236318196073945776601029776070120087603820415605240834678592360915841848718439761556019307045146095571948306132478779030583148900875752545061982083980455870

theorem p134 : State [253951,196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507901 :=
  flexSplit (c 18 195673889911829938082399087582648749369431737089239333743687145014970777078) (j 524287 (flexSplit (j 2789585 (j 3145327 (flexSplit (j 4194271 (flexSplit (j 7698631 (flexSplit (c 19 3282001703126867238908641630258479665776900456373256113494697834013429624746012606) (j 8126431 (flexSplit (j 33554167 (flexSplit p129 p130)) p131)))) p132)) p133))) (c 12 9418886160809647981248723736918816161214)))

theorem p135 : State [196583,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 37 358081587974876866629548872636760107036632767907459277899628894645121062583287259422775115102766146346875635414272709798302777703671770120745277002948665574951736025600682719025561359470727818639576642606556815339056291233400972659362885566

theorem p136 : State [507901,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902 :=
  c 30 13622291614714910663711715944223991044888784283131465581026345207663672659085288922916957490126922359265523067816787821930985549992791535923619136448616769077346746141920891949504071880922329540743028286262018560030973128637054505815230379916650800734608775966654

theorem p137 : State [11184127,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 11184128 :=
  c 19 2066376878195222704533805942380444793094917028956282836790888997075632953141478338421176249890686033775619207102

theorem p138 : State [12189647,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12189648 :=
  c 27 65630212608618243502643918155703926833134008444599411314092549109695759942176171251064379084260103775592129818439968195300581671198043607977398647755947090707053326937838320780543348767526337434844606

theorem p139 : State [12855967,1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968 :=
  c 34 26421648685072812992489713192294407324239478866050952628523281429582435758591967921351817552369242236480641567678385620389313470848967624561355056949562052256191563559368220683904738888231618709367870527352427208639256271200473847129883454456278470190647996350

theorem p140 : State [1048447,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968 :=
  c 34 1569948844348428461269228026254991843493853537057305446866407180198329971269980905810908909852590645783835256072165314574342406988906141102508964692905537070840209037652970461195244036797904112023961722222523315018621070346838710396794120671599628005332261944484573521355906709604433597767805599569899870058340330511615081886252943992578015702780837214195739631421511109626069060763658683635482853673971321859723737004265468162907201117321715159742541199600894404472160274989112476314332228123018745760342172635087052729921206281174982744166728011392321028209286509193285035606588492048567646044770681212188415776013395239892985185461152945297411365311213925523245892409015979388249396998078

theorem p141 : State [11184127,1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 11184128 :=
  c 18 11325775478836853058106759431414260423871995065258163436641183990361481480452010205803075951346058125621565551065171777135853598084897071445630976257982

theorem p142 : State [12189647,1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12189648 :=
  c 30 104899082787518521053026719256700002877733863344939412997868220813702907492675255617100032576686106030945912581901116194632545886112060796770530169418159891411579999766481837739379076740661893189469802179293959000857237354594760710345433967424207017439660579467774439627577495177796826436446288537345910337001514525893713458029379677988640163360702

theorem p143 : State [1048573,524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12189648 :=
  c 38 52962276525168612333977411442474360459867259736722479765701691327932947159212805792581484263722515047471735033510408946739189380951025786813421820818104641942618148461058460319126804219571169523151096497970496613400809938228740093565820681143909268143723929357646435060484325098538942656220732133731327416287881791159250952254496626008941380775262982706264145211355719194912196021503904092495876140632765705047611272369008068880424739680252394655185903900080507567656917210215456069016628934137906416782510378802868291712881728626356341358098163979800397607942480825180406875845367859794361430717140232887332798

theorem p144 : State [524287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574 :=
  c 30 12397560813193619621948973340773978244601736559184507254435552702264333495635286287009327588853513146611488666560916494552113588521263472680227933157421016848370249739511515220944706855729852804357182994289884708243547645592230363360606294007837529871213853622104480147206092120626827263521918640457692548092967584701147366785717378674058363082091628237432749469963559916916517930047620546309701495260316379783826527664171231069521579666810568055331656280413243824524251382196089190456265828729043315791184638242750

theorem p145 : State [699007,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008 :=
  c 33 1326816530655367283569737441686836170136690022921129033219927141047655874015953975774434763161245798116340997089393336053820620608384304690753639653031827833105662485877823348675543102935227108627005133523916225638144927244353433409021086500294227928839902202105515141583853661881331344392363053809776422406093937569726

theorem p146 : State [780287,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 780288 :=
  c 21 915427412796700446048909540324651612782392468124672038205130957828382396321950322500582156005310

theorem p147 : State [786431,253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 786432 :=
  c 22 25506028267836604463196822236667355635640469241285294520265017093729346517427056752404144510086161275126109155913024755027136135773550860980674091260959083714632740798

theorem p148 : State [253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 786432 :=
  c 42 1305620918798506783153072235728825751647214974024182687729039080141863037967658009412284048079330775771340177032126613146644132972057708939565136527031863639364212336224212587906648194938910367258695209312527619792736331278310237800975581837045819124108747433455926747569860455182783638251435053735170267124612993821619240223951634489414053628881639574329453262148589590983303897298181685031013397936112153052884727311490557071427964115653023603561276439884260179511329418994069389529729994388214690560589809018729379306553038818995038502231413165048890865600487800186152664428478

theorem p149 : State [253951,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524287 :=
  flexSplit (j 1048447 (flexSplit (j 11184127 (flexSplit p137 (j 12189647 (flexSplit p138 (j 12855967 (flexSplit p139 p140)))))) (j 1048573 (flexSplit (j 11184127 (flexSplit p141 (j 12189647 (flexSplit p142 p143)))) p144)))) (j 528383 (flexSplit (c 17 86969091256805176022780612835807435516789256791454639943614) (j 699007 (flexSplit p145 (j 780287 (flexSplit p146 (j 786431 (flexSplit p147 p148))))))))

theorem p150 : State [524221,262111,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222 :=
  c 19 34909388492128427496949489900062681821966684042019582680468495288485660503516410197479978307292732830089775219354598846

theorem p151 : State [262111,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222 :=
  c 33 14907555551356614721326576645443752220502148201065414251321388637198573870507550926806339473592430290442722771351962794767381081161567271951997116916231267518081896472254791061949353384658706765506527624251370632939959264812048356798655813149834237810313109494628360224247516963958945670138010246710519673318451096399909453128583137917101978980993670524132783033230476912478852734936833349797529238152917660407483325911321766966775342849402206805642564397660180636464073253783772618500084808853045572300777962252454566468238161237704835703548911013053284737902220304627711620640929064024969276459411178743446884795397156106174

theorem p152 : State [338581,210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 338582 :=
  c 32 430026047811320095207495466794676468432097337467720579097830956744719108046333354735767101503762069651771318133591325265487631506575313723485464194580066083345004431713822783105786006302967597555086448052208962720401149132281186810911855886643911742834528254133869305485637340508063987683276495304802940300456132491398961284563632619742827082183307198

theorem p153 : State [210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 338582 :=
  c 36 24162914229309541285773580049151575170143562999080798595462094881862169575746742643114353879756447403819335439289936680379966251245754622748647901863517609112826547986227260612674678354171111998527157576195295141181414930233644563922972332602512009015910248771571248192842789738168940611175835032751212637453021897115849134053627442135557429660657042496918359126796758951597108765059461351553060889935557813759196623599984754355960209884045760465048769214418108498078033776126954076908945609047332686269312135102

theorem p154 : State [210943,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253951 :=
  flexSplit (j 507901 (flexSplit p136 (j 524287 p149))) (j 262111 (flexSplit (j 338581 (flexSplit (c 11 64920685378658818289598) (j 524221 (flexSplit p150 p151)))) (j 262127 (flexSplit (c 15 740539316020174727292049936504151082202632630321906690792797467570110) (j 338581 (flexSplit p152 p153))))))

theorem p155 : State [54001663,524221,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001664 :=
  c 37 430576570494731830966446908461064665383515785263695437152794974339580230483723307304653653470841593492161819839791566098863636296426017527032041594510707604389250678604143378293885187691540521042482567656787865133985904874973721768162991935018263174300853310174077304961994972241771268781652333869401944252073454567049643301641323401471872007411592638

theorem p156 : State [524221,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001664 :=
  c 43 1943502542230277814807191828386684623980861300446690208682918649203628623698713461662277143771246161427311926071862843306665799334767512048017189905475130867093883864130333987974209818818453498038906236506321559922305524890018154622846604533467447525142777679076120007370892370772749312220090499814136770086143827862380593438158902722596976587267136783497927798902680200834072805840197368726997919580063670853049071175375750678815828085527108118816751438702830362930209130250760488330588835443746614676991903742862102937303063467172015618909164677406776453168776544663063560023329046333142674843136217760205533675601722772821374862297571953801047863243449727224737089088319705956663111462744778390830714480586525503422

theorem p157 : State [799014911,54001663,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 799014912 :=
  c 18 9758061262734186533528931955207399620965530907362289043547403159370406997229952567937416627738430988067397668840153557717324100763070

theorem p158 : State [805304831,54001663,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 805304832 :=
  c 28 347816983723124254368271229051969334399386040126501670653523147898419556204289713264148343882170693890132584229779842702940818085793147085103306784606210831807893052984507386271965240175407967282640199862193364252276392863999350827627486871964420226398520737848387479909422867541408165029195669134482654473219835387826663358

theorem p159 : State [54001663,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 805304832 :=
  c 33 26766966695083335363804669617338376116359110934247447689500127222136389024235388821708115214742292839125181253574726260258633972806270001501753745886306575993885333985103734475184460461127844291176158938736353942494654657817372040293184179053632541875004743338924034263326199482065447364815877099805054749291314789131250900977003903069756899971908841909768441925594215933085750863880634529982983360202921417992126672987491750169284438974

theorem p160 : State [205695487,67108351,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 205695488 :=
  c 23 46081140267689819486048826356123338284333278336918677341726011813915306330982430714818185658205177793414229923562757618375406118360917039375606666623643582

theorem p161 : State [67108351,524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 270532092 :=
  c 45 411552671578904374411287921400636407550472569950285088502615409499154896924745165077150048635111589178839735301994709074650620098444974274860961051456564944333498383829716486065816975061353299444918927473190249971809179649736070471954259633154970456652367408555907366144299968948853446725662150783777872423053408159437955430317466335976086903545087667971074398245419769819484351380172120405459420543136542203355420806142219137617761902258655283042703914196380999223854588881108777953908082450900507885911674074564329294723049231936262806431141883001883894272298502337963510999024098929528654041698962682571505445354276315056976970752966604853110295100899259291317366495796845498075492080009605054

theorem p162 : State [524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 67108352 :=
  c 31 8437377500626606912966905923319150701896329102147917036954693701625583375257949376499226086616579905874690936331535240639870793614742662643432954193956509235928453559112246761182307975947166824665233200138214527883661543955179537805418187364575300524225561690694398476205082470058900127701020901925821049327028930934901091854099530422921791957405630033970263941148546256406085067916481655989438167865294585765183795953397175170884466787279649695503330856572007920118100581722799522041142547719454242802766112750253691355949191084068662967805401563393982

theorem p163 : State [524287,507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001663 :=
  flexSplit (j 798914327 (flexSplit (c 10 1013127233262134459838) (j 799013387 (flexSplit (c 10 33197635679383249013669310) (j 799014911 (flexSplit p157 (j 805304831 (flexSplit p158 p159)))))))) (j 67108351 (flexSplit (j 205695487 (flexSplit p160 (j 270532091 (flexSplit (c 13 1086891627830229023826451594742) p161)))) p162))

theorem p164 : State [507901,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 30 84916255793203529664756098856452926644366608704361768093940081017499164804430625047759835499581785949038584603864460368889556979396763419713484366980308203791121987307897645846021714784436152870725574626097621951329729188999519542540471858078893526449968834827315251814892154793152679898633463961890131475592215225167806

theorem p165 : State [12855967,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 12855968 :=
  c 28 2218720802543256596220062321755637391671917114919888601008814131370707055616448394557096272153913184959417152856357531582

theorem p166 : State [54001663,16777183,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001664 :=
  c 30 347383939182228422047655895836071609459147279627424165074485985782147350598359629204356792733507419497110498585008357847495031512015875211894443911575444976457842513235240140505603781556663080306302413190709682860881407697950077752549362113445316813266674490765371252049946468640330905283189754873431609777260436553444326846

theorem p167 : State [16777183,524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 54001664 :=
  c 41 141555704801557067721874422105080855032747983124758808532146088984097698322559686193261469243460605215456096818477195920376765472768975822360137807918145228015418109736697196014364363100037449288803991227474460837805706261706732705667618504335905398091114872627774812801199244319864698953588208020592292591610570108577984253618527369373849448643049989145676559264221355836785118953687422276044769245995043965585046809369574040313418913830052732207729848834764196156427042138952302881760121383943344083094198432320283621069549728546527955106833703789998754230206

theorem p168 : State [524287,524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 16777184 :=
  c 36 15117550585129260609124749634708002526546496731105799769442993526717905064795819618664913899822812917400848553784717030105069072171407600633184130950702658594498022973614546484157745561185174078878305323727192995011695412692505765392363671703666226885599155133036750616772654352688801272022582722045342496448336127169120317940885841729410908948138596825134628794302

theorem p169 : State [524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 37 509477530430429743008825276959310436257837847472888928972975815633595428548716249116491046274518760809028682480467187394366982581894713186518461678340326455388597694272800661743446186367076560611237175353440047129590874192135313863966578111378852488065132170367952735719562118145813968985210975258933888596830678695246029412209320402371496263280215380166746721930661871125014776112028122729736991386530204518246313585689127872582290931141494370551412401408239930854399144143887092644853322698404605953063284950546468458500653449241909034585482652239430020238564020075151840908326616016024646911550377147839944348734252761811375496147287408273475441973706597908385744472394445595945615542243406056513154932998609406009507262

theorem p170 : State [524221,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524287 :=
  flexSplit (j 12855967 (flexSplit p165 (j 13605887 (flexSplit (c 5 450038) (j 16776191 (flexSplit (c 13 33206924608002599877041598) (j 16777183 (flexSplit (j 49938431 (flexSplit (c 10 4182761149424792369557438) (j 54001663 (flexSplit p166 p167)))) p168)))))))) p169

theorem p171 : State [528383,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 528384 :=
  c 26 128454939574350438691474327502856619304395130416297330160829131014714873765928856699618632113763979708933032933204483239153898642954334062074783709584246394940260429904859206569203301500193729146814

theorem p172 : State [566911,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912 :=
  c 39 1798673497078462440943378208085241351559044105087305874421289309130265272373160402729598712307290408562633925063399159500736665067919420099234600837985293256587921810054841954164178020675863226605117461721493203947238347438988175374056427584416980366783504770945486951072180768374027117338412300160855544637157971633267838042844049133744455754505604903449494819674919745927043012527309282126897106822227299321101409494735348068115446605741069869169093386462873888228833882017292575229678884448000259751100360193758486175566960259006

theorem p173 : State [3145721,699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3145722 :=
  c 21 917655674958283777603077328675102542905573069376410506741489237020518273211556070071139481648574

theorem p174 : State [3587711,699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3587712 :=
  c 29 163367126302295496659522754500458718383787770433981371494225997245603831432124396022786728094788317168557018403887112973851365486271372455870

theorem p175 : State [699007,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 3587712 :=
  c 36 24530336691648554591773547971586706433571599271631472305482248855561207446877277432143448074871361866056388068532206418272468053196199956932062861248867367108576069965525176631603987102170484536812529007359184022600151513837000147462537697589338269947304110108513777990050664434372920368663080207725846640205129839896154467646653815605628838465216155563533198289916937637921697395620803584986700181745831210358444597384321726549985839889721878799648042656801007975449767110300118631106538685568646566449687194808404883946290267987419612293657577656605019966816015615174137981095490617248633550155549375434849412349004228380893207807985957234416215360369835646717706771568052103303944466366

theorem p176 : State [786431,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 786432 :=
  c 30 22868790591379919903993775788186677106909518545272292873537181074492684595468683547544658027985001830651960098697902040755807834446630580945300492423660403028963628544583755064407005838307413583720397182870203814006540782092022489536314441206

theorem p177 : State [803497,524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 803498 :=
  c 34 128454940739348809815135274110828860277805507325165636119109538659243811708300931231827019799047689731028498648685630116171008014085137767109249675972888260365650399044414885599304632768473815809526

theorem p178 : State [524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 803498 :=
  c 35 13854402585802486552260213678307425429042463311605338216791839083115814342363082935611464228274641685942817974473799987450564504327723241933818043526484605440822404483952958143286888415956298334813004322988558901706542009831522485958532935697785526240778313353454190199393529400502209273460772748206954155490416230262606429953600872184861975989045153799996588909949750259104333750963434456348081927166803482957658124284163046243290716502691259658012611365352911703278147177544131930369581685278093270060450007901843625967967241189364787169468736350624752252914281291576969455535771604776249141120599159462066634325438

theorem p179 : State [524287,262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912 :=
  j 699007 (flexSplit (j 3047411 (flexSplit (c 8 126530842502656651198) (j 3145721 (flexSplit p173 (j 3587711 (flexSplit p174 p175)))))) (j 780287 (flexSplit (c 15 1255749330965154552925758720044492051794708364790) (j 786431 (flexSplit p176 (j 803497 (flexSplit p177 p178)))))))

theorem p180 : State [262111,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507901 :=
  flexSplit (j 524221 (flexSplit (j 54001663 (flexSplit p155 p156)) (j 524287 (flexSplit (j 54001663 p163) p164)))) (j 524221 (flexSplit (j 524287 p170) (j 524287 (flexSplit (j 528383 (flexSplit p171 (j 566911 (flexSplit p172 p179)))) (c 16 11663078676686141186546848633203216329238082431639568387458572479422)))))

theorem p181 : State [262127,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262128 :=
  c 35 34477170947648666446430618316838792653067526117520137781193488849113083154342818998713023992216143766637122878767031627507543981202636699942552015256994608443352944595911382526094724871633751335609014886631555258214031579125738526759380534639338707784282243751998271770066715559247990445343479319279945446653461715294765565763126475828828588703226961956888400054925552807884201433084693826218321422871217892578106356135623927588059168664465366355731725504210344368878380575023705781092577564552364063643532362545363038334426440548683749634390378321635176382

theorem p182 : State [528383,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 528384 :=
  c 44 613075832071594133278403042817022755863436809383895971293936160154914205960898845608286792894446707660992323479432026056491766942153526663976646224125878134939697622315331034907161402479849557029906946229739673514998555393411293855026936646941623658074283834052485515423075285830135932099549786658560439458087102026189642040278466846506448768270665632130146132041840242730654346263710728153984958

theorem p183 : State [566911,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 566912 :=
  c 33 46683814147779556587500930328416401597345219606957937315968657658273088609936085379748343986081439411458123767170613434103395840321521261631627238524386366402667766519256632506279641618921130122867765603341387262506026039575305205970628425246137737883752592239502972629074337269581539157663809648068644159776744431474353800849325502

theorem p184 : State [896927,699007,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 896928 :=
  c 23 42825711959976828501795378418257660175887472333649462608314301912873241958975263503022551371952562992707598322135142481476638487670636528942182334

theorem p185 : State [699007,524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 896928 :=
  c 38 1401918081388983903747221658051763543801773262938993398964068486264747780517102548476002271445639615721174957593936953845390721855307935969846138132158831560375878272564058435187138331223859910868959400461705991712858800748985993661271368830842896488337946892138006788135109130435853482878706368344836545842007827283818384374782498293949280412192910850767070886618920805491551403819560954325817091846313282136286026174460137818396070438683173034199260933793033439778638564636943782101134380242077019160089659890117948033897014243145940046565601337782509491552182287958246780586775451267006

theorem p186 : State [524287,507901,253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 699008 :=
  c 31 10444924238498541490687412274861965683330447505532486445053431140798076200145659781067211676213072808582634506633784240252299308982423592863259518645267351773497030781948947940662620650610979752760922209802269341097823456471604202591509163239773488951881074018014431633019774583049301240589548188821363113614697757782371699731601580708165331249091019872719361122094751430035138735744761945451252839349748630443146303346304903672821474519038349222939337256896510042655229968347610844287241450507681019827302299712781452347040793357483841556226507486267260771657071202872847715004350

theorem p187 : State [253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 507902 :=
  c 38 21904684345388655660136092858328251592512448033180807043046476426935158344463760663468203817258975538291940746957759372192462132962683484293449428773189360717378091204942854719034437429783632984892555171635719826628889133820220300843905434906074727101126660830644697149649357735515887468285135137976615301641290836058382985394597370248998745683319382531433646771442504697629640554580176940694142450046874820017996850023745350270575986106926893119297697965900478594747336908472082944964522703669387156339251377610705725468722353503069136275469180011584997707925531563866139814030286254014

theorem p188 : State [253951,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262128 :=
  j 507901 (flexSplit (j 524287 (flexSplit (j 528383 (flexSplit p182 (j 566911 (flexSplit p183 (j 699007 (flexSplit (j 786431 (flexSplit (c 22 208207077992184162001279977283905616841976887612663164999703919206019332194954899390) (j 896927 (flexSplit p184 p185)))) p186)))))) (c 15 11582291078688752614778981912552809346609466344826628925233907362750))) p187)

theorem p189 : State [262127,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262128 :=
  c 27 2002336102459859685406744628943164126039594787388160353929181124944025248261129598420010543030549072857096759716293204743371295203318932770930376145913393496062841206570397794555528385509929250750

theorem p190 : State [338581,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 338582 :=
  c 31 11397238460784389205060614737412078618565545747394824092882997878782917671725084784350027572029942429171661937647212955650197271282074739216848120331662331554896105969571854449114661381458051728275928032605403080530557520196826942261179507739621152143028783050636175211742330369841379004330031000741287332967932016870383580606398

theorem p191 : State [524221,408703,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222 :=
  c 37 52962276499667617767016651284781760311777036188804225360850610998146072951148033923403673838483975419485651154337152559302693356282272323724355954164924113584271895648251713816633355513897028302338721098069017664989874715151540933708827612721396884909278261794969204792253145969856125266829295522975551907146363370443325237684873453116254627152281493840241838618281754716434996733839509689446248303836588627807741418491328450257812915206626498350980805828549585141270108860440075060350830115363543205405657582159482786776007490291491871573110080175198067295931008002114219828820816625455317541893735007249199038

theorem p192 : State [408703,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222 :=
  c 23 16530798226267326357614768443191986093810083247389756145985823625974899923579831768721187743562899697623684083646

theorem p193 : State [524221,262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222 :=
  c 37 170214194117716572753170038796946439701916754040552394344024432482461532871607893016047846356341674536372932798795096982962141195562077679294406613142543245823236233305124649750460673949087082900055098113338837399172432358333561256916145192514437831377008159739592632810677306106307990691064747518730320170304027673768962470286070417272108845033224991321358454870921078957825287615717240396162562757013025098286685490115440883555985790077691715025325982210956645048217285812403571338632506950469963163588535231256887422769358033761732534691384147677493420889865467083537510097762939431017717686448254251731736085814505514499943334650172748435431548899384583356174422503358

theorem p194 : State [262111,131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 524222 :=
  c 23 37224048665476768232086910991425205772572160430743883403581590324060873992712836913237774220156354628083729801643749838339895230

theorem p195 : State [131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262112 :=
  c 25 38823283874607860338698342138546131739702601059426871905260312852669459430930238683440574638224901784420660599360864084767010416714475132272214223584346334715510469629872702590154326700679532319973926779240842941486067646

theorem p196 : State [131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253951 :=
  flexSplit (j 262111 (flexSplit (j 262127 (flexSplit (c 13 8115089849876568047094) (j 507901 p180))) (j 262127 (flexSplit p181 p188)))) (j 262111 (flexSplit (j 262127 (flexSplit p189 (j 338581 (flexSplit p190 (j 408703 (flexSplit (j 524221 (flexSplit p191 p192)) (j 524221 (flexSplit p193 p194)))))))) p195))

theorem p197 : State [131071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 195071 :=
  flexSplit (j 210943 (flexSplit p126 (j 253951 (flexSplit p127 p128)))) (j 196583 (flexSplit (j 210943 (flexSplit (c 19 1554569181009707813782915586032662015952999776273284851754141408112611684286) (j 253951 (flexSplit (j 507901 p134) p135)))) (j 210943 (flexSplit (j 253951 p154) (j 253951 p196)))))

theorem p198 : State [156971,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 156972 :=
  c 24 541688299987280370928406289975592809990246668536696533447342092754161331293918738723448046323082350742504434961215422

theorem p199 : State [195071,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 195072 :=
  c 27 998181669706165115470016316106917497842583508539494433518977463480230745738082062419685090341057384325374498339421436167457805550655508322709439220735873233325298222309958404620592120435380932804265052325718198339053742626976822945987524420642256003616139587940014251364727186517950

theorem p200 : State [196583,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 196584 :=
  c 21 2214037341218659537952882753820368159806055350404566992865410922151893770969767895498845652875864921344431839022411411390

theorem p201 : State [262111,253951,210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262112 :=
  c 34 13485757833793399393381429002401256025979691450777333935451395356911446980758938715521348604853159942233091338113217317109472059934542850609113595227103905542731979694873250767002389370000308676854541774533986797430218086889168038822572284989968076178720763459762231315031981638058956758122395387780798458958608442554185651582023446023957566169917006627950186061343702758911425593274945573020271211606188968558423362344615153704017259000944466767326191588451807791468426054900114060735612168804484266667636526574182268473319562995441985735477781763179947061646466254348853158056916055951252833953734752195286387897560441291794428559370845461254442980986488138750016058579884819008227036587166004670398

theorem p202 : State [253951,210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 262112 :=
  c 25 250889589670545266853374644311294758270826324651000260471424488808485817208492333946755592681709878464680898980111971293478301555275172086496607372626987319683217472423683202879934952955619045310

theorem p203 : State [210943,9343,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 26 456363621395150776531626615537382138320187300990418545677000870829310343286813920456827521359538729985862210588019865739895996666779264595480767869662071377960017659053944114524188606

theorem p204 : State [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 210944 :=
  c 27 82307773975417561281362918751307318981332281762038559390729137583566538689797437716888013507256850428555384603787098267248767911952306954555147825862391512023980172390630628709823665772871657706307996066060038974874650681000247204748159963951758061349374141730664062748992173225685765988213996947844363254644594011115925070377828465051317700229694767779026733288665513088583230386542471940561813739663294

theorem p205 : State [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 131071 :=
  flexSplit (j 156971 (flexSplit p125 (j 195071 p197))) (j 156971 (flexSplit p198 (j 195071 (flexSplit p199 (j 196583 (flexSplit p200 (j 210943 (flexSplit (j 253951 (flexSplit (j 262111 (flexSplit p201 p202)) p203)) p204))))))))

theorem p206 : State [9343,8191,127,103,73,43,37,31,19,13,11,7,5] 63487 :=
  flexSplit (j 524287 (flexSplit (j 699007 (flexSplit (c 20 6822529301403337819976264451760344945964345543308838596222390905472666380863845919587774) p120)) p121)) (j 66047 (flexSplit (c 18 794146013164727023368618958715887150520241528540793120460058359124423331278782) (j 76631 (flexSplit (c 16 329186983147151965796158390124661664064447456585904062) (j 79103 (flexSplit p122 (j 95231 (flexSplit p123 (j 131063 (flexSplit p124 (j 131071 p205)))))))))))

theorem p207 : State [63487,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 63488 :=
  c 25 70469904196397274312453868626833199267078130245149717335404668989057202561125316680789209870279036262060633631532839232897093011739625841104361922605901907003467990846007015186701943421335027585821800610394046

theorem p208 : State [74167,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 74168 :=
  c 37 2625330862081908794258138854108904847691833544103484153489352546893024434546102511137993715987432340069195936713303775780004367714217139797698119409819726690856050573880236134468935538327932330407216962682449922189109430405038895272189917358379661132683402790867568226662226819653606598364639982095922945653152219993562368450360140624286631201564580072807987184259546185282778929493189850012000995838579784939492248238941416743583838267725669707808877814670235301049775953479817249030202453950

theorem p209 : State [100447,9887,8191,127,103,73,43,37,31,19,13,11,7,5] 100448 :=
  c 47 815136711588936611426194095965861080694566472996870263464510494263429652226359420016086815290611349353471614357838152281183097062900291503471079935298414515083538291871681476504536795207627846309873577349229221267736746666803865270633912745174435094602205095082622823555706403386817112038305723861565624860480790167836644740977864134164570593011150525372610490170608345742423743827425030110694231547850372301890757147483867811934142

theorem p210 : State [9887,8191,127,103,73,43,37,31,19,13,11,7,5] 100448 :=
  c 45 3058900800351366828777540970244149834897605479637509328288827977479269527166771663855914601008989871348908918039019621200795172651520620595639138719000122847158026033514087251674144716551631889587557376006296752055165368678679463859615192499344382950924728212042907552505291781693537454164732040440947864400992786475379077866113119961036008614613040651070829245605785533110384403634681739277759753013156811413245499150232356269559420935604001407575179147378277281310654558639881434356480450640289062895048369931247043182843543268818940277809990406475888629236819088911687331924213000866365468767975305838489746728427148330413384902550097272766782942181595265040855273034347581317565902782

theorem p211 : State [48767,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 48768 :=
  c 26 159022254888493855927707984638351068642821431686915925012027133354296936680959313006785004762606291015939033016608242563936846645784272188972983272863917627197490814541998711095222364973810679740796821682762930550075012382142

theorem p212 : State [63977,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 63978 :=
  c 43 37029558129743439098511210268234018766498313115164466817469138418292595910554464576959437148330822936881396857532769954966254220959701184045901035097911837839358502595921098834043645762154044192933228652422523731806468812430160685109824699077628647929788832333657610330843052113534146330780988891426732122001599413843705161868889148467795594440684391025850669239538722604444876485565234594831677148219662224783831582418647754754517383899368476861053176849952374481383422742753407225992448233132377564117530846638751755237376951105215439555981615138657130257269387198

theorem p213 : State [74167,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 74168 :=
  c 39 603282093109112708095528199073694771021943608563714618941996704163703108208647936924138708470159469946534026217051632129245082787452326408728465389970105926885100186222350281265339097811266495131307931284375249246231279221446770219471144180713537618108296381007360464715659618779700552907768411627499601236616711857229206527915740401580944053762963783292291756506924633592124257635932997055785876086020019066034023271450322567594393568456443509209571929878468007731449837685177438587171833566858368339304366636464582690298714859188562129815712395833990442193623989903031177264584267138778117974701608456435176688170005945820486965053946871884601463794298814

theorem p214 : State [79103,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 79104 :=
  c 24 1306584823863427498654697666308492589420002578275848986256888011320824436156433702252479118650001988776923489040454521770426366536286283460542

theorem p215 : State [149503,131071,85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 149504 :=
  c 36 783210524685755952267757691974800723625235406923535296828525305655470997149567867179972848938164133860450848885510100529393619841507414359056516568549045811417227566989814723697568073259653003811716347855728410899355190636784332548648100205683838183347415963535271378569863957510532305760170379568810898310777856910531383851480588396261310

theorem p216 : State [195071,131071,85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 195072 :=
  c 31 9578987813236165720773770592380304769384029153229645257088586270013919991979324736777629454348923848432800741238850945595745833614370020068587514692618347525600139549329292419677392527532060669141179850530581060078783814416809804543521473124141313485485460300049211160800151908235082008204871327681133045936964227225602014101165461485947144281012265931282709197334533904565734131389572014927806

theorem p217 : State [131071,85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 195072 :=
  c 48 14263267399701559053836570357460313131917930233540854942417628029456671305999065953252481399080474347057515953846263098967389298171532806044246223657467362041666736627834806280958097259082525484891226381589982127349645015137249937357530662743067827258237238750311030306125423511025607141398813275292422194293421259879641793913933725013456440483001307909050446321717034681022078814460042824644066206650245753779265845401069842330020876950331849102775778709091819492844128300367775032152845821891339299145313180776991328438506288312254

theorem p218 : State [85303,10663,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 33 547451522324117049149605049531644222056960088533032605569106988377350684366940584305347463004099937480978726898416978079761052121940190228241259788537356802860137859359400241565628709513775604099913021141453842280290466609801467139881919315983207973824062138211944481252351594343638360747929534

theorem p219 : State [10663,8191,127,103,73,43,37,31,19,13,11,7,5] 85304 :=
  c 25 170746608191246766410405286326686681856393923508938352002387371897824085699782246379913426679302181241833432697557222557178940937119484508334972049321705134499531087645591490836405810080048974433368693192335653058439304329348050055102

theorem p220 : State [10663,8191,127,103,73,43,37,31,19,13,11,7,5] 74168 :=
  j 79103 (flexSplit p214 (j 85303 (flexSplit (j 90227 (flexSplit (c 15 44182752117340871942832173172443567750294787284434150888533950) (j 131071 (flexSplit (j 149503 (flexSplit p215 (j 156971 (flexSplit (c 26 44077708745888110430380676785610435206130055376428867276959678) (j 195071 (flexSplit p216 p217)))))) p218)))) p219)))

theorem p221 : State [11903,8191,127,103,73,43,37,31,19,13,11,7,5] 11904 :=
  c 26 12970627549969839226559855830597155547527157575908924554031006880413783511236927441043866931512325296541006703596851369272207879590242496726108262161954755151504271470526

theorem p222 : State [1048447,524287,131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048448 :=
  c 37 1024435196750216368247771285915285131371609469847538210537319812687485232812921344637080689108322322520964047907427236586073139325522116402823952638133123521694834782991392471795026146582014520221165067013434424930021133590920598262337768555709295199305168715891658180620310460972897426799997048119083993604502961491181134902222952597607794077475236382358372203874799704727038333926723593308385029602198814854281134409960219815515672778836780666669438175594428013634950627124950165447195795570669730491923635297232090004010809440272441431889720992466617870356379618561422635646830478850761368547753243566512254118654652622113628313350078

theorem p223 : State [524287,131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048448 :=
  c 31 172977466629155101113004367595066748258281710047030656660454554741176313196680782681723192602025492938147184141207456429836500754941260435525770511567845703087961143318712076663300132982507506618631737577749697872946032908548677781893330275907650253765791855448344249483007045649063733755096505272287721667640773440488606363957899197093405846956291922990933753851453760397031742324661452945061834195055484334014

theorem p224 : State [131071,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 34 5595001718400806557527148785040158071007861629895577569859208768631117059940838785857517390283121051428637456468590825558678019328569718843762641462602383989168755759408418251829997512457437957599745998383005276895490030554497847618432958

theorem p225 : State [253951,25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 38 622565636943342833327191082889307539527315732320999676190912073017202849132103540818519816881886583147670822858579148490788088306177281129547526583446446984935098614233430377215391093737909693214483245482511379759613345104088616746207051119687334150870690671278779403512330185208294190205943390486276473999797912214777417575070835338495628812025885909063983408081583993095629071746781844798497472662214911522523999624196919191351995912560378708716804264283867278524762617251237756410309422289917494318264456135571764199180702325946841147137958507021842241668349395646508990

theorem p226 : State [25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 25 5747945790507062775989491271570474913843443839737091985086264725747585190061434034212442386014622310702757080212126070370786825220917705745298866499743678

theorem p227 : State [25111,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 95231 :=
  flexSplit (c 3 7038) (j 131071 (flexSplit (j 524287 (flexSplit (j 1048447 (flexSplit p222 p223)) p224)) (j 195071 (flexSplit (c 18 86112025442934698298708945758412738136411534675045317865406) (j 196583 (flexSplit (c 10 247064102306311614) (j 253951 (flexSplit p225 p226))))))))

theorem p228 : State [507901,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 507902 :=
  c 19 2558006587960767408788269238334951790847846112458486010567063531041458376737322481130358957692580402753234326682183361167165939408034328510

theorem p229 : State [4194271,1048447,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 26 1621328393758704052580015602586045166799061487913938335181816473977924279489910337936238118647699047708344288367061162358979807787066864907535873933591566980798633208766

theorem p230 : State [1048447,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 37 65564122682210404902223786064500781602452050053032325027732569166396650213994412535119860968356789862932738826445235812003864846497196032197714825539505387783836444321422131929120109439555836365411577730386812209395659926170990930283537675258249979433111769071053565193995801028858394836788797041525193991723373598020774835636574046198097040126702254188695412102708278399493162213132428427652619697076534678089702930668481027328210489780463540576814229800024096773970250822144383431025910444011712477864946989518485872183843611020672768527465062894210030184680678869265265849718661928668564014884176994565239756169426993422201671089123262

theorem p231 : State [3348481,1048573,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 3348482 :=
  c 23 5798707538383188186442225343401893776243714790478308471176835066839147443366907501403588750190856747634936297790899717592135251068047347178608277527162814

theorem p232 : State [1048573,524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 3348482 :=
  c 33 44620629702794690226747034528363137673105610292461626981030112296538667451706701880524668892631113792916138103546982153873572227578398773659813787644087408383972460116195990643435740605809258387486289974842538506579237364633039155467194092571791279799495557994171500186689598489091783828685296760757180023072815329701234236246384258924235815019381476769386077961202767867835463807964802896686282886348732499481972249688540425024723024099913561643319428329108178550757955997647642686739921063529061854530192453916218303352717606523012955426589152126369774211491244605775216147054853040270438122444580569244269324855122658112937693274865587789055017763674540002682205695712620478

theorem p233 : State [524287,253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574 :=
  c 33 1200267334549529694022666105493753707939740399218752177582487852714288963638717251440025097137489745985943049616064994419678239681443640255022135325688118511319524000905097086794842612097798344247897878299247724583663626946430768217321913616498435828211244241906474216241202038072246283733060407358572807378078256040839648467187868140650667765956979314573891030196173650818744765593620078915518

theorem p234 : State [253951,131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 32 605168785815999100975351656078237639276852343452620806488930061739611731463671835046217115073559238813393931033123419488363004942434956753367977599984275068829757659265310758870278956235370102331313005895567606158192574

theorem p235 : State [131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 253952 :=
  c 33 441899488277727127099573748634366203768992032435558224239502029406661578630806032857898306767118397107190749438494853622788565263542325682688645872391235363336271762194084253077699453186571772920807014123896556773557989390998008188995401811396143046373132752993211270622284636350354183649969664065302125778959383552484952279094334325097706172020603628640307729888948894528056962590775018900196806657930780172546698986936690995783135513173267270733589552620712886470454071899009016819987964796032934874582783813948588091296048226507386649195825039310243475466489025795813006597967820784029664279155050626684744248036180060554111505434256269998810537515772971659600193081078605267748891383491602011817504702

theorem p236 : State [131071,28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 253951 :=
  flexSplit (j 507901 (flexSplit p228 (j 524287 (flexSplit (j 1048447 (flexSplit (j 3348481 (flexSplit (c 24 55068558075669590742029162198839924138676389664801081250274967716469476050717827749867454) (j 4194271 (flexSplit p229 p230)))) (j 1048573 (flexSplit (j 3348481 (flexSplit p231 p232)) p233)))) p234)))) p235

theorem p237 : State [28031,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 29 250889589666030731687636180957718790976239448543485017119076810735628715149645971854623541323847018034436851463762789579800821534500530562201425374795591798537395452411458682651721380166486454206

theorem p238 : State [63487,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 63488 :=
  c 26 22119880153756405975077946082061343351144465910007717697285289702830673551066292370385760442632217012231535977487386371990907667490306431155514896318

theorem p239 : State [149503,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 149504 :=
  c 45 8072685416079703197465146847230090030719611081932238437332064607076834558064126872212900532787498860792459218112722980675370855505573800880935678264469415105780688248697493083171512106476356180389939814015858516157162118636315151219890539771985478860748770712848132242462787756028837906835421483690961713329309558049461487820708827000611796178820005588680194011215380842775899049417170908224234111002335500974641594437029952668710332015919531798707556543360958

theorem p240 : State [507901,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 507902 :=
  c 33 3096537764602082482830938301600630615240518785023682607976140829939906490447091434532097353725566954738553929789367112462728824343117075895534810647928904200739931892174313289501408387775213285637684434829649922901444766574412647364865857458018185150

theorem p241 : State [3348481,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 3348482 :=
  c 29 72021915665811967812835317722586690062160543676722759627228183613212612446779134711547451909084729513572051698347982059966707651007956931155222436494797951795417477260298252714923718253227983958260531456957076741564323812415700213395518230125766955029069816653745958532760472376384601590500582086009579683306362952487916052712242904538530343654005035426213727328564907063641738080677822

theorem p242 : State [13393927,8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 13393928 :=
  c 39 150033380867210111065063279546491633388225500561000088220689389687854685544782903277411019682530476850488393588374196404804134130494132078942227118477449652500738958677355906402000900880211139858894701645844916574921673399466646678369270680960048722382759218078821972063227437902978408966104319958414386785308495710844605441306285455346806095736059915811914585860410352881345422588206057779134

theorem p243 : State [8126431,4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 13393928 :=
  c 34 857661389035770245783596482991122694570499277755631357745715819907972497446633463719277873053540936392371785218103195226019126933068568821505942174246371634348987260120258480197434634060336335975440057209903697700217179503214379216386709964818239304126448569776775460109274623896128660170883678960516294182913302642140869359585711784068674271840217775147275578745760407055439551741014845316447161640174989380270524051407586466878618788989386636133319149644661260822561979754861292044319874229857577092665942754095013983678398

theorem p244 : State [4194271,2113471,524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 8126432 :=
  c 15 17749736158376995549060230973141756894221012971760825365554495221824266445297820770015894450434808470123495746151856730046

theorem p245 : State [524287,524221,262111,253951,131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  j 1048573 (flexSplit (c 19 55062855013217549250157494365098757009055708112385087647146969888571467773364921262108606) (j 2097147 (j 2113471 (flexSplit (j 3348481 (flexSplit p241 (j 4194271 (flexSplit (j 8126431 (flexSplit (j 13393927 (flexSplit p242 p243)) p244)) (c 13 1255754514306817760873990597676931593549647703998))))) (c 12 4145638067495544051986366)))))

theorem p246 : State [131071,33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  j 149503 (flexSplit p239 (j 253951 (flexSplit (j 262111 (flexSplit (j 507901 (flexSplit p240 (j 524221 (flexSplit (j 524287 (flexSplit p245 (c 2 110))) (c 10 60384822128574))))) (c 13 1013394841198449651646))) (c 17 146190972614814839037269728733217681342))))

theorem p247 : State [33023,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 36 188349466536702583443450810888417591798491473806577689661273613962069021525641680880290837528622511875208113151666105818021212575715470025358796572327012986814

theorem p248 : State [48767,13183,8191,127,103,73,43,37,31,19,13,11,7,5] 48768 :=
  c 36 14679756109791168247395471463503860117240904144762776070150686813529908284123254262057233121931853779325933512003824774716897115027771406977128242606698155287961402070061985285139286843744789345947834564022238667023699819920007185540381452268092876367288539239972509884055381643746927679454541763742355839198919918429414427373929283953588400263433986131048306933826371673914053236142044436964801217801964324505086234846762654835683977822874860515262

theorem p249 : State [13183,8191,127,103,73,43,37,31,19,13,11,7,5] 48768 :=
  c 33 268549381900692234318054463895478136339858525354260277037573454267920326865381056065562058957489863467902191621639425059383512826788293374101846156546314861839911141654027295540270125871889370121560737659347069834143509440613728799866430209452468083077465480151039839422872969326020591248405774833117456572259470854265759375166911460458867691544739546354470541128314011577560695957346703979341866381996978921419893726357751484956173480307969974543189995596267474364053587605496783655694854910475843430787531384732694146323095222626105775064269488355459034827674489930218274660130224840179676074111095585049709322766854569276125773297914150334

theorem p250 : State [13183,8191,127,103,73,43,37,31,19,13,11,7,5] 28031 :=
  flexSplit (j 131071 (flexSplit (j 253951 p236) p237)) (j 31991 (flexSplit (c 25 852586378897508891580531671047888279007032793465037564644049782136345440280712503320510) (j 33023 (flexSplit (j 63487 (flexSplit p238 (j 74167 (flexSplit (c 18 193855813167286606917140070315051277207577079487600521901539285634136141758) (j 131071 (flexSplit p246 p247)))))) (j 48767 (flexSplit p248 p249))))))

theorem p251 : State [566911,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 566912 :=
  c 31 9326926625071689713213323985836970360699663023446194250036100301167960340191359541185047809253937974788447151204560716308381036374758704929887335489106290030974337968547507204780942187058449232051308687732429913226885479317238432130084756444980425253060303185786664440313824208409081113383674789546189772793637368411563521575674127806866553047675931697697145931282485262162136436658825513138718955755372980602175786830901887525546938782038692935368819811272585550028417315631038

theorem p252 : State [786431,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 786432 :=
  c 33 3795885745899689964950073888164472609614739922254472697432718473254958480117958960523116238686250896736255698896380463023716557076104396858212526769451839730505746430994538293812450327816249821014126747959774757553833045458912840891016136418391321091253030265517735843809824177670126457142540963533152001509456979232101451802963577860552752456695438378608034333968204194672706859317973717394084932943928326716551178929034120692564470015230390648317193544883393675227517187506066662361387487874335431536936626369422995387250191071860789189676843188986255673038974899783084197858438395757817027677393309079801934495988087285663220165292227128561886597266095482029485490063370490003946650427370801499780310958545301438

theorem p253 : State [1226111,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 1226112 :=
  c 16 58671557305795029608045214847590712509172196938246045978060917528062328657423262333768370822806974

theorem p254 : State [2729983,2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2729984 :=
  c 23 75666480848520910448116297688652364995457591417519676905625939400472894832742704296460027032981587724206077642390639815170214930387749368552931213409720418643002777291512734488124497352637751267467009236512514493902782

theorem p255 : State [4194271,2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 27 25279837468575372231924187140554100049582381298738217986632721274252007278589559426035855860200034116159383168844932086570605892053311282820855342065199820545321827774

theorem p256 : State [2373247,1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 35 6165620516024537541034606222558530637387309417758909232804711712943806709132001072032431727178837236054860576852366360114411675002434302323947374045494127399725965205295162195434726627283278464472126603969022187262873212456621270442767179450072359339584582699951743238014417839752360871018882367460926527053654342529607793656781592238328454757605162781204932772543191031540315245787312798790332025176205012811929884380126180109642412961167445240570694270693078837081953582106149793124034356739742764967640834857171679185540973893667730823713518149083322801824916599965616782068278005491330541548203966

theorem p257 : State [1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 2373248 :=
  c 37 182765344887682290763857543864320932729999808532401922333878139673728163603302509210049118304143574175219392248972711877940805212902558639313599849651799083882424156742795307276881994370172506046602980066188135842598783945662973474083784447784354241114818201416526985955426685476022731103443867857960798584626314087627649846559680937230578740454449676691128194125053147707164400203825069277085581500546084852859041464694219213068402611053194094199533380885945869286728343503366251230560111098259575811922582686026779094214975719386523111767376067596418327258528793204637784449666631174248269524002938258214714604085654140509293745596765425957321436845924951818380384377299900559294

theorem p258 : State [1048573,524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 1226111 :=
  flexSplit p253 (j 2373247 (flexSplit (j 2452223 (flexSplit (c 2 110) (j 2729983 (flexSplit p254 (j 3047423 (flexSplit (c 8 7557762481654) (j 3401471 (flexSplit (c 15 561488401277712335722753690431422) (j 4194271 (flexSplit p255 p256)))))))))) p257))

theorem p259 : State [524287,131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 1048574 :=
  c 30 1424652485014786277882905764519503953813595137851587878909958195191304353824073202895202549227919369901177514006017677695300151765544957153262589230326105980505131764295293175762602040201900684028629809155358995538816811466526563138270064434051414327709378363629574818312134380781561234176780563991659773809468163138221395144638

theorem p260 : State [131071,18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 524288 :=
  c 27 504477844076034565826106800179118903499880686971427715052617924337928765131608016536305379984630430018825662

theorem p261 : State [18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 210943 :=
  c 36 509475423432704150846672586738299682426747693242333224962277482311324703450742730140075935626439678639887979235327431071389801088397291079074557175470840324398596653313937091608463726529418964561321184544650824316210930084184732710041711620881462649307784845953442800616862518117539166211193658825623715234918369046102990183149710180165751523959288640364243028704930766307808856813610737399720009797403341342074456335998246458681696614084044805601016063706275827111650308991836280725682061880037230237098663092510205545387371247336960028101406584649010316013901513460316077943405577663998674716759400123313915688802962988391054029346140850863603564570832373727226511128279234463754709165564212444524141410159935361038122487

theorem p262 : State [18541,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 131071 :=
  flexSplit (j 393143 (flexSplit (c 14 80367957920778469392574493092017347591988389576182) (j 408703 (flexSplit (c 12 557664733287059951111240526298614) (j 524287 (flexSplit (j 566911 (flexSplit p251 (j 786431 (flexSplit p252 (j 1048573 (flexSplit (j 1226111 p258) p259)))))) p260)))))) (j 210943 p261)

theorem p263 : State [19157,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 19158 :=
  c 27 1737217262975729716403081447614790475837216613672103889880620780434393515428025872535560618919311607007268717971549246367394473216455704610270044554868209409101709993022391578558

theorem p264 : State [50221,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 50222 :=
  c 24 4653006083184442399314483370200918181982341134502504740677044173455932513838961115047816708709238577544132117503123699764526526

theorem p265 : State [9642623,524287,131071,63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 9642624 :=
  c 25 669151728977118881161809092382460812544426398936222436631792445888864274349058406269767303122982855005468163241430808961724214862738194274377662

theorem p266 : State [524287,131071,63487,25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 9642624 :=
  c 45 332448228366176255384657348022023754494650304225581150162920640458554239446734865984423265581460546071973809989698911400189990277129638610649784732821496650307095667714816915022769102799290244863327286971693432066964097547252328564846830465481634295169028339323150125888758181975206773330437648054964115538728952688730718698035148895006705040684415018839625777136976620387662613857313302506885606959852067522280289558885340117061773279840910147399783169153909567954033324532796003772131338032833165210990196073854533415201110290141599048491087870036793097952968479196317390211736390891601005422462583840322860722100240622423992397781622955349092838105286394872271204286

theorem p267 : State [25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 63488 :=
  c 32 1235689045470203408917347139199853094784004144654050328834791957818304072493023720856113187278427264747728936081004665181889079874644841215086551483811361961051626276197001475449789475775010024087884070009526746822146699069849437928523550844803810671924216105618932921147342124008796208392847056178969065779134

theorem p268 : State [25111,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 39551 :=
  flexSplit (c 8 14761323510) (j 48767 (flexSplit (c 13 74670543089422239648510434901801836474302) (j 50221 (flexSplit p264 (j 63487 (flexSplit (j 131071 (flexSplit (j 524287 (flexSplit (j 9642623 (flexSplit p265 p266)) (c 7 14745034174))) (c 21 12410108504829652786954220603688049455315370587628124451748462981959034597310))) p267))))))

theorem p269 : State [4194271,131071,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 37 5434640370764330540214957992509225693470796456539063396953970095614770224588443766614148695830550241588933378675495793705278619951113679423386031936117030318163220537959292045120653531389108698034157214422573682961473749010650206886261392823292733134139708183294263255670722822761465675585967850230507982994507989232906174

theorem p270 : State [131071,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 4194272 :=
  c 33 11215198385015399250150938586660700448020604649184622495777537202576652807502923486698258862585106518809196443457144467795140287548787750015526368205331729901700740225703849460727636479960784748922348058215367867099747780320807141146669370590933627418864385495496738860332819671415334025790958667458034848828599665528749673206143908189180243371076426794076650982080100165038592731327765966574110733337446569055685668797641399340580988253361566380177637447383475367246067680079324084289751744890433279140327751819460080719649869340094144232522845849884960646938768066117340823722572193198014

theorem p271 : State [507901,253951,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 507902 :=
  c 31 18754177183470361348331349313279069179816509570756366882060178136588148526017718353941181184491850921118929718544842701815929881093802553415198481003181445747155532392987431310487334649251499119763925761046128529699063345740410745274498102906372154810935374656455870985749830306738833469709220240262562480607839408011736822368870562752428090210393160731299057118066514124401212523477852745662

theorem p272 : State [528383,524287,253951,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 528384 :=
  c 27 139729435937195563629605623614063481358573541914231611326449301850451748595306421382519312385467474020550310931754962529711299654443370241483526433456334184691929932078023808968205918684448507991467105069259561094760775491232056511438973553904657149619904158487129843233439168678589337586203390787206550813243117441632260641183058328236560594347472294148510419550437613333394205962174

theorem p273 : State [524287,253951,52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 528384 :=
  c 30 105121233030937156046152966219704886324471867327231708402083832682373442014656484192941894218490425079269023455265505248994320318161239808367212084840908654313646498928350594917406490876173352923784143671366611245769171474979311891854713174350248420066995469780164860075263221373743820608461099665325823842352384175134910838979558614135945712824254

theorem p274 : State [52321,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  j 149503 (flexSplit (c 13 2300136700638627517388071953690754550) (j 253951 (flexSplit (j 393143 (flexSplit (c 5 450038) (j 507901 (flexSplit p271 (j 524287 (flexSplit (j 528383 (flexSplit p272 p273)) (c 8 60462131309502))))))) (c 17 2452645557994485398465864888549182616379322302))))

theorem p275 : State [63487,26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 63488 :=
  c 39 253851097948642819687103318785151360572116283147479226645431750053799197508824538283569055292319232423502505415704177110993115046901003860630728624893788540548654483730687293860338903949746394953172445925450339923416949676943901331517378722005681478817672709310407442993149879863043428019434487974801852009976015996921082724350970441955872463146944276127321906217731485630

theorem p276 : State [26161,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 63488 :=
  c 35 17187170435324295682926388765644707290146033992089948812378071800039356113457717809260016777763438235152707583346772118203567272213439231288372911089543676657228051289502676332741833331780901124914888819810417847338002664749479919273962780784127715734555941578006639663595508167336969456974747615964589174860699939941759922864732182816315123014592083401277322146893883591643798000031458687322994950955859455202115622563946284418513845359037480535731333520664794339188126054642957852769531888198870660216699401673674331078074931323399291191699252290891663656343743372955105017572155511469181988036098824415641883682850258784065494971081025122238

theorem p277 : State [26573,16381,8191,127,103,73,43,37,31,19,13,11,7,5] 26574 :=
  c 24 202666159796289641190644150067346225077486692238683398761210137956487773643002929928671990875102118482158463085683122760978459852706654687016504096264173679365204996030

theorem p278 : State [16381,8191,127,103,73,43,37,31,19,13,11,7,5] 26574 :=
  c 39 119008411061844429117907684122562019044623332974860104293248134699048164988771008453224849477096153948077365333805465778625567495894933885500064044591194938901275993291969425582715237349300861097645792487785114606063140392115329092455192843035579751559201407503776847748187467769209130749668917354579563022359769707496782371973054268216157783376905206383064642388323911238304738592245486236913269885132459988587276320600862273002263644392104199712750825138224061530038072187556802528955868354436163485295359998938267495325837415465160474846795773197580677250942501582242013257895559959220841075436875055943400416502896945524670

theorem p279 : State [16381,8191,127,103,73,43,37,31,19,13,11,7,5] 25111 :=
  flexSplit (j 39551 p268) (j 26161 (flexSplit (j 52321 (flexSplit (j 131071 (flexSplit (j 4194271 (flexSplit p269 p270)) p274)) (j 54311 (flexSplit (c 8 483706426850750) (j 63487 (flexSplit p275 p276)))))) (j 26573 (flexSplit p277 p278))))

theorem p280 : State [18541,8191,127,103,73,43,37,31,19,13,11,7,5] 18542 :=
  c 33 449075181908219255343255576367051756116836697609078340901654215918022024514014770566181263471370358884704148796404595398380069522225943970114429213578367062901783240900576998259450041091742742322268980301689646288404550856098765040720922868725932598738323774662929899512707293423577125656641511422018009153895657805651366139107292897943148796516225944875434590607449291552253978172793162862325328112221146770028408614936158241824457553688362430

theorem p281 : State [131071,52321,50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 46 15347500136482425446343050135461731816794682080610254088600971640631320201427901861096285402581601725253886998941917462373633192309130393174230215695772550253363618890447772287177977448435646814181366676095734949010216057684515066113796684886919674852434771841694358641967151499218705961664028133381578974527471118654673245348973925894854412223247312330817886954763061466280793949611863149460125722477721079590863213568468136757657507919308263130727389986065342267295118150456607087739138769567774755241944562085318381497861445814582656331710

theorem p282 : State [52321,50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 131072 :=
  c 30 1286059012892966369608549002081907689245302280760535275974135499988205141399939290031532147061646512601994249031260375627814655558237425867660061481954715924878220008891679356626717823768900990655058442812193378745730630243586980997703834247011394663321773350962414154843579094973270813083554167269117712988191569943317114265698395123920056271348131246826019221176907224793338683254936551973845236182974

theorem p283 : State [50221,26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 52322 :=
  c 26 2857830291758068385571443887873465141070324046235355811725435461815016139157427674368517557769917576316958168297847426522296926914880215839086011048432978703527473049876545321607792292447321586203925150345233766373623360521942866889115692990

theorem p284 : State [26161,25111,8191,127,103,73,43,37,31,19,13,11,7,5] 50222 :=
  c 32 4310807913028616052488816599564714320694620495444643929173620515250458681522151468987684767736559828442047523699713800070700857785336508336777572881974074682551948056907077014039402202056800762202047750812510360868134577929419831305386653109271505757417273425980472662504553271272405767149086236929166880187518433877345138320534127415175630584096367762306326148224264493911740494753838471525563814059907513094761290257170272987770909683129163745925988758630882209754368445909826180202166250011580654420806689381265012796732177735179341418872890938141437886

theorem p285 : State [8191,127,103,73,43,37,31,19,13,11,7,5] 25112 :=
  c 45 4916315334252066531080821521676852552209523449783529780819141573866659622813462553333153161571696247872555723271286649617852466815536449774493424613573307239956653615879964970247819063967250211607687920063073865403975845218916754074659102142266778667678747249522835899462385993086197055365558596540894027889025010944804219635442413830473903348800210229453744179947403450600658710690542452110782398

theorem p286 : State [8191,127,103,73,43,37,31,19,13,11,7,5] 16382 :=
  j 18541 (flexSplit p280 (j 19157 (flexSplit (c 22 6837067566514658363442185842858423959711215922430303928735120664450434203213820128391102) (j 25111 (flexSplit (j 26161 (flexSplit (j 50221 (flexSplit (j 52321 (flexSplit (j 131071 (flexSplit p281 p282)) p283)) p284)) (c 17 437566589210005083241799713215205087801896745593548048090623890945329211506032126681935806))) p285)))))

theorem p287 : State [8191,127,103,73,43,37,31,19,13,11,7,5] 13183 :=
  flexSplit (j 25111 (flexSplit (j 95231 p227) (j 28031 p250))) (j 13577 (flexSplit (c 22 195863675430525206484548774902127725517483336145633366329228038724715802558) (j 16381 (flexSplit (j 18541 (flexSplit (j 95231 (flexSplit (c 8 14726164414) (j 131071 p262))) (j 19157 (flexSplit p263 (j 25111 p279))))) p286))))

theorem p288 : State [8191,127,103,73,43,37,31,19,13,11,7,5] 9887 :=
  flexSplit (j 63487 (flexSplit p207 (j 74167 (flexSplit p208 (j 100447 (flexSplit p209 p210)))))) (j 10663 (flexSplit (j 39551 (flexSplit (c 19 285245924385477063515388319700021182) (j 48767 (flexSplit p211 (j 63977 (flexSplit p212 (j 74167 (flexSplit p213 p220)))))))) (j 11903 (flexSplit p221 (j 13183 p287)))))

theorem p289 : State [127,103,73,43,37,31,19,13,11,7,5] 8192 :=
  c 30 62863361096080066152765575236865442725578154678411540068339554902379099569522826648503960613184966111109186320488826928147815853215821362059291821864389644864326236308865251227424745323292026080615369410548206529446608480555693041244037346963686795706646572639727494453366289366097403837325771444430667837618190722986325186374733995405313144795751868684752921370807225654606529239019374005870542235160656574414746183326859466578268172901629132629910194762810831140452098936222176520984595981614069327945187011299631641842969489701246402000023486

theorem p290 : State [127,103,73,43,37,31,19,13,11,7,5] 6277 :=
  flexSplit (j 11903 (flexSplit (c 8 483225390510014) (j 12553 (flexSplit p116 p117)))) (j 7873 (flexSplit (j 9343 (flexSplit p118 p119)) (j 8191 (flexSplit (j 9343 (flexSplit (j 53147 (flexSplit (c 1 13) (j 63487 p206))) (j 9887 p288))) p289))))

theorem p291 : State [127,103,73,43,37,31,19,13,11,7,5] 5503 :=
  flexSplit (j 18541 (flexSplit (j 79103 (flexSplit (c 4 56310) (j 95231 (flexSplit (c 12 265353148280203044770803646) (j 131071 (flexSplit p106 p107)))))) (j 19157 (flexSplit (c 27 3036267931653159489332409787468681240133010022396861168210576141765803390) (j 26161 (flexSplit p108 p109)))))) (j 6143 (flexSplit (j 13183 (flexSplit (j 131071 (flexSplit (j 524287 (flexSplit (j 6428671 (flexSplit p110 p111)) p112)) p113)) (j 18541 (flexSplit p114 p115)))) (j 6277 p290)))

theorem p292 : State [103,73,43,37,31,19,13,11,7,5] 128 :=
  c 21 1792272733149535469248179615998125935722427617359823007754991099370948268272815175707064761790

theorem p293 : State [43,37,31,19,13,11,7,5] 61 :=
  flexSplit (j 73 (flexSplit (j 1031 (flexSplit p59 (j 1117 (flexSplit p60 (j 1663 (flexSplit (j 1951 (flexSplit (j 4127 p81) p82)) p83)))))) p103)) (j 73 (flexSplit (j 103 (flexSplit (j 127 (flexSplit (j 4127 (flexSplit p104 (j 4943 (flexSplit p105 (j 5503 p291))))) p292)) (c 14 4461336240189252524469557602774974))) (c 13 2284194729129509739909967284486533054)))

theorem p294 : State [751,487,73,61,47,37,31,19,13,11,7,5] 752 :=
  c 33 2155116287047013037597922177814661030557939875871277622242477082541471963381726362936659576754131180754624422397110472523523668234810125999247103565533734585892132170011436708119032146023488852618020384702

theorem p295 : State [487,73,61,47,37,31,19,13,11,7,5] 752 :=
  c 50 4023238487053301951916267586898954111822000578739610386741791246542578836534594185945252751201751529182421990128261407406383181651781767647539391209244858173584571939524324821541889380696287784047875985575650708394369489612113584142728659634337645073767811652786491950673884231905966431237699181787788911261894574843197817211712845557505159004601137881085423410202212165407775502105819391774571766525823294502186180130347551803007948714177076744830093376872487256581789096760035894793851720166080395760392897161379595405224473226831036885508259262

theorem p296 : State [73,61,47,37,31,19,13,11,7,5] 488 :=
  c 42 570971364496780477232143380837102343185920046423620045728597211804702349004259032560079218713756086410167833674827189097351391706423621185577217016509560059208875591177398267725746418336932357469892095799317612636760152248178860713645922761409825789348621762601790065124514569441838015522150857217323732786116464589647187755334905352138866226207443873932203796314364577515715575202705342

theorem p297 : State [13183,9343,8191,7933,6007,3967,751,127,103,73,47,37,31,19,13,11,7,5] 13184 :=
  c 31 2277072278500070650021171032419740914485899832891808459225677124978185361875334969756443292484413483783071328489150808602541140168457311965112262239913007422952967646537781766941807287181581361866766135331569320576283320301955725542382367653902254885352679529113021527492844459869180300678438836301492001779695869737147338451064626214288226263907444368958113958117970057989241128080480037180689220860681825900416528586441535999212277980770543700547920009790361433683930116030

theorem p298 : State [9343,8191,7933,6007,3967,751,127,103,73,47,37,31,19,13,11,7,5] 13184 :=
  c 28 7016891684275466400592101458432649085341569224389404531183508426382846611177435302842123610621757812556088897424380234089179632463499503653119489575171477914745390963894231418621337426008635679882786836194071811335200955830668162350848062010769114742998772607243050054420567785542791575314852659858371537822858132608662961495634215658109703867672470848859958522034981689612310392855417297421423849320795563023674153287463112672621119644889022

theorem p299 : State [8191,7933,6007,3967,751,127,103,73,47,37,31,19,13,11,7,5] 9344 :=
  c 18 30069214595705398905467955066942799677315504598809872547911799743742461250019166411163601090088234942

theorem p300 : State [751,127,103,73,47,37,31,19,13,11,7,5] 2341 :=
  j 3967 (flexSplit (j 6007 (flexSplit (j 7933 (flexSplit (j 8191 (flexSplit (j 9343 (flexSplit (j 13183 (flexSplit p297 p298)) p299)) (c 7 7610510041022))) (c 13 9356056783279946382703315775320087064510))) (c 13 1252763172249927062287045892214712893838240509886))) (c 11 17018577065611644585339776958))

theorem p301 : State [823,127,103,73,47,37,31,19,13,11,7,5] 824 :=
  c 21 258292658245116407919232504218684657505690182868788443304616246705614322534568477034696083570112324562048511934

theorem p302 : State [13183,8191,1033,991,127,103,73,47,37,31,19,13,11,7,5] 13184 :=
  c 34 2306862573029215549246086030196846375817022879678428992165791419805069591210787321375754098198052867531409258174736793550660890388283299712751557565262318183277203798173206662219118766483292408719366865955451886807630915051813792700734198020643490625807261609477467560199356950665572526161478548095923396334836005678121269293842912358841118169108203702022373530715033463239865913125092246833081813039083044214185533899906065073224481389976246078437469240011066500132290465383374993679390100196462714323023481799752123837472998475489073304537315611421823798300369654756808757715776738808160645418075290000964508996449323380619231399008367846366539149246

theorem p303 : State [8191,1033,991,127,103,73,47,37,31,19,13,11,7,5] 13184 :=
  c 20 123165659779449210527613344620221857716542492974888339135984848820353349651568689906986202789739407077310

theorem p304 : State [1033,991,127,103,73,47,37,31,19,13,11,7,5] 8192 :=
  c 29 3962975163877690407683266394304628784743480784432761494738092815121969300646342763668273567520700791053640870290478106717214261673040402651834149766726147357756235493096977909846282950597766710776829154632697475028593474032670951898665736155244709403678765694363880831273573848067490217728646360655451475612950008024133375574230604777016126979301079583043787496705748926

theorem p305 : State [127,103,73,47,37,31,19,13,11,7,5] 751 :=
  flexSplit (j 2341 p300) (j 823 (flexSplit p301 (j 991 (flexSplit (j 1033 (flexSplit (j 7927 (flexSplit (c 16 306584713008056409027369012412478347152424382) (j 8191 (flexSplit (j 13183 (flexSplit p302 p303)) p304)))) (c 5 450486))) (c 14 69560740268548173299535719660990)))))

theorem p306 : State [47,37,31,19,13,11,7,5] 61 :=
  flexSplit (j 73 (flexSplit (j 487 (flexSplit (j 751 (flexSplit p294 p295)) p296)) (c 11 8695092533661602060217735937470))) (j 73 (flexSplit (j 103 (flexSplit (j 127 (flexSplit (j 751 p305) (c 2 110))) (c 4 56254))) (c 5 1845157822)))

theorem p307 : State [67231,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 67232 :=
  c 42 58936886698516042951057226863048067034100980316164395380093545496567231362964957546803488656052234668835128065312130804544573748791200285943243097839375440106931049755651459863659681239765784051935167822329577428332929442108094218351766602839207573858001307446569905592554499979190882213062481454429406386510132688075111133413440444929387317532706162852833540432419895131100283178369580546207277803336490219967516431301983444642565528827450085083614179386482466146786011068546803911661024896937492604563986451627935423568789104056033214

theorem p308 : State [74167,1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 74168 :=
  c 36 73497459254406492239602917072148260620809567811138787815784818784233049481602659564412763907843734241410602722061780469806088522589365700597163716072336392220707946925894300965254398389438923012592510792841150860543397452672426791511430381603629897901306003336720331055597117589766515105812356886425534

theorem p309 : State [1951,823,191,127,103,73,61,37,31,19,13,11,7,5] 74168 :=
  c 40 482190800562125872760454023142474578798101346306740700461477732870800768915528917357053656004639860541653302822524933421558480123853431207065941487555648005195276175962117947836411186734001926245393892419008116222281814230851992017835937024341955312857821320304738366300302436368968270471173940244365787443166802427861391875528726028171978321347083181242245780905492380975454899238382150822869243671288647176978888338081986699326522290366788374858821566

theorem p310 : State [823,191,127,103,73,61,37,31,19,13,11,7,5] 1952 :=
  c 34 133655156817411968332989853527297493694729560029609295258386355264772555582842263639383195225376123926552381149930352222480868323162312708997535534599965586200939927716333740161456629020023942683116768023437776729986268426289292437775835860665976007028684144032541030846158250530868083781566

theorem p311 : State [263,127,103,73,61,37,31,19,13,11,7,5] 264 :=
  c 43 69490731111934464702166106115955936883757353302600409644085047882489037519793865155823315693881814439993361977715931930029774929654974931966859001383005176534009701097640640736079937666630332125118803332491056332240831471069757271310664894268464313815252708794954024294363839588262903736219263859163127819366037767303790533450502705002750365421382408717225228623692350596714266446787054798579643827692412846288838312625381122941554745065556875800596128661709533763858366

theorem p312 : State [127,103,73,61,37,31,19,13,11,7,5] 264 :=
  c 42 9326926540482931970495210541995792651890564843768874719115149153393748979572233471881421583841952157654803210645878702963231053639401810400535453221387046560446566330711012932669054368583211243560070915897677230115145524731442316619443735363562697307291709871589230601838959096297371985773533959420865269810920024120963324232540984234929717081630703410996713018783825989278751242097119831013521234061943180587947673771580908643384056274158799165560909817399975158989238111563710

theorem p313 : State [103,73,61,37,31,19,13,11,7,5] 104 :=
  j 127 (flexSplit (j 191 (flexSplit (j 823 (flexSplit (j 1951 (flexSplit (j 67231 (flexSplit p307 (j 74167 (flexSplit p308 p309)))) p310)) (c 9 60462099852790))) (j 263 (flexSplit p311 p312)))) (c 10 65373801470219251580350))

theorem p314 : State [37,31,19,13,11,7,5] 43 :=
  flexSplit (j 47 (flexSplit (j 103 p58) (j 61 p293))) (j 47 (flexSplit (j 61 p306) (j 61 (flexSplit (j 73 (flexSplit (j 103 (flexSplit p313 (c 13 1089193427894180668124795203518))) (c 13 18273557833036077919279738275892031422))) (c 12 35690524228851232148068260699172798)))))

theorem p315 : State [5503,751,607,127,103,61,47,43,31,19,13,11,7,5] 5504 :=
  c 27 103765074771621653413218289175295277105246577245456222760244164097388578098955655864274436779369717564811837204939133282542123950981411372304816088487591118408670452342718

theorem p316 : State [19423,6007,751,607,127,103,61,47,43,31,19,13,11,7,5] 19424 :=
  c 43 111069428387570379942790020805616892354176701235993159039332543615559191439707892799348588863520677489610757896992955287325434575341042618774308234726220918657378871615744036144666359804071625369080631702777387201793431778598720856493037216413861414965407373909521310911355847451177073137300128669925506091270614091142933803823298098991233143924630885644489031295182513807721945554487794012186893438413087875330755522744337513628133442001984516115726896115287594079763872865291090660359924607844757811485367904166575719652834516545301699072597556043299179583638227165132469939736521608385789479930524218443689529143230

theorem p317 : State [6007,751,607,127,103,61,47,43,31,19,13,11,7,5] 19424 :=
  c 39 18959097437759129501452822396775689688764626896697968704180682375414110884766531456236709169085165346124831689853236192919646198544206877582314675162535924714573147471438655392185151187698862897927685004369596596173271586572275593404802767312630060954997476376436036565095238077317784565521266723223080651329168781163436153407983825448662526726189393521249479446768081254100247604077634730722807965152785109909007678963438008663812888470463125427032806661191035823429048282064945460065641439819620231914893952969175479059593168993822072223483439092261231446655380716990

theorem p318 : State [31231,13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 31232 :=
  c 18 9758188275952205764430794162333949744131709704878948784067737334229852227700925003842831847433503200468300883649904890731859023753150

theorem p319 : State [131071,52201,13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 190753 :=
  c 46 508247072519490433261236806433585792865069894742233999799483115436201173797254687246183724562007079217438119358767485170689278004656263655855695885936357316058231144115136952093456469356987252751105000538849606873154731595672538160363934111356755672156694900361870035405227514587336779924213709424811427870789544207314395492649556099819497676994442549091786586505471476739047639968272215488543708521341848449449602979461082253596428459443019013247509113862448904512895345916978834510654533689263380793244872416786088658318025850692052587675914325663001613575351605140661995267568928919260191385902637525856436953756422595881486174632811737217858931099937916380002239616090370536556388316672877540124588970916488758222093815

theorem p320 : State [13183,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 52202 :=
  c 26 20464052703645232964313143457598313627003907094189711152708696012026578093779302323682461434813527575325093105764873383130189521754192080830

theorem p321 : State [499711,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 499712 :=
  c 36 882985665280648033303863486001139394960338407993329578809800914957993504196604996881681345197775438672654428347260163094169224478018781525699377464945611904915155185694178855297920099857978117969890637123749593228444433813490771264626879107872604964004908902490203446516825217245299679622857942803582670648883815803647653147868683942853324206357456674907015128019731023030781451088579790690683784319488768419465033074354080325450781320510966

theorem p322 : State [3340927,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 3340928 :=
  c 35 180231935625251896270783138063041224191770108759829610814682891068450723344451240922102231590494674722781741538008117989988451026149214036686354420988178314872869496585174052968652896503910169121297247795526776856073899355912794698670072607243454383223218668857102837230063580636382805312155972018646003003345574983186327176679234740938525125984770631956467168300217081629018018369332457638920794335860725522922398578177175387570759445217071907018469808871426568619408470915958541197152695881201619005374

theorem p323 : State [8999383,7995391,6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 8999384 :=
  c 36 126279401217333085743590402239660107830735135995376975981263436137893607991717690816076083419259229916993934305374201479979630642018907635626366077873343524167203838564074921057588715440236699350467203695047736840784873612977372770793990705940587210468106238699384723931976889224937244699736718605956090952717118183791289185339844952069912947340720511248348434176150841950947218832855608290724878720768300345007218528437928086410502158009339551832257366585278

theorem p324 : State [7995391,6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 8999384 :=
  c 33 13311779560499783152107264263697200921648033531034252296753187302659826921908334251515844167703470240930296843939001710407394000159416523128163458838746176497108599949437174951253377584852304243747694139492183191330026332446400336436198680184739844182205690939661784325930486346284031467651281321280542876097616971606182251376119031142242323746231042379454230708883348113290140668065681062756896322036883527113627197315819590849162360319280668529671750661849865205758896697809000176414599263390353305289563176756768990293950

theorem p325 : State [6152191,4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 7995392 :=
  c 27 5835376531480461294840746186187956901182478885203887911096050788429944055205440494847493785046151026194618493845758823733485273771656799151304894580115227642821219685142456989418495784202423233922078410885663042616672901394671085149578220503755519609255600098886515705514361766357738955927406498266741004895137242726552810959925182

theorem p326 : State [4194271,524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 6152192 :=
  c 18 297791004132997532931349267927296062888987782933443286447097148085070796044831235794417337303509417785381699409128368266754650046

theorem p327 : State [524287,131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 4194272 :=
  c 19 28004131446282838061466754121824693265787644394190299111378652882340203266799787688738119614

theorem p328 : State [131071,26161,16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 524287 :=
  flexSplit (j 2835749 (j 3340927 (flexSplit p322 (j 4194271 (flexSplit (j 5863807 (flexSplit (c 14 1255748950690118324704854619400019616725160685502) (j 6152191 (flexSplit (j 7995391 (flexSplit (j 8999383 (flexSplit p323 p324)) p325)) p326)))) p327))))) (c 2 110)

theorem p329 : State [16381,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 26162 :=
  c 29 9864661996238393707146175655451771241846013057444026562320897332034252407959025274709827194967772286954588837625533879014061014164434827108099637059977957899379539964628983918589381947926876856894249848937792013861335640245648257978652064139904952359192887845992478236624569818936765397693934146055085836172734

theorem p330 : State [20983,19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 20984 :=
  c 31 21322425739917262033809740447965336383601693252798045579530640267317896368464593060863670887429597188132722916398026157282374466437627489189066055934942886470798098864463139429550875941111952322696283316445659787808688727832370573246

theorem p331 : State [26161,19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 26162 :=
  c 46 924771934653066556921410112374402112885708903586012097748629855618295102875089215562605141408857495391811550568746802563689393023938291297629958317265246426834388300611002164479191984414296656871754597282944035669460842985388643738052642660372771184299092758178024927090736356257524560724904779172086209976940044890001875067851280249437131999201637468220251907271122636909476090560579071724485864768139213007083055468771259590370704362308143315507662231787867920257315773292453094109752145298222443117601109056463835836829037491313283193393527801000334510064898992779132255871932899463028909513099286814274775323377753265932377599849526191690936498542779728129293164088710651411120121216336195201298570638487486

theorem p332 : State [19423,8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 26162 :=
  c 42 174820130523299864779717798729410312325143129613744987174456281242049463335901250439226165368498964242258478703385229594242214918678718546949054430488734090157838177727035658322585767335543116060447984600140227515388459559011929859271795459294387815147263747621392846361808217572079596230689469337315493873700074606289866331174553558415418292430233738422958521340025353447886746322056978060991874870271182422302244396563988595307453676027870399534783175572077884851082739737890508143432251401127759152498466004631863018017850208256368417340292549303667421501448988147925734971823332752830

theorem p333 : State [8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 19424 :=
  c 44 462326163894677386702651893385423031275513275547718950455419861276788087433935123909794236635100884378025334579712656796837356248243520291667176229574037855503716477970110431950772640140415505401784070280163021021267709659634263685101890549494138404040532934981644961988190134782435011583885459578527445938421457120832074281412486864566633328183601043315879870

theorem p334 : State [8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 16381 :=
  flexSplit (j 20983 (flexSplit (c 14 8169310656245123739582) (j 26161 (flexSplit (j 131071 (flexSplit (j 499711 (flexSplit p321 (j 524287 p328))) (c 13 8695132994961055983812416077246))) p329)))) (j 19423 (flexSplit (j 20983 (flexSplit p330 (j 26161 (flexSplit p331 p332)))) p333))

theorem p335 : State [8191,751,607,127,103,61,47,43,31,19,13,11,7,5] 13183 :=
  flexSplit (j 31231 (flexSplit p318 (j 52201 (flexSplit (j 91621 (flexSplit (c 17 41049184888481995929779424604806250590939388770250686) (j 131071 (flexSplit (j 190753 p319) (c 19 11582237301852669261417483985556931421841158597965238011552797028286))))) p320)))) (j 15493 (flexSplit (c 15 1167041034606761284201633449707237535222) (j 16381 p334)))

theorem p336 : State [131071,31231,8191,5503,823,607,127,103,61,47,43,31,19,13,11,7,5] 131072 :=
  c 43 1021963242428181801623382611470409188470520085012221764776490129202471684018682297264476117597843577583518842139178868572805652586793889579873587712492044739724493599059708452629832590854408130773552303148676453925450203696457769042903468502128362164627111590776750210707079336938668317786565638856199003780832968285807984515274406326384172596808969997148375929934359288259656728909612007674852116523879726411317489445211933484633340024189839139091304942589722310859692971981887533288056718336719765198101906263554947149902466605128301862143185209452788497345696853134217871352858381094910457544301152165266752761627664806478789641990078

theorem p337 : State [31231,8191,5503,823,607,127,103,61,47,43,31,19,13,11,7,5] 131072 :=
  c 23 277069190804670044966987051553015283288029912963596094598492561048849628455076687420775238983845047721192659890686881726

theorem p338 : State [607,127,103,61,47,43,31,19,13,11,7,5] 824 :=
  c 40 875011066777752123004904510466846166023372443854628775670245838472503851793232691718219275710394823145735924931080812006190919876191710849286232834166491708191855111640788230018396269992069788072740846129617042420062016651573975607530602971148185556553310436814215207018020460163516788747201073690904812379395062723047645001131090593881785058000415422205791457594766506271273063731209741271687182681275722588187330947679914561982865275088830

theorem p339 : State [607,127,103,61,47,43,31,19,13,11,7,5] 751 :=
  flexSplit (j 5503 (flexSplit p315 (j 6007 (flexSplit (j 15493 (flexSplit (c 12 146190983319091726313633651495970758590) (j 19423 (flexSplit p316 p317)))) (j 8191 (flexSplit (j 13183 p335) (c 13 5511195324488698723812005438280872825302985063094769132761022))))))) (j 823 (flexSplit (j 5503 (flexSplit (j 8191 (flexSplit (j 31231 (flexSplit (j 131071 (flexSplit p336 p337)) (c 7 118090100662))) (c 11 16982681613348189460972400574))) (c 18 13353472449999315893450232128047095255847061563414031814500560388326977395049910497214))) p338))

theorem p340 : State [127,103,61,47,43,31,19,13,11,7,5] 608 :=
  c 47 179979337261154523660139475610627564567477692214657920219768035327564116870263501737712203915151589890864633508266742113612900177176169762412085575621529787627534642668077401933646622757824776826465156560080033757397756412830622707024830596253853728194121568342268457086475801092187600030548140758943476377268653044054278075554631932243084455561696017705875358896917513652376122959512848652167453657798381943015639180248913414839519090712142380935753412394310674097249030389675553207592303810404836700094

theorem p341 : State [103,61,47,43,31,19,13,11,7,5] 128 :=
  c 26 1133282353400707526744565495553949663293034667456808724745188481248154627296442680192436638232026509473210473806393824476606

theorem p342 : State [43,31,19,13,11,7,5] 47 :=
  flexSplit (j 61 (flexSplit (j 103 (flexSplit (j 127 (flexSplit (j 487 (flexSplit (c 9 483697840877494) (j 607 (flexSplit (j 751 p339) p340)))) p341)) (c 14 557664730566994011396015870930878))) (c 7 944720310206))) (c 17 26081000878904974514274985013318612209433520233235319331791066308182561977416806334)

theorem p343 : State [11,7,5] 14 :=
  c 19 27944964655949407669290809667187846380246554746921520082792020505632841623118204693636706238

theorem p344 : State [7,5] 12 :=
  c 21 985307716292061853830920695368105105031918913881444801694438466513920451594840389506179420358835678474174

theorem p345 : State [7,5] 11 :=
  flexSplit (j 13 (flexSplit (j 19 (flexSplit (j 31 (flexSplit (j 37 (flexSplit (j 43 p314) (j 43 (flexSplit (j 47 p342) (c 13 642943658194435572496039105766398294881857479372734))))) (c 13 11582237296481080828543181101574080079708226522673862030418710884286))) (c 17 5522843970132197150136042510627672452162537219926594149937086))) p343)) p344

theorem root : State [] 5 :=
  flexSplit (j 7 (flexSplit (j 11 p345) (c 5 3603838))) (c 9 33239408029878336444166078)

end GroupedFixedSearch243

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H1 :=
  OMA.ShiftedCofactor.target_of_flexible_prefix GroupedFixedSearch243.root
