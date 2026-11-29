import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H1.R1.H2
-- Credit: @remuonageru

/-! A fixed-source valuation sieve eliminates 702 odd squareful cores through
one million from the direct count of binary seeds p with p+1=2q. The argument
traces the forced ordinary primes from 5U and their successors before comparing
prime multiplicities. The identity c=x²y³ proves coverage of the finite table.
The ordinary-prime supply argument follows adammcarter's earlier balance and
forest proof in the public Erdős 1052 project. -/

namespace OMA.CapCensus.Supply
namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

end Generic
end OMA.CapCensus.Supply

namespace OMA.CapCensus.Closure
open Finset

/-- Trace a missing prime upwards inside the finite certificate. Its largest
missing member is forced either by the fixed source or by a larger member. -/
theorem support {V U c k : ℕ} (hc : 0<c) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
      (q∣V*U ∨ ∃r∈T,q<r ∧ q∣r+1)) : T⊆S := by
  classical
  have eq : (V*U)*1*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) := by simpa using flat
  by_contra ns
  obtain ⟨r,rt,rs⟩ := Finset.not_subset.mp ns
  let B := T\S
  have bn : B.Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨rt,rs⟩⟩
  let q := B.max' bn
  have qm : q∈B := B.max'_mem bn
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp qm
  obtain ⟨qp,q2,off,source⟩ := cert q qt
  have qc : q∉c.primeFactors := fun h=>off (Nat.dvd_of_mem_primeFactors h)
  apply qs
  rcases source with d | ⟨y,yt,lt,d⟩
  · exact OMA.CapCensus.Supply.Generic.S_mem ord (N:=c.primeFactors)
      (fun p pp dvd=>Nat.mem_primeFactors.mpr ⟨pp,dvd,hc.ne'⟩) eq qp q2 qc
      ((d.mul_right _).mul_right _)
  · have ys : y∈S := by
      by_contra no
      exact lt.not_ge (B.le_max' y (Finset.mem_sdiff.mpr ⟨yt,no⟩))
    exact OMA.CapCensus.Supply.Generic.S_mem ord (N:=c.primeFactors)
      (fun p pp dvd=>Nat.mem_primeFactors.mpr ⟨pp,dvd,hc.ne'⟩) eq qp q2 qc
      ((d.trans (Finset.dvd_prod_of_mem (fun s=>s+1) ys)).mul_left _)

end OMA.CapCensus.Closure


/-! A finite certificate of obligatory ordinary primes gives a necessary valuation inequality at every odd prime. -/
namespace OMA.CapCensus.Closure
open Finset

theorem capacity {B V k U c : ℕ} (hc : 0<c) (bp : 0<B) (up : 0<U) (vb : B∣V)
    {S T : Finset ℕ} (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣B*U ∨ ∃r∈T,q<r ∧ q∣r+1))
    {r : ℕ} (pr : r.Prime) (nt : r≠2) :
    (B*U*(∏q∈T,(q+1))).factorization r ≤ c.factorization r + (if r∣c then 0 else 1) := by
  classical
  have sub := support hc (fun q qs=>⟨(ord q qs).1,(ord q qs).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,s⟩:=cert q qt
    exact ⟨p,n2,off,s.imp (fun d=>d.trans (Nat.mul_dvd_mul_right vb U)) id⟩)
  have dv : B*U*(∏q∈T,(q+1))∣2^k*c*(∏q∈S,q) := by
    rw [←flat,←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1)]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_right vb U) (dvd_mul_left ..)
  have pn : (∏q∈S,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q mem=>(ord q mem).1.ne_zero)
  have sn : 0<∏q∈T,(q+1) := Finset.prod_pos (fun q _=>by omega)
  have kn : (2^k:ℕ)≠0 := by positivity
  have v := ((Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos bp up) sn).ne'
    (mul_ne_zero (mul_ne_zero kn hc.ne') pn)).mpr dv) r
  have hv : (∏q∈S,q).factorization r=if r∈S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q h=>(ord q h).1.ne_zero),Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q h=>by rw [(ord q h).1.factorization,Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r _
  have nod : ¬r∣2^k := fun d=>nt ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  simp only [Nat.factorization_mul (mul_ne_zero kn hc.ne') pn,Nat.factorization_mul kn hc.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nod,zero_add,hv] at v
  by_cases h : r∣c
  · have out : r∉S := fun mem=>(ord r mem).2.2 h
    simpa only [if_pos h,if_neg out,add_zero] using v
  · simp only [if_neg h]
    split_ifs at v <;> omega

end OMA.CapCensus.Closure


/-! Enumeration of odd squareful cores and fixed-source capacity obstructions. -/
namespace OMA.CapCensus
open Finset

/-- The exponents two and three generate every integer at least two. -/
theorem square_cube {c : ℕ} (hc : 0<c) (sf : ∀p∈c.primeFactors,2≤c.factorization p) :
    ∃x y : ℕ,c=x^2*y^3 := by
  let x (p : ℕ) := (c.factorization p - 3*(c.factorization p%2))/2
  let y (p : ℕ) := c.factorization p%2
  refine ⟨∏p∈c.primeFactors,p^x p,∏p∈c.primeFactors,p^y p,?_⟩
  rw [←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
  calc
    c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      have h := sf p hp
      dsimp [x,y]
      omega

/-- The numeric portion of a valuation certificate uses only divisibility. -/
theorem exclude {c U V k : ℕ} (five : 5∣V) {S : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (r e : ℕ) (T : Finset ℕ) (rp : r.Prime) (allp : ∀q∈T,q.Prime)
    (num : 0<c ∧ 0<U ∧ r≠2 ∧ 0<e ∧ ¬r^(e+1)∣c ∧ r^(e+1)∣5*U*(∏q∈T,(q+1)) ∧
      ∀q∈T,q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃s∈T,q<s ∧ q∣s+1)) : False := by
  rcases num with ⟨hc,hu,r2,he,rfree,need,closed⟩
  have h:=OMA.CapCensus.Closure.capacity hc (by decide : 0<5) hu five ord flat
    (fun q hq=>⟨allp q hq,closed q hq⟩) rp r2
  have prodpos : 0<∏q∈T,(q+1) := Finset.prod_pos (fun q _=>by omega)
  have lb := (rp.pow_dvd_iff_le_factorization (Nat.mul_pos (Nat.mul_pos (by decide) hu) prodpos).ne').mp need
  by_cases d : r∣c
  · rw [if_pos d] at h
    exact rfree ((rp.pow_dvd_iff_le_factorization hc.ne').mpr (by omega))
  · rw [if_neg d,Nat.factorization_eq_zero_of_not_dvd d] at h
    omega

end OMA.CapCensus


/-! Small certificates for the demand filter. -/
namespace OMA.CapCensus
open Finset

private theorem prime_member (L : List ℕ) (pr : L.foldr (fun q x=>q.Prime ∧ x) True) :
    ∀q∈L,q.Prime := by
  induction L with
  | nil => simp
  | cons a t ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl|h
    · exact pr.1
    · exact ih pr.2 q h

theorem row {c V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (u r e : ℕ) (L : List ℕ) (prime : r.Prime)
    (primes : L.foldr (fun q x=>q.Prime ∧ x) True)
    (unit : (∏p∈c.primeFactors,(1+p^c.factorization p))=u := by decide +kernel)
    (num : 0<c ∧ 0<u ∧ r≠2 ∧ 0<e ∧ ¬r^(e+1)∣c ∧ r^(e+1)∣5*u*(∏q∈L.toFinset,(q+1)) ∧
      ∀q∈L.toFinset,q≠2 ∧ ¬q∣c ∧ (q∣5*u ∨ ∃s∈L.toFinset,q<s ∧ q∣s+1) := by decide +kernel) : False := by
  rw [unit] at flat
  exact exclude five ord flat r e L.toFinset prime
    (fun q mem=>prime_member L primes q (List.mem_toFinset.mp mem)) num

theorem bound_x {x y n : ℕ} (bound : x^2*y^3≤1000000)
    (lim : 1000000 < (n+1)^2*y^3) : x≤n := by
  by_contra! bad
  exact (Nat.not_lt_of_ge bound) (lim.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bad 2)))

end OMA.CapCensus


/-! Supporting small prime certificates and the surviving core values. -/
namespace OMA.CapCensus
open Finset
theorem cp3 : Nat.Prime 3 := by norm_num1
theorem cp5 : Nat.Prime 5 := by norm_num1
theorem cp7 : Nat.Prime 7 := by norm_num1
theorem cp11 : Nat.Prime 11 := by norm_num1
theorem cp13 : Nat.Prime 13 := by norm_num1
theorem cp17 : Nat.Prime 17 := by norm_num1
theorem cp19 : Nat.Prime 19 := by norm_num1
theorem cp23 : Nat.Prime 23 := by norm_num1
theorem cp29 : Nat.Prime 29 := by norm_num1
theorem cp37 : Nat.Prime 37 := by norm_num1
theorem cp41 : Nat.Prime 41 := by norm_num1
theorem cp43 : Nat.Prime 43 := by norm_num1
theorem cp47 : Nat.Prime 47 := by norm_num1
theorem cp53 : Nat.Prime 53 := by norm_num1
theorem cp61 : Nat.Prime 61 := by norm_num1
theorem cp67 : Nat.Prime 67 := by norm_num1
theorem cp73 : Nat.Prime 73 := by norm_num1
theorem cp79 : Nat.Prime 79 := by norm_num1
theorem cp97 : Nat.Prime 97 := by norm_num1
theorem cp101 : Nat.Prime 101 := by norm_num1
theorem cp103 : Nat.Prime 103 := by norm_num1
theorem cp107 : Nat.Prime 107 := by norm_num1
theorem cp109 : Nat.Prime 109 := by norm_num1
theorem cp113 : Nat.Prime 113 := by norm_num1
theorem cp131 : Nat.Prime 131 := by norm_num1
theorem cp137 : Nat.Prime 137 := by norm_num1
theorem cp139 : Nat.Prime 139 := by norm_num1
theorem cp149 : Nat.Prime 149 := by norm_num1
theorem cp151 : Nat.Prime 151 := by norm_num1
theorem cp157 : Nat.Prime 157 := by norm_num1
theorem cp173 : Nat.Prime 173 := by norm_num1
theorem cp181 : Nat.Prime 181 := by norm_num1
theorem cp191 : Nat.Prime 191 := by norm_num1
theorem cp193 : Nat.Prime 193 := by norm_num1
theorem cp197 : Nat.Prime 197 := by norm_num1
theorem cp211 : Nat.Prime 211 := by norm_num1
theorem cp223 : Nat.Prime 223 := by norm_num1
theorem cp229 : Nat.Prime 229 := by norm_num1
theorem cp233 : Nat.Prime 233 := by norm_num1
theorem cp241 : Nat.Prime 241 := by norm_num1
theorem cp257 : Nat.Prime 257 := by norm_num1
theorem cp269 : Nat.Prime 269 := by norm_num1
theorem cp277 : Nat.Prime 277 := by norm_num1
theorem cp281 : Nat.Prime 281 := by norm_num1
theorem cp293 : Nat.Prime 293 := by norm_num1
theorem cp307 : Nat.Prime 307 := by norm_num1
theorem cp313 : Nat.Prime 313 := by norm_num1
theorem cp349 : Nat.Prime 349 := by norm_num1
theorem cp353 : Nat.Prime 353 := by norm_num1
theorem cp373 : Nat.Prime 373 := by norm_num1
theorem cp383 : Nat.Prime 383 := by norm_num1
theorem cp401 : Nat.Prime 401 := by norm_num1
theorem cp421 : Nat.Prime 421 := by norm_num1
theorem cp433 : Nat.Prime 433 := by norm_num1
theorem cp439 : Nat.Prime 439 := by norm_num1
theorem cp443 : Nat.Prime 443 := by norm_num1
theorem cp449 : Nat.Prime 449 := by norm_num1
theorem cp457 : Nat.Prime 457 := by norm_num1
theorem cp461 : Nat.Prime 461 := by norm_num1
theorem cp521 : Nat.Prime 521 := by norm_num1
theorem cp523 : Nat.Prime 523 := by norm_num1
theorem cp557 : Nat.Prime 557 := by norm_num1
theorem cp577 : Nat.Prime 577 := by norm_num1
theorem cp593 : Nat.Prime 593 := by norm_num1
theorem cp601 : Nat.Prime 601 := by norm_num1
theorem cp613 : Nat.Prime 613 := by norm_num1
theorem cp617 : Nat.Prime 617 := by norm_num1
theorem cp619 : Nat.Prime 619 := by norm_num1
theorem cp647 : Nat.Prime 647 := by norm_num1
theorem cp653 : Nat.Prime 653 := by norm_num1
theorem cp739 : Nat.Prime 739 := by norm_num1
theorem cp809 : Nat.Prime 809 := by norm_num1
theorem cp859 : Nat.Prime 859 := by norm_num1
theorem cp877 : Nat.Prime 877 := by norm_num1
theorem cp911 : Nat.Prime 911 := by norm_num1
theorem cp941 : Nat.Prime 941 := by norm_num1
theorem cp1009 : Nat.Prime 1009 := by norm_num1
theorem cp1061 : Nat.Prime 1061 := by norm_num1
theorem cp1129 : Nat.Prime 1129 := by norm_num1
theorem cp1171 : Nat.Prime 1171 := by norm_num1
theorem cp1201 : Nat.Prime 1201 := by norm_num1
theorem cp1237 : Nat.Prime 1237 := by norm_num1
theorem cp1259 : Nat.Prime 1259 := by norm_num1
theorem cp1277 : Nat.Prime 1277 := by norm_num1
theorem cp1289 : Nat.Prime 1289 := by norm_num1
theorem cp1429 : Nat.Prime 1429 := by norm_num1
theorem cp1609 : Nat.Prime 1609 := by norm_num1
theorem cp1613 : Nat.Prime 1613 := by norm_num1
theorem cp1627 : Nat.Prime 1627 := by norm_num1
theorem cp1741 : Nat.Prime 1741 := by norm_num1
theorem cp1861 : Nat.Prime 1861 := by norm_num1
theorem cp1877 : Nat.Prime 1877 := by norm_num1
theorem cp1889 : Nat.Prime 1889 := by norm_num1
theorem cp2017 : Nat.Prime 2017 := by norm_num1
theorem cp2141 : Nat.Prime 2141 := by norm_num1
theorem cp2203 : Nat.Prime 2203 := by norm_num1
theorem cp2371 : Nat.Prime 2371 := by norm_num1
theorem cp2393 : Nat.Prime 2393 := by norm_num1
theorem cp2411 : Nat.Prime 2411 := by norm_num1
theorem cp2521 : Nat.Prime 2521 := by norm_num1
theorem cp2551 : Nat.Prime 2551 := by norm_num1
theorem cp2609 : Nat.Prime 2609 := by norm_num1
theorem cp2657 : Nat.Prime 2657 := by norm_num1
theorem cp2693 : Nat.Prime 2693 := by norm_num1
theorem cp2789 : Nat.Prime 2789 := by norm_num1
theorem cp3037 : Nat.Prime 3037 := by norm_num1
theorem cp3121 : Nat.Prime 3121 := by norm_num1
theorem cp3181 : Nat.Prime 3181 := by norm_num1
theorem cp3217 : Nat.Prime 3217 := by norm_num1
theorem cp3229 : Nat.Prime 3229 := by norm_num1
theorem cp3833 : Nat.Prime 3833 := by norm_num1
theorem cp3877 : Nat.Prime 3877 := by norm_num1
theorem cp3881 : Nat.Prime 3881 := by norm_num1
theorem cp4423 : Nat.Prime 4423 := by norm_num1
theorem cp4831 : Nat.Prime 4831 := by norm_num1
theorem cp4877 : Nat.Prime 4877 := by norm_num1
theorem cp4951 : Nat.Prime 4951 := by norm_num1
theorem cp4957 : Nat.Prime 4957 := by norm_num1
theorem cp5101 : Nat.Prime 5101 := by norm_num1
theorem cp5749 : Nat.Prime 5749 := by norm_num1
theorem cp6481 : Nat.Prime 6481 := by norm_num1
theorem cp6793 : Nat.Prime 6793 := by norm_num1
theorem cp7321 : Nat.Prime 7321 := by norm_num1
theorem cp7369 : Nat.Prime 7369 := by norm_num1
theorem cp8581 : Nat.Prime 8581 := by norm_num1
theorem cp9661 : Nat.Prime 9661 := by norm_num1
theorem cp9901 : Nat.Prime 9901 := by norm_num1
theorem cp11257 : Nat.Prime 11257 := by norm_num1
theorem cp11489 : Nat.Prime 11489 := by norm_num1
theorem cp13421 : Nat.Prime 13421 := by norm_num1
theorem cp14281 : Nat.Prime 14281 := by norm_num1
theorem cp14737 : Nat.Prime 14737 := by norm_num1
theorem cp17029 : Nat.Prime 17029 := by norm_num1
theorem cp17033 : Nat.Prime 17033 := by norm_num1
theorem cp19801 : Nat.Prime 19801 := by norm_num1
theorem cp20143 : Nat.Prime 20143 := by norm_num1
theorem cp34057 : Nat.Prime 34057 := by norm_num1
theorem cp35911 : Nat.Prime 35911 := by norm_num1
theorem cp36721 : Nat.Prime 36721 := by norm_num1
theorem cp41761 : Nat.Prime 41761 := by norm_num1
theorem cp60901 : Nat.Prime 60901 := by norm_num1
theorem cp61381 : Nat.Prime 61381 := by norm_num1
theorem cp71821 : Nat.Prime 71821 := by norm_num1
theorem cp83641 : Nat.Prime 83641 := by norm_num1
theorem cp100801 : Nat.Prime 100801 := by norm_num1
theorem cp106261 : Nat.Prime 106261 := by norm_num1
theorem cp122761 : Nat.Prime 122761 := by norm_num1
theorem cp135721 : Nat.Prime 135721 := by norm_num1
theorem cp136531 : Nat.Prime 136531 := by norm_num1
theorem cp139921 : Nat.Prime 139921 := by norm_num1
theorem cp161881 : Nat.Prime 161881 := by norm_num1
theorem cp163021 : Nat.Prime 163021 := by norm_num1
theorem cp199081 : Nat.Prime 199081 := by norm_num1
theorem cp205441 : Nat.Prime 205441 := by norm_num1
theorem cp218461 : Nat.Prime 218461 := by norm_num1
theorem cp245521 : Nat.Prime 245521 := by norm_num1
theorem cp273061 : Nat.Prime 273061 := by norm_num1
theorem cp282001 : Nat.Prime 282001 := by norm_num1
theorem cp337021 : Nat.Prime 337021 := by norm_num1
theorem cp353641 : Nat.Prime 353641 := by norm_num1
theorem cp388081 : Nat.Prime 388081 := by norm_num1
theorem cp431521 : Nat.Prime 431521 := by norm_num1
theorem cp491041 : Nat.Prime 491041 := by norm_num1
end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<12) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 10 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 50 5 1 [] cp5 trivial).elim
  · decide +kernel
  · decide +kernel
  · exact (row five ord flat 170 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 290 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 362 7 1 [13,181] cp7 ⟨cp13,cp181,trivial⟩).elim
  · exact (row five ord flat 500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 530 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x12 {i : ℕ} (lo : 12 ≤ i) (hi : i<24) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 730 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 842 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 962 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 1220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1300 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 1370 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1682 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 1850 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 2132 7 1 [13,41] cp7 ⟨cp13,cp41,trivial⟩).elim
  · exact (row five ord flat 2210 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x24 {i : ℕ} (lo : 24 ≤ i) (hi : i<36) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 2402 3 1 [5,11,43,601,1201] cp3 ⟨cp5,cp11,cp43,cp601,cp1201,trivial⟩).elim
  · exact (row five ord flat 2900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 2810 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 3620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 3482 3 1 [17,67,1741] cp3 ⟨cp17,cp67,cp1741,trivial⟩).elim
  · exact (row five ord flat 3722 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim
  · exact (row five ord flat 4100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 4420 3 1 [17] cp3 ⟨cp17,trivial⟩).elim
  · exact (row five ord flat 4490 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 5300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 5042 7 1 [97,2521] cp7 ⟨cp97,cp2521,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x36 {i : ℕ} (lo : 36 ≤ i) (hi : i<48) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 5330 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 6100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 6242 7 1 [223,3121] cp7 ⟨cp223,cp3121,trivial⟩).elim
  · exact (row five ord flat 6562 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 6890 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 7540 5 2 [29] cp5 ⟨cp29,trivial⟩).elim
  · exact (row five ord flat 8420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 7922 3 1 [233] cp3 ⟨cp233,trivial⟩).elim
  · exact (row five ord flat 8500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 9620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 9412 13 1 [181] cp13 ⟨cp181,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x48 {i : ℕ} (lo : 48 ≤ i) (hi : i<60) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 9410 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 10202 5 1 [29,2551,5101] cp5 ⟨cp29,cp2551,cp5101,trivial⟩).elim
  · exact (row five ord flat 10610 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 13000 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 11450 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 11882 5 1 [229,457] cp5 ⟨cp229,cp457,trivial⟩).elim
  · exact (row five ord flat 13700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 12770 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 13780 3 1 [53] cp3 ⟨cp53,trivial⟩).elim
  · exact (row five ord flat 13940 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 14500 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x60 {i : ℕ} (lo : 60 ≤ i) (hi : i<72) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 14642 3 1 [5,131,523,7321] cp3 ⟨cp5,cp131,cp523,cp7321,trivial⟩).elim
  · exact (row five ord flat 16820 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 15626 7 1 [13,601] cp7 ⟨cp13,cp601,trivial⟩).elim
  · exact (row five ord flat 16130 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 18500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 17162 7 1 [307,613,8581] cp7 ⟨cp307,cp613,cp8581,trivial⟩).elim
  · exact (row five ord flat 18100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 18980 5 2 [19,37,73] cp5 ⟨cp19,cp37,cp73,trivial⟩).elim
  · exact (row five ord flat 18770 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 19322 5 1 [19,151,4831,9661] cp5 ⟨cp19,cp151,cp4831,cp9661,trivial⟩).elim
  · exact (row five ord flat 22100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 20740 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x72 {i : ℕ} (lo : 72 ≤ i) (hi : i<84) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 21892 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 24020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 22202 5 1 [109,653] cp5 ⟨cp109,cp653,trivial⟩).elim
  · exact (row five ord flat 22802 5 1 [439,877] cp5 ⟨cp439,cp877,trivial⟩).elim
  · exact (row five ord flat 23780 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 25012 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 24650 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 28100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 26500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 26570 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 27890 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x84 {i : ℕ} (lo : 84 ≤ i) (hi : i<96) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 28562 7 1 [97,193,14281] cp7 ⟨cp97,cp193,cp14281,trivial⟩).elim
  · exact (row five ord flat 29684 7 1 [41,181] cp7 ⟨cp41,cp181,trivial⟩).elim
  · exact (row five ord flat 29930 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 34820 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 32042 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 37220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 35620 3 1 [23,137] cp3 ⟨cp23,cp137,trivial⟩).elim
  · exact (row five ord flat 35380 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 36500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 36482 5 1 [29] cp5 ⟨cp29,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x96 {i : ℕ} (lo : 96 ≤ i) (hi : i<108) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 37250 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 44200 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 38810 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 39602 5 1 [619,4951,9901,19801] cp5 ⟨cp619,cp4951,cp9901,cp19801,trivial⟩).elim
  · exact (row five ord flat 44900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 42100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 43732 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 43460 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 44164 7 1 [13,181] cp7 ⟨cp13,cp181,trivial⟩).elim
  · exact (row five ord flat 44522 3 1 [197] cp3 ⟨cp197,trivial⟩).elim
  · exact (row five ord flat 50420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 48100 5 2 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x108 {i : ℕ} (lo : 108 ≤ i) (hi : i<120) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 48100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 53300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 49300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 49730 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 51530 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 52442 5 1 [1009,2017] cp5 ⟨cp1009,cp2017,trivial⟩).elim
  · exact (row five ord flat 61000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 54290 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 57460 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 62420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 57122 13 1 [] cp13 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x120 {i : ℕ} (lo : 120 ≤ i) (hi : i<132) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 58082 3 1 [113,257] cp3 ⟨cp113,cp257,trivial⟩).elim
  · exact (row five ord flat 59050 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 61540 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 68900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 63002 17 1 [] cp17 trivial).elim
  · exact (row five ord flat 64660 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 75400 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 66050 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 68500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 69044 3 4 [5,41,53,211,421] cp3 ⟨cp5,cp41,cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 69170 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x132 {i : ℕ} (lo : 132 ≤ i) (hi : i<144) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 73060 3 1 [47,281] cp3 ⟨cp47,cp281,trivial⟩).elim
  · exact (row five ord flat 79220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 72362 7 1 [97] cp7 ⟨cp97,trivial⟩).elim
  · exact (row five ord flat 73442 3 1 [5,11,43,36721] cp3 ⟨cp5,cp11,cp43,cp36721,trivial⟩).elim
  · exact (row five ord flat 85000 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 76730 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 78884 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 78962 7 1 [3037] cp7 ⟨cp3037,trivial⟩).elim
  · exact (row five ord flat 80090 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 94120 13 1 [181] cp13 ⟨cp181,trivial⟩).elim
  · exact (row five ord flat 84100 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x144 {i : ℕ} (lo : 144 ≤ i) (hi : i<156) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 83522 5 1 [79,157,41761] cp5 ⟨cp79,cp157,cp41761,trivial⟩).elim
  · exact (row five ord flat 94100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 85850 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 90532 13 1 [1741] cp13 ⟨cp1741,trivial⟩).elim
  · exact (row five ord flat 89060 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 90100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 92500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 102020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 96772 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim
  · exact (row five ord flat 94250 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 106100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 96722 3 1 [137,353] cp3 ⟨cp137,cp353,trivial⟩).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x156 {i : ℕ} (lo : 156 ≤ i) (hi : i<168) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 97970 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 106600 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 100490 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 102724 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 114500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 104980 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 106420 3 1 [17] cp3 ⟨cp17,trivial⟩).elim
  · exact (row five ord flat 118820 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 110500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 109562 3 1 [1889] cp3 ⟨cp1889,trivial⟩).elim
  · exact (row five ord flat 112340 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 116740 3 1 [449] cp3 ⟨cp449,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x168 {i : ℕ} (lo : 168 ≤ i) (hi : i<180) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 113570 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 127700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 117364 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 117650 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 137800 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 120410 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 121802 5 1 [19,37,60901] cp5 ⟨cp19,cp37,cp60901,trivial⟩).elim
  · exact (row five ord flat 124100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 124610 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 131092 13 1 [2521] cp13 ⟨cp2521,trivial⟩).elim
  · exact (row five ord flat 145000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 128882 5 1 [19,37,4957] cp5 ⟨cp19,cp37,cp4957,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x180 {i : ℕ} (lo : 180 ≤ i) (hi : i<192) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 130322 3 1 [3833] cp3 ⟨cp3833,trivial⟩).elim
  · exact (row five ord flat 146420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 138580 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 134690 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 137924 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 140500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 139130 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 156260 7 1 [13,601] cp7 ⟨cp13,cp601,trivial⟩).elim
  · exact (row five ord flat 143140 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 143642 67 1 [35911,71821] cp67 ⟨cp35911,cp71821,trivial⟩).elim
  · exact (row five ord flat 161300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 146690 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x192 {i : ℕ} (lo : 192 ≤ i) (hi : i<204) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 158600 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 151700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 151322 3 1 [2609] cp3 ⟨cp2609,trivial⟩).elim
  · exact (row five ord flat 153700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 171620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 162292 7 1 [223,3121] cp7 ⟨cp223,cp3121,trivial⟩).elim
  · exact (row five ord flat 157610 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 181000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 160802 3 1 [53] cp3 ⟨cp53,trivial⟩).elim
  · exact (row five ord flat 163540 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 170612 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 167140 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x204 {i : ℕ} (lo : 204 ≤ i) (hi : i<216) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 167282 5 1 [1609,3217,83641] cp5 ⟨cp1609,cp3217,cp83641,trivial⟩).elim
  · exact (row five ord flat 187700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 174100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 179140 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 193220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 175562 3 1 [2141] cp3 ⟨cp2141,trivial⟩).elim
  · exact (row five ord flat 177242 17 1 [67,401] cp17 ⟨cp67,cp401,trivial⟩).elim
  · exact (row five ord flat 181220 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 186100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 207400 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 185762 7 1 [293] cp7 ⟨cp293,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x216 {i : ℕ} (lo : 216 ≤ i) (hi : i<228) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 187490 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 218920 3 2 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 191860 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 192722 3 1 [557] cp3 ⟨cp557,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 196250 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 205972 3 1 [233] cp3 ⟨cp233,trivial⟩).elim
  · exact (row five ord flat 222020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 201602 5 1 [139,277,3877,100801] cp5 ⟨cp139,cp277,cp3877,cp100801,trivial⟩).elim
  · exact (row five ord flat 205204 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 228020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 221000 5 2 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x228 {i : ℕ} (lo : 228 ≤ i) (hi : i<240) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 208850 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 211700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 212522 3 1 [17,67,106261] cp3 ⟨cp17,cp67,cp106261,trivial⟩).elim
  · exact (row five ord flat 214370 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 250120 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 218090 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 224500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 246500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 225700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 226612 7 1 [13,181] cp7 ⟨cp13,cp181,trivial⟩).elim
  · exact (row five ord flat 230420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 229442 5 1 [1289] cp5 ⟨cp1289,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x240 {i : ℕ} (lo : 240 ≤ i) (hi : i<252) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 232900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 265000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 244660 5 2 [79,157,941] cp5 ⟨cp79,cp157,cp941,trivial⟩).elim
  · exact (row five ord flat 237170 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 265700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 241082 3 1 [809] cp3 ⟨cp809,trivial⟩).elim
  · exact (row five ord flat 244180 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 260104 7 1 [13,41] cp7 ⟨cp13,cp41,trivial⟩).elim
  · exact (row five ord flat 252100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 249002 5 1 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim
  · exact (row five ord flat 278900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 253010 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x252 {i : ℕ} (lo : 252 ≤ i) (hi : i<264) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 265252 3 1 [11,29,2551,5101] cp3 ⟨cp11,cp29,cp2551,cp5101,trivial⟩).elim
  · exact (row five ord flat 285620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 259082 3 1 [281,461] cp3 ⟨cp281,cp461,trivial⟩).elim
  · exact (row five ord flat 266500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 264260 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 275860 3 1 [1061] cp3 ⟨cp1061,trivial⟩).elim
  · exact (row five ord flat 269620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 299300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 271442 5 1 [859,135721] cp5 ⟨cp859,cp135721,trivial⟩).elim
  · exact (row five ord flat 273530 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 313000 5 4 [79,157,313] cp5 ⟨cp79,cp157,cp313,trivial⟩).elim
  · exact (row five ord flat 278980 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x264 {i : ℕ} (lo : 264 ≤ i) (hi : i<276) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 279842 11 1 [43,1627,139921] cp11 ⟨cp43,cp1627,cp139921,trivial⟩).elim
  · exact (row five ord flat 285524 7 1 [13,41,1741] cp7 ⟨cp13,cp41,cp1741,trivial⟩).elim
  · exact (row five ord flat 285940 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 297700 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 320420 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 292682 13 1 [11257] cp13 ⟨cp11257,trivial⟩).elim
  · exact (row five ord flat 327620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 308932 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 299210 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 305204 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim
  · exact (row five ord flat 304804 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x276 {i : ℕ} (lo : 276 ≤ i) (hi : i<288) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 312100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 356200 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 310250 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 314500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 353800 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 316970 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 332020 3 1 [1277] cp3 ⟨cp1277,trivial⟩).elim
  · exact (row five ord flat 328100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 323762 3 1 [17,373,161881] cp3 ⟨cp17,cp373,cp161881,trivial⟩).elim
  · exact (row five ord flat 326042 19 1 [37,2203,163021] cp19 ⟨cp37,cp2203,cp163021,trivial⟩).elim
  · exact (row five ord flat 364820 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 331780 3 1 [53] cp3 ⟨cp53,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x288 {i : ℕ} (lo : 288 ≤ i) (hi : i<300) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 332930 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 372500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 344500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 342820 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 344570 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 348244 13 1 [181] cp13 ⟨cp181,trivial⟩).elim
  · exact (row five ord flat 388100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 351650 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 377000 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 396020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 358802 3 1 [29,173] cp3 ⟨cp29,cp173,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x300 {i : ℕ} (lo : 300 ≤ i) (hi : i<312) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 361202 17 1 [577] cp17 ⟨cp577,trivial⟩).elim
  · exact (row five ord flat 368180 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 380692 7 1 [13,7321] cp7 ⟨cp13,cp7321,trivial⟩).elim
  · exact (row five ord flat 368450 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 421000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 375700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 375770 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 437320 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 380690 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 383162 5 1 [7369,14737] cp5 ⟨cp7369,cp14737,trivial⟩).elim
  · exact (row five ord flat 386900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 396100 5 1 [] cp5 trivial).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x312 {i : ℕ} (lo : 312 ≤ i) (hi : i<324) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 390626 3 1 [383,11489] cp3 ⟨cp383,cp11489,trivial⟩).elim
  · exact (row five ord flat 441640 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 397300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 398162 13 1 [199081] cp13 ⟨cp199081,trivial⟩).elim
  · exact (row five ord flat 445220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 419380 3 1 [269,1613] cp3 ⟨cp269,cp1613,trivial⟩).elim
  · exact (row five ord flat 408340 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 413444 7 1 [97,2521] cp7 ⟨cp97,cp2521,trivial⟩).elim
  · exact (row five ord flat 410882 5 1 [739,205441] cp5 ⟨cp739,cp205441,trivial⟩).elim
  · exact (row five ord flat 413450 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 481000 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 418610 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x324 {i : ℕ} (lo : 324 ≤ i) (hi : i<336) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 424804 3 1 [17,67,1741] cp3 ⟨cp17,cp67,cp1741,trivial⟩).elim
  · exact (row five ord flat 481000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 426410 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 446212 7 1 [307,613,8581] cp7 ⟨cp307,cp613,cp8581,trivial⟩).elim
  · exact (row five ord flat 437060 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 434282 11 1 [241] cp11 ⟨cp241,trivial⟩).elim
  · exact (row five ord flat 436922 5 1 [5749,218461] cp5 ⟨cp5749,cp218461,trivial⟩).elim
  · exact (row five ord flat 493000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 470600 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 446260 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 497300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 454084 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x336 {i : ℕ} (lo : 336 ≤ i) (hi : i<348) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 452930 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 458330 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 470500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 515300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 466490 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 488020 5 2 [79,157,313,1877] cp5 ⟨cp79,cp157,cp313,cp1877,trivial⟩).elim
  · exact (row five ord flat 524420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 477700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 477482 5 1 [619,1237] cp5 ⟨cp619,cp1237,trivial⟩).elim
  · exact (row five ord flat 500200 5 1 [] cp5 trivial).elim
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x348 {i : ℕ} (lo : 348 ≤ i) (hi : i<360) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 487780 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 542900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 491402 5 1 [149] cp5 ⟨cp149,trivial⟩).elim
  · exact (row five ord flat 495940 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 574600 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 510100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 502682 5 1 [79,6793] cp5 ⟨cp79,cp6793,trivial⟩).elim
  · exact (row five ord flat 511844 7 1 [223,3121] cp7 ⟨cp223,cp3121,trivial⟩).elim
  · exact (row five ord flat 509860 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 539240 3 1 [17] cp3 ⟨cp17,trivial⟩).elim
  · exact (row five ord flat 571220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 516962 3 1 [4877] cp3 ⟨cp4877,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x360 {i : ℕ} (lo : 360 ≤ i) (hi : i<372) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 530500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 580820 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 527092 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 528530 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 531442 7 1 [41,6481] cp7 ⟨cp41,cp6481,trivial⟩).elim
  · exact (row five ord flat 536500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 537290 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 547780 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 546122 3 1 [107,136531,273061] cp3 ⟨cp107,cp136531,cp273061,trivial⟩).elim
  · exact (row five ord flat 615400 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 552050 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x372 {i : ℕ} (lo : 372 ≤ i) (hi : i<384) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 577252 3 1 [17] cp3 ⟨cp17,trivial⟩).elim
  · exact (row five ord flat 564980 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 572500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 564002 3 1 [1259,20143,282001] cp3 ⟨cp1259,cp20143,cp282001,trivial⟩).elim
  · exact (row five ord flat 630020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 592852 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 573050 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 646600 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 579122 17 1 [17033] cp17 ⟨cp17033,trivial⟩).elim
  · exact (row five ord flat 594100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 618280 5 2 [29] cp5 ⟨cp29,trivial⟩).elim
  · exact (row five ord flat 591940 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x384 {i : ℕ} (lo : 384 ≤ i) (hi : i<396) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 591362 3 1 [17] cp3 ⟨cp17,trivial⟩).elim
  · exact (row five ord flat 660500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 597530 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 685000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 608884 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 615124 7 1 [97,2521] cp7 ⟨cp97,cp2521,trivial⟩).elim
  · exact (row five ord flat 614660 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 640900 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 619370 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 691700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 638500 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x396 {i : ℕ} (lo : 396 ≤ i) (hi : i<408) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 632740 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 730600 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 635210 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 640900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 649604 3 4 [17,41,233] cp3 ⟨cp17,cp41,cp233,trivial⟩).elim
  · exact (row five ord flat 650260 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 689000 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 723620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 654482 5 1 [1429] cp5 ⟨cp1429,trivial⟩).elim
  · exact (row five ord flat 657722 13 1 [103,617] cp13 ⟨cp103,cp617,trivial⟩).elim
  · exact (row five ord flat 734420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 690820 3 1 [443,2657] cp3 ⟨cp443,cp2657,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x408 {i : ℕ} (lo : 408 ≤ i) (hi : i<420) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 669700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 697000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 674042 7 1 [337021] cp7 ⟨cp337021,trivial⟩).elim
  · exact (row five ord flat 677330 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 683930 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 687242 17 1 [] cp17 trivial).elim
  · exact (row five ord flat 767300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 696580 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 725140 3 1 [2789] cp3 ⟨cp2789,trivial⟩).elim
  · exact (row five ord flat 702260 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 703922 5 1 [3229] cp5 ⟨cp3229,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x420 {i : ℕ} (lo : 420 ≤ i) (hi : i<432) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 707282 7 1 [293,1171,353641] cp7 ⟨cp293,cp1171,cp353641,trivial⟩).elim
  · exact (row five ord flat 789620 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 742612 7 1 [97,193,14281] cp7 ⟨cp97,cp193,cp14281,trivial⟩).elim
  · exact (row five ord flat 732100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 800900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 726100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 727610 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 771784 13 1 [181] cp13 ⟨cp181,trivial⟩).elim
  · exact (row five ord flat 734450 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 737882 3 1 [449,2693] cp3 ⟨cp449,cp2693,trivial⟩).elim
  · exact (row five ord flat 841000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 744770 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x432 {i : ℕ} (lo : 432 ≤ i) (hi : i<444) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 778180 5 2 [19,37,73] cp5 ⟨cp19,cp37,cp73,trivial⟩).elim
  · exact (row five ord flat 835220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 761524 7 1 [223,3121] cp7 ⟨cp223,cp3121,trivial⟩).elim
  · exact (row five ord flat 763300 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 771620 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 769130 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 858500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 776162 5 1 [19,37,3181,388081] cp5 ⟨cp19,cp37,cp3181,cp388081,trivial⟩).elim
  · exact (row five ord flat 779690 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 905320 13 1 [1741] cp13 ⟨cp1741,trivial⟩).elim
  · exact (row five ord flat 786770 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x444 {i : ℕ} (lo : 444 ≤ i) (hi : i<456) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 806500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 800564 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 800020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 833092 7 1 [13,433] cp7 ⟨cp13,cp433,trivial⟩).elim
  · exact (row five ord flat 901000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 810004 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 814900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 925000 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 822650 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 836564 5 1 [29,2551,5101] cp5 ⟨cp29,cp2551,cp5101,trivial⟩).elim
  · exact (row five ord flat 829922 5 1 [349] cp5 ⟨cp349,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x456 {i : ℕ} (lo : 456 ≤ i) (hi : i<468) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 840580 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 967720 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim
  · exact (row five ord flat 858100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 844562 3 1 [101,113] cp3 ⟨cp101,cp113,trivial⟩).elim
  · exact (row five ord flat 942500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 857140 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 857620 3 1 [23,137] cp3 ⟨cp23,cp137,trivial⟩).elim
  · exact (row five ord flat 870020 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 863042 3 1 [593,2371,431521] cp3 ⟨cp593,cp2371,cp431521,trivial⟩).elim
  · exact (row five ord flat 869524 3 1 [5,11,43,601,1201] cp3 ⟨cp5,cp11,cp43,cp601,cp1201,trivial⟩).elim
  · exact (row five ord flat 967220 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 919880 5 2 [29] cp5 ⟨cp29,trivial⟩).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x468 {i : ℕ} (lo : 468 ≤ i) (hi : i<480) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 877970 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 979700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 885482 5 1 [17029,34057] cp5 ⟨cp17029,cp34057,trivial⟩).elim
  · exact (row five ord flat 891460 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 949000 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 896810 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 906100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1004900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 908210 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 948532 5 2 [19,29,37] cp5 ⟨cp19,cp29,cp37,trivial⟩).elim
  · exact (row five ord flat 1027240 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 938500 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x480 {i : ℕ} (lo : 480 ≤ i) (hi : i<492) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 923522 5 1 [1129] cp5 ⟨cp1129,trivial⟩).elim
  · exact (row five ord flat 938900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 968500 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 935090 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1049800 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 942842 3 1 [2393] cp3 ⟨cp2393,trivial⟩).elim
  · exact (row five ord flat 966100 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 954530 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 966484 3 1 [233] cp3 ⟨cp233,trivial⟩).elim
  · exact (row five ord flat 974324 5 1 [229,457] cp5 ⟨cp229,cp457,trivial⟩).elim
  · exact (row five ord flat 966290 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y1_x492 {i : ℕ} (lo : 492 ≤ i) (hi : i<500) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 1009060 3 1 [647,3881] cp3 ⟨cp647,cp3881,trivial⟩).elim
  · exact (row five ord flat 1105000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 980500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 982082 5 1 [109,653,61381,122761,245521,491041] cp5 ⟨cp109,cp653,cp61381,cp122761,cp245521,cp491041,trivial⟩).elim
  · exact (row five ord flat 1095620 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 994010 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1000100 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<12) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · decide +kernel
  · exact (row five ord flat 728 7 1 [13] cp7 ⟨cp13,trivial⟩).elim
  · exact (row five ord flat 1400 5 1 [] cp5 trivial).elim
  · decide +kernel
  · decide +kernel
  · exact (row five ord flat 4760 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 8120 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 10136 7 1 [181] cp7 ⟨cp181,trivial⟩).elim
  · exact (row five ord flat 12200 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 14840 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x12 {i : ℕ} (lo : 12 ≤ i) (hi : i<24) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 19684 19 1 [37] cp19 ⟨cp37,trivial⟩).elim
  · exact (row five ord flat 23576 3 3 [5,53,211,421] cp3 ⟨cp5,cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 26936 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 29768 61 1 [] cp61 trivial).elim
  · exact (row five ord flat 36400 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 38360 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 41480 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 47096 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 51800 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 61880 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x24 {i : ℕ} (lo : 24 ≤ i) (hi : i<36) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 70760 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 78680 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 88816 7 1 [13] cp7 ⟨cp13,trivial⟩).elim
  · exact (row five ord flat 88328 7 1 [13,181] cp7 ⟨cp13,cp181,trivial⟩).elim
  · exact (row five ord flat 97496 7 1 [13,1741] cp7 ⟨cp13,cp1741,trivial⟩).elim
  · exact (row five ord flat 104216 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim
  · exact (row five ord flat 109400 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 125720 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 129320 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 141176 7 1 [97,2521] cp7 ⟨cp97,cp2521,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x36 {i : ℕ} (lo : 36 ≤ i) (hi : i<48) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 149240 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 170800 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 174776 7 1 [3121] cp7 ⟨cp3121,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 192920 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 211120 5 2 [29] cp5 ⟨cp29,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 221816 3 3 [17,233] cp3 ⟨cp17,cp233,trivial⟩).elim
  · exact (row five ord flat 238000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 234728 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 263536 7 1 [181] cp7 ⟨cp181,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x48 {i : ℕ} (lo : 48 ≤ i) (hi : i<60) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 263480 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 285656 5 1 [29,2551,5101] cp5 ⟨cp29,cp2551,cp5101,trivial⟩).elim
  · exact (row five ord flat 297080 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 317200 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 320600 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 332696 5 1 [229,457] cp5 ⟨cp229,cp457,trivial⟩).elim
  · exact (row five ord flat 334280 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 357560 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 385840 7 1 [13] cp7 ⟨cp13,trivial⟩).elim
  · exact (row five ord flat 371960 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 406000 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x60 {i : ℕ} (lo : 60 ≤ i) (hi : i<72) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 409976 7 1 [7321] cp7 ⟨cp7321,trivial⟩).elim
  · exact (row five ord flat 410408 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 437528 7 1 [601] cp7 ⟨cp601,trivial⟩).elim
  · exact (row five ord flat 451640 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 451400 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 480536 7 1 [8581] cp7 ⟨cp8581,trivial⟩).elim
  · exact (row five ord flat 506800 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 511784 19 1 [37] cp19 ⟨cp37,trivial⟩).elim
  · exact (row five ord flat 525560 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 541016 5 1 [19,151,4831,9661] cp5 ⟨cp19,cp151,cp4831,cp9661,trivial⟩).elim
  · exact (row five ord flat 539240 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 580720 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x72 {i : ℕ} (lo : 72 ≤ i) (hi : i<84) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 612976 7 1 [13] cp7 ⟨cp13,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 621656 5 1 [109,653] cp5 ⟨cp109,cp653,trivial⟩).elim
  · exact (row five ord flat 638456 5 1 [439,877] cp5 ⟨cp439,cp877,trivial⟩).elim
  · exact (row five ord flat 634520 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 700336 13 1 [] cp13 trivial).elim
  · exact (row five ord flat 690200 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 685640 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 742000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 743960 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 773968 61 1 [] cp61 trivial).elim
  · exact (row five ord flat 780920 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y3_x84 {i : ℕ} (lo : 84 ≤ i) (hi : i<96) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 799736 7 1 [97,193,14281] cp7 ⟨cp97,cp193,cp14281,trivial⟩).elim
  · exact (row five ord flat 792056 7 1 [13,181] cp7 ⟨cp13,cp181,trivial⟩).elim
  · exact (row five ord flat 838040 5 1 [] cp5 trivial).elim
  · decide +kernel
  · decide +kernel
  · exact (row five ord flat 897176 7 1 [433] cp7 ⟨cp433,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 908168 7 1 [1861] cp7 ⟨cp1861,trivial⟩).elim
  · exact (row five ord flat 997360 7 1 [13] cp7 ⟨cp13,trivial⟩).elim
  · exact (row five ord flat 990640 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 984200 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 1021496 5 1 [29] cp5 ⟨cp29,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y5_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<12) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*5^3))
    (flat : V*(∏p∈(((2*i+1)^2*5^3)).primeFactors,(1+p^(((2*i+1)^2*5^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*5^3))*(∏q∈S,q)) : ((2*i+1)^2*5^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 126 3 1 [] cp3 trivial).elim
  · decide +kernel
  · exact (row five ord flat 3126 3 1 [521] cp3 ⟨cp521,trivial⟩).elim
  · exact (row five ord flat 6300 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 10332 7 1 [41] cp7 ⟨cp41,trivial⟩).elim
  · exact (row five ord flat 15372 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 21420 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 31260 3 2 [521] cp3 ⟨cp521,trivial⟩).elim
  · exact (row five ord flat 36540 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 45612 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 63000 5 3 [] cp5 trivial).elim
  · exact (row five ord flat 66780 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y5_x12 {i : ℕ} (lo : 12 ≤ i) (hi : i<24) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*5^3))
    (flat : V*(∏p∈(((2*i+1)^2*5^3)).primeFactors,(1+p^(((2*i+1)^2*5^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*5^3))*(∏q∈S,q)) : ((2*i+1)^2*5^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 78126 3 1 [449] cp3 ⟨cp449,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 106092 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 121212 3 1 [] cp3 trivial).elim
  · decide +kernel
  · exact (row five ord flat 156300 3 1 [521] cp3 ⟨cp521,trivial⟩).elim
  · exact (row five ord flat 172620 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 214200 3 2 [17] cp3 ⟨cp17,trivial⟩).elim
  · exact (row five ord flat 211932 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 233100 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 256332 3 4 [29,41,521] cp3 ⟨cp29,cp41,cp521,trivial⟩).elim
  · exact (row five ord flat 278460 3 1 [] cp3 trivial).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y5_x24 {i : ℕ} (lo : 24 ≤ i) (hi : i<36) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*5^3))
    (flat : V*(∏p∈(((2*i+1)^2*5^3)).primeFactors,(1+p^(((2*i+1)^2*5^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*5^3))*(∏q∈S,q)) : ((2*i+1)^2*5^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 302652 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 365400 3 2 [29] cp3 ⟨cp29,trivial⟩).elim
  · exact (row five ord flat 354060 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 381372 3 1 [521] cp3 ⟨cp521,trivial⟩).elim
  · exact (row five ord flat 456120 7 1 [181] cp7 ⟨cp181,trivial⟩).elim
  · exact (row five ord flat 438732 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 468972 3 1 [] cp3 trivial).elim
  · decide +kernel
  · exact (row five ord flat 531420 3 1 [521] cp3 ⟨cp521,trivial⟩).elim
  · exact (row five ord flat 565740 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 667800 3 2 [53] cp3 ⟨cp53,trivial⟩).elim
  · exact (row five ord flat 635292 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y5_x36 {i : ℕ} (lo : 36 ≤ i) (hi : i<45) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*5^3))
    (flat : V*(∏p∈(((2*i+1)^2*5^3)).primeFactors,(1+p^(((2*i+1)^2*5^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*5^3))*(∏q∈S,q)) : ((2*i+1)^2*5^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 671580 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 781260 3 2 [449] cp3 ⟨cp449,trivial⟩).elim
  · exact (row five ord flat 768600 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 786492 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 826812 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 868140 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 906540 3 1 [521] cp3 ⟨cp521,trivial⟩).elim
  · exact (row five ord flat 1060920 3 2 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 998172 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y7_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<12) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*7^3))
    (flat : V*(∏p∈(((2*i+1)^2*7^3)).primeFactors,(1+p^(((2*i+1)^2*7^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*7^3))*(∏q∈S,q)) : ((2*i+1)^2*7^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 344 3 1 [5,11,43] cp3 ⟨cp5,cp11,cp43,trivial⟩).elim
  · exact (row five ord flat 3440 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 16808 3 1 [11,191] cp3 ⟨cp11,cp191,trivial⟩).elim
  · decide +kernel
  · decide +kernel
  · exact (row five ord flat 58480 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 99760 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 124528 3 1 [5,11,43] cp3 ⟨cp5,cp11,cp43,trivial⟩).elim
  · exact (row five ord flat 168080 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 182320 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y7_x12 {i : ℕ} (lo : 12 ≤ i) (hi : i<24) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*7^3))
    (flat : V*(∏p∈(((2*i+1)^2*7^3)).primeFactors,(1+p^(((2*i+1)^2*7^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*7^3))*(∏q∈S,q)) : ((2*i+1)^2*7^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 251120 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 289648 3 1 [53,211,421] cp3 ⟨cp53,cp211,cp421,trivial⟩).elim
  · exact (row five ord flat 330928 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 419680 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 437008 3 1 [11,191] cp3 ⟨cp11,cp191,trivial⟩).elim
  · exact (row five ord flat 471280 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 584800 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 578608 29 1 [] cp29 trivial).elim
  · exact (row five ord flat 636400 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 760240 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y7_x24 {i : ℕ} (lo : 24 ≤ i) (hi : i<27) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*7^3))
    (flat : V*(∏p∈(((2*i+1)^2*7^3)).primeFactors,(1+p^(((2*i+1)^2*7^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*7^3))*(∏q∈S,q)) : ((2*i+1)^2*7^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 823544 3 1 [113,911] cp3 ⟨cp113,cp911,trivial⟩).elim
  · exact (row five ord flat 997600 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 966640 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y9_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<12) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*9^3))
    (flat : V*(∏p∈(((2*i+1)^2*9^3)).primeFactors,(1+p^(((2*i+1)^2*9^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*9^3))*(∏q∈S,q)) : ((2*i+1)^2*9^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 730 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 6562 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 18980 5 2 [19,37,73] cp5 ⟨cp19,cp37,cp73,trivial⟩).elim
  · exact (row five ord flat 36500 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 59050 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 89060 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 124100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 170612 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 211700 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 264260 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 328100 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 386900 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y9_x12 {i : ℕ} (lo : 12 ≤ i) (hi : i<19) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*9^3))
    (flat : V*(∏p∈(((2*i+1)^2*9^3)).primeFactors,(1+p^(((2*i+1)^2*9^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*9^3))*(∏q∈S,q)) : ((2*i+1)^2*9^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 531442 7 1 [41,6481] cp7 ⟨cp41,cp6481,trivial⟩).elim
  · exact (row five ord flat 614660 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 702260 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 800564 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim
  · exact (row five ord flat 949000 5 2 [] cp5 trivial).elim
  · exact (row five ord flat 1000100 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y11_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<12) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*11^3))
    (flat : V*(∏p∈(((2*i+1)^2*11^3)).primeFactors,(1+p^(((2*i+1)^2*11^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*11^3))*(∏q∈S,q)) : ((2*i+1)^2*11^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 1332 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 13320 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 34632 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 66600 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 109224 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 161052 3 1 [13421] cp3 ⟨cp13421,trivial⟩).elim
  · exact (row five ord flat 226440 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 346320 5 2 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 386280 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 482184 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 666000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 705960 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y11_x12 {i : ℕ} (lo : 12 ≤ i) (hi : i<14) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*11^3))
    (flat : V*(∏p∈(((2*i+1)^2*11^3)).primeFactors,(1+p^(((2*i+1)^2*11^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*11^3))*(∏q∈S,q)) : ((2*i+1)^2*11^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 833832 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 972360 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y13_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<11) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*13^3))
    (flat : V*(∏p∈(((2*i+1)^2*13^3)).primeFactors,(1+p^(((2*i+1)^2*13^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*13^3))*(∏q∈S,q)) : ((2*i+1)^2*13^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 2198 5 1 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim
  · exact (row five ord flat 21980 5 1 [] cp5 trivial).elim
  · decide +kernel
  · exact (row five ord flat 109900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 180236 5 1 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim
  · exact (row five ord flat 268156 5 1 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim
  · exact (row five ord flat 371294 3 1 [2411] cp3 ⟨cp2411,trivial⟩).elim
  · exact (row five ord flat 571480 5 2 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim
  · exact (row five ord flat 637420 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 795676 7 1 [181] cp7 ⟨cp181,trivial⟩).elim
  · exact (row five ord flat 1099000 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y15_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<9) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*15^3))
    (flat : V*(∏p∈(((2*i+1)^2*15^3)).primeFactors,(1+p^(((2*i+1)^2*15^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*15^3))*(∏q∈S,q)) : ((2*i+1)^2*15^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 3528 7 1 [] cp7 trivial).elim
  · decide +kernel
  · exact (row five ord flat 87528 3 3 [29,521] cp3 ⟨cp29,cp521,trivial⟩).elim
  · decide +kernel
  · decide +kernel
  · exact (row five ord flat 430416 7 1 [] cp7 trivial).elim
  · exact (row five ord flat 599760 7 1 [] cp7 trivial).elim
  · decide +kernel
  · exact (row five ord flat 1023120 7 1 [] cp7 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y17_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<7) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*17^3))
    (flat : V*(∏p∈(((2*i+1)^2*17^3)).primeFactors,(1+p^(((2*i+1)^2*17^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*17^3))*(∏q∈S,q)) : ((2*i+1)^2*17^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 4914 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 49140 3 2 [] cp3 trivial).elim
  · exact (row five ord flat 127764 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 245700 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 402948 7 1 [41] cp7 ⟨cp41,trivial⟩).elim
  · exact (row five ord flat 599508 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 835380 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y19_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<6) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*19^3))
    (flat : V*(∏p∈(((2*i+1)^2*19^3)).primeFactors,(1+p^(((2*i+1)^2*19^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*19^3))*(∏q∈S,q)) : ((2*i+1)^2*19^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 6860 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 68600 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 178360 7 1 [] cp7 trivial).elim
  · exact (row five ord flat 343000 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 562520 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 836920 5 1 [] cp5 trivial).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y21_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<5) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*21^3))
    (flat : V*(∏p∈(((2*i+1)^2*21^3)).primeFactors,(1+p^(((2*i+1)^2*21^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*21^3))*(∏q∈S,q)) : ((2*i+1)^2*21^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y23_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<5) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*23^3))
    (flat : V*(∏p∈(((2*i+1)^2*23^3)).primeFactors,(1+p^(((2*i+1)^2*23^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*23^3))*(∏q∈S,q)) : ((2*i+1)^2*23^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 12168 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 121680 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 316368 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 608400 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 997776 13 1 [] cp13 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y25_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<4) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*25^3))
    (flat : V*(∏p∈(((2*i+1)^2*25^3)).primeFactors,(1+p^(((2*i+1)^2*25^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*25^3))*(∏q∈S,q)) : ((2*i+1)^2*25^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 15626 7 1 [13,601] cp7 ⟨cp13,cp601,trivial⟩).elim
  · exact (row five ord flat 156260 7 1 [13,601] cp7 ⟨cp13,cp601,trivial⟩).elim
  · exact (row five ord flat 390626 3 1 [383,11489] cp3 ⟨cp383,cp11489,trivial⟩).elim
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y27_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<4) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*27^3))
    (flat : V*(∏p∈(((2*i+1)^2*27^3)).primeFactors,(1+p^(((2*i+1)^2*27^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*27^3))*(∏q∈S,q)) : ((2*i+1)^2*27^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 19684 19 1 [37] cp19 ⟨cp37,trivial⟩).elim
  · decide +kernel
  · exact (row five ord flat 511784 19 1 [37] cp19 ⟨cp37,trivial⟩).elim
  · exact (row five ord flat 984200 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y29_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<3) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*29^3))
    (flat : V*(∏p∈(((2*i+1)^2*29^3)).primeFactors,(1+p^(((2*i+1)^2*29^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*29^3))*(∏q∈S,q)) : ((2*i+1)^2*29^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 24390 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 243900 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 634140 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y31_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<3) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*31^3))
    (flat : V*(∏p∈(((2*i+1)^2*31^3)).primeFactors,(1+p^(((2*i+1)^2*31^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*31^3))*(∏q∈S,q)) : ((2*i+1)^2*31^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 29792 7 1 [] cp7 trivial).elim
  · exact (row five ord flat 297920 5 1 [] cp5 trivial).elim
  · exact (row five ord flat 774592 7 1 [] cp7 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y33_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<3) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*33^3))
    (flat : V*(∏p∈(((2*i+1)^2*33^3)).primeFactors,(1+p^(((2*i+1)^2*33^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*33^3))*(∏q∈S,q)) : ((2*i+1)^2*33^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 37296 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 325008 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim
  · exact (row five ord flat 969696 7 1 [13] cp7 ⟨cp13,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y35_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*35^3))
    (flat : V*(∏p∈(((2*i+1)^2*35^3)).primeFactors,(1+p^(((2*i+1)^2*35^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*35^3))*(∏q∈S,q)) : ((2*i+1)^2*35^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 43344 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 433440 3 2 [11,43] cp3 ⟨cp11,cp43,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y37_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*37^3))
    (flat : V*(∏p∈(((2*i+1)^2*37^3)).primeFactors,(1+p^(((2*i+1)^2*37^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*37^3))*(∏q∈S,q)) : ((2*i+1)^2*37^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 50654 5 1 [19] cp5 ⟨cp19,trivial⟩).elim
  · exact (row five ord flat 506540 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y39_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*39^3))
    (flat : V*(∏p∈(((2*i+1)^2*39^3)).primeFactors,(1+p^(((2*i+1)^2*39^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*39^3))*(∏q∈S,q)) : ((2*i+1)^2*39^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 61544 7 1 [] cp7 trivial).elim
  · exact (row five ord flat 536312 5 1 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y41_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*41^3))
    (flat : V*(∏p∈(((2*i+1)^2*41^3)).primeFactors,(1+p^(((2*i+1)^2*41^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*41^3))*(∏q∈S,q)) : ((2*i+1)^2*41^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 68922 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 689220 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y43_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*43^3))
    (flat : V*(∏p∈(((2*i+1)^2*43^3)).primeFactors,(1+p^(((2*i+1)^2*43^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*43^3))*(∏q∈S,q)) : ((2*i+1)^2*43^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 79508 5 1 [139] cp5 ⟨cp139,trivial⟩).elim
  · exact (row five ord flat 795080 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y45_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*45^3))
    (flat : V*(∏p∈(((2*i+1)^2*45^3)).primeFactors,(1+p^(((2*i+1)^2*45^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*45^3))*(∏q∈S,q)) : ((2*i+1)^2*45^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · decide +kernel
  · exact (row five ord flat 826812 7 1 [97,193] cp7 ⟨cp97,cp193,trivial⟩).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y47_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<2) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*47^3))
    (flat : V*(∏p∈(((2*i+1)^2*47^3)).primeFactors,(1+p^(((2*i+1)^2*47^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*47^3))*(∏q∈S,q)) : ((2*i+1)^2*47^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 103824 3 1 [] cp3 trivial).elim
  · exact (row five ord flat 1038240 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y49_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*49^3))
    (flat : V*(∏p∈(((2*i+1)^2*49^3)).primeFactors,(1+p^(((2*i+1)^2*49^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*49^3))*(∏q∈S,q)) : ((2*i+1)^2*49^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 117650 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y51_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*51^3))
    (flat : V*(∏p∈(((2*i+1)^2*51^3)).primeFactors,(1+p^(((2*i+1)^2*51^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*51^3))*(∏q∈S,q)) : ((2*i+1)^2*51^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 137592 7 1 [] cp7 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y53_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*53^3))
    (flat : V*(∏p∈(((2*i+1)^2*53^3)).primeFactors,(1+p^(((2*i+1)^2*53^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*53^3))*(∏q∈S,q)) : ((2*i+1)^2*53^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 148878 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y55_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*55^3))
    (flat : V*(∏p∈(((2*i+1)^2*55^3)).primeFactors,(1+p^(((2*i+1)^2*55^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*55^3))*(∏q∈S,q)) : ((2*i+1)^2*55^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 167832 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y57_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*57^3))
    (flat : V*(∏p∈(((2*i+1)^2*57^3)).primeFactors,(1+p^(((2*i+1)^2*57^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*57^3))*(∏q∈S,q)) : ((2*i+1)^2*57^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 192080 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y59_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*59^3))
    (flat : V*(∏p∈(((2*i+1)^2*59^3)).primeFactors,(1+p^(((2*i+1)^2*59^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*59^3))*(∏q∈S,q)) : ((2*i+1)^2*59^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 205380 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y61_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*61^3))
    (flat : V*(∏p∈(((2*i+1)^2*61^3)).primeFactors,(1+p^(((2*i+1)^2*61^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*61^3))*(∏q∈S,q)) : ((2*i+1)^2*61^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 226982 3 1 [11,131,523] cp3 ⟨cp11,cp131,cp523,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y63_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*63^3))
    (flat : V*(∏p∈(((2*i+1)^2*63^3)).primeFactors,(1+p^(((2*i+1)^2*63^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*63^3))*(∏q∈S,q)) : ((2*i+1)^2*63^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 251120 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y65_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*65^3))
    (flat : V*(∏p∈(((2*i+1)^2*65^3)).primeFactors,(1+p^(((2*i+1)^2*65^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*65^3))*(∏q∈S,q)) : ((2*i+1)^2*65^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 276948 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y67_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*67^3))
    (flat : V*(∏p∈(((2*i+1)^2*67^3)).primeFactors,(1+p^(((2*i+1)^2*67^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*67^3))*(∏q∈S,q)) : ((2*i+1)^2*67^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 300764 5 1 [79,4423] cp5 ⟨cp79,cp4423,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y69_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*69^3))
    (flat : V*(∏p∈(((2*i+1)^2*69^3)).primeFactors,(1+p^(((2*i+1)^2*69^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*69^3))*(∏q∈S,q)) : ((2*i+1)^2*69^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 340704 13 1 [] cp13 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y71_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*71^3))
    (flat : V*(∏p∈(((2*i+1)^2*71^3)).primeFactors,(1+p^(((2*i+1)^2*71^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*71^3))*(∏q∈S,q)) : ((2*i+1)^2*71^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 357912 3 1 [] cp3 trivial).elim

end OMA.CapCensus


/-! Fixed-source exclusions in a bounded square-times-cube enumeration. -/
namespace OMA.CapCensus
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y73_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*73^3))
    (flat : V*(∏p∈(((2*i+1)^2*73^3)).primeFactors,(1+p^(((2*i+1)^2*73^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*73^3))*(∏q∈S,q)) : ((2*i+1)^2*73^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 389018 5 1 [19,37] cp5 ⟨cp19,cp37,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y75_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*75^3))
    (flat : V*(∏p∈(((2*i+1)^2*75^3)).primeFactors,(1+p^(((2*i+1)^2*75^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*75^3))*(∏q∈S,q)) : ((2*i+1)^2*75^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 437528 7 1 [601] cp7 ⟨cp601,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y77_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*77^3))
    (flat : V*(∏p∈(((2*i+1)^2*77^3)).primeFactors,(1+p^(((2*i+1)^2*77^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*77^3))*(∏q∈S,q)) : ((2*i+1)^2*77^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 458208 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y79_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*79^3))
    (flat : V*(∏p∈(((2*i+1)^2*79^3)).primeFactors,(1+p^(((2*i+1)^2*79^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*79^3))*(∏q∈S,q)) : ((2*i+1)^2*79^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 493040 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y81_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*81^3))
    (flat : V*(∏p∈(((2*i+1)^2*81^3)).primeFactors,(1+p^(((2*i+1)^2*81^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*81^3))*(∏q∈S,q)) : ((2*i+1)^2*81^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 531442 7 1 [41,6481] cp7 ⟨cp41,cp6481,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y83_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*83^3))
    (flat : V*(∏p∈(((2*i+1)^2*83^3)).primeFactors,(1+p^(((2*i+1)^2*83^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*83^3))*(∏q∈S,q)) : ((2*i+1)^2*83^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 571788 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y85_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*85^3))
    (flat : V*(∏p∈(((2*i+1)^2*85^3)).primeFactors,(1+p^(((2*i+1)^2*85^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*85^3))*(∏q∈S,q)) : ((2*i+1)^2*85^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 619164 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y87_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*87^3))
    (flat : V*(∏p∈(((2*i+1)^2*87^3)).primeFactors,(1+p^(((2*i+1)^2*87^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*87^3))*(∏q∈S,q)) : ((2*i+1)^2*87^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 682920 5 1 [] cp5 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y89_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*89^3))
    (flat : V*(∏p∈(((2*i+1)^2*89^3)).primeFactors,(1+p^(((2*i+1)^2*89^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*89^3))*(∏q∈S,q)) : ((2*i+1)^2*89^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 704970 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y91_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*91^3))
    (flat : V*(∏p∈(((2*i+1)^2*91^3)).primeFactors,(1+p^(((2*i+1)^2*91^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*91^3))*(∏q∈S,q)) : ((2*i+1)^2*91^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 756112 5 1 [79,157] cp5 ⟨cp79,cp157,trivial⟩).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y93_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*93^3))
    (flat : V*(∏p∈(((2*i+1)^2*93^3)).primeFactors,(1+p^(((2*i+1)^2*93^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*93^3))*(∏q∈S,q)) : ((2*i+1)^2*93^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 834176 7 1 [] cp7 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y95_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*95^3))
    (flat : V*(∏p∈(((2*i+1)^2*95^3)).primeFactors,(1+p^(((2*i+1)^2*95^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*95^3))*(∏q∈S,q)) : ((2*i+1)^2*95^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 864360 3 1 [] cp3 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y97_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*97^3))
    (flat : V*(∏p∈(((2*i+1)^2*97^3)).primeFactors,(1+p^(((2*i+1)^2*97^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*97^3))*(∏q∈S,q)) : ((2*i+1)^2*97^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 912674 7 1 [] cp7 trivial).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem y99_x0 {i : ℕ} (lo : 0 ≤ i) (hi : i<1) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*99^3))
    (flat : V*(∏p∈(((2*i+1)^2*99^3)).primeFactors,(1+p^(((2*i+1)^2*99^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*99^3))*(∏q∈S,q)) : ((2*i+1)^2*99^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  interval_cases i
  · exact (row five ord flat 972360 5 1 [] cp5 trivial).elim

end OMA.CapCensus


/-! Complete odd-squareful census through one million. -/
namespace OMA.CapCensus
open Finset
theorem y1 {i : ℕ} (cap : (2*i+1)^2*1^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*1^3))
    (flat : V*(∏p∈(((2*i+1)^2*1^3)).primeFactors,(1+p^(((2*i+1)^2*1^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*1^3))*(∏q∈S,q)) : ((2*i+1)^2*1^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1000) cap (by decide +kernel)
  by_cases h0 : i<12
  · exact y1_x0 (by omega) (by omega) five ord flat
  by_cases h1 : i<24
  · exact y1_x12 (by omega) (by omega) five ord flat
  by_cases h2 : i<36
  · exact y1_x24 (by omega) (by omega) five ord flat
  by_cases h3 : i<48
  · exact y1_x36 (by omega) (by omega) five ord flat
  by_cases h4 : i<60
  · exact y1_x48 (by omega) (by omega) five ord flat
  by_cases h5 : i<72
  · exact y1_x60 (by omega) (by omega) five ord flat
  by_cases h6 : i<84
  · exact y1_x72 (by omega) (by omega) five ord flat
  by_cases h7 : i<96
  · exact y1_x84 (by omega) (by omega) five ord flat
  by_cases h8 : i<108
  · exact y1_x96 (by omega) (by omega) five ord flat
  by_cases h9 : i<120
  · exact y1_x108 (by omega) (by omega) five ord flat
  by_cases h10 : i<132
  · exact y1_x120 (by omega) (by omega) five ord flat
  by_cases h11 : i<144
  · exact y1_x132 (by omega) (by omega) five ord flat
  by_cases h12 : i<156
  · exact y1_x144 (by omega) (by omega) five ord flat
  by_cases h13 : i<168
  · exact y1_x156 (by omega) (by omega) five ord flat
  by_cases h14 : i<180
  · exact y1_x168 (by omega) (by omega) five ord flat
  by_cases h15 : i<192
  · exact y1_x180 (by omega) (by omega) five ord flat
  by_cases h16 : i<204
  · exact y1_x192 (by omega) (by omega) five ord flat
  by_cases h17 : i<216
  · exact y1_x204 (by omega) (by omega) five ord flat
  by_cases h18 : i<228
  · exact y1_x216 (by omega) (by omega) five ord flat
  by_cases h19 : i<240
  · exact y1_x228 (by omega) (by omega) five ord flat
  by_cases h20 : i<252
  · exact y1_x240 (by omega) (by omega) five ord flat
  by_cases h21 : i<264
  · exact y1_x252 (by omega) (by omega) five ord flat
  by_cases h22 : i<276
  · exact y1_x264 (by omega) (by omega) five ord flat
  by_cases h23 : i<288
  · exact y1_x276 (by omega) (by omega) five ord flat
  by_cases h24 : i<300
  · exact y1_x288 (by omega) (by omega) five ord flat
  by_cases h25 : i<312
  · exact y1_x300 (by omega) (by omega) five ord flat
  by_cases h26 : i<324
  · exact y1_x312 (by omega) (by omega) five ord flat
  by_cases h27 : i<336
  · exact y1_x324 (by omega) (by omega) five ord flat
  by_cases h28 : i<348
  · exact y1_x336 (by omega) (by omega) five ord flat
  by_cases h29 : i<360
  · exact y1_x348 (by omega) (by omega) five ord flat
  by_cases h30 : i<372
  · exact y1_x360 (by omega) (by omega) five ord flat
  by_cases h31 : i<384
  · exact y1_x372 (by omega) (by omega) five ord flat
  by_cases h32 : i<396
  · exact y1_x384 (by omega) (by omega) five ord flat
  by_cases h33 : i<408
  · exact y1_x396 (by omega) (by omega) five ord flat
  by_cases h34 : i<420
  · exact y1_x408 (by omega) (by omega) five ord flat
  by_cases h35 : i<432
  · exact y1_x420 (by omega) (by omega) five ord flat
  by_cases h36 : i<444
  · exact y1_x432 (by omega) (by omega) five ord flat
  by_cases h37 : i<456
  · exact y1_x444 (by omega) (by omega) five ord flat
  by_cases h38 : i<468
  · exact y1_x456 (by omega) (by omega) five ord flat
  by_cases h39 : i<480
  · exact y1_x468 (by omega) (by omega) five ord flat
  by_cases h40 : i<492
  · exact y1_x480 (by omega) (by omega) five ord flat
  exact y1_x492 (by omega) (by omega) five ord flat

theorem y3 {i : ℕ} (cap : (2*i+1)^2*3^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*3^3))
    (flat : V*(∏p∈(((2*i+1)^2*3^3)).primeFactors,(1+p^(((2*i+1)^2*3^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*3^3))*(∏q∈S,q)) : ((2*i+1)^2*3^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=192) cap (by decide +kernel)
  by_cases h0 : i<12
  · exact y3_x0 (by omega) (by omega) five ord flat
  by_cases h1 : i<24
  · exact y3_x12 (by omega) (by omega) five ord flat
  by_cases h2 : i<36
  · exact y3_x24 (by omega) (by omega) five ord flat
  by_cases h3 : i<48
  · exact y3_x36 (by omega) (by omega) five ord flat
  by_cases h4 : i<60
  · exact y3_x48 (by omega) (by omega) five ord flat
  by_cases h5 : i<72
  · exact y3_x60 (by omega) (by omega) five ord flat
  by_cases h6 : i<84
  · exact y3_x72 (by omega) (by omega) five ord flat
  exact y3_x84 (by omega) (by omega) five ord flat

theorem y5 {i : ℕ} (cap : (2*i+1)^2*5^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*5^3))
    (flat : V*(∏p∈(((2*i+1)^2*5^3)).primeFactors,(1+p^(((2*i+1)^2*5^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*5^3))*(∏q∈S,q)) : ((2*i+1)^2*5^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=89) cap (by decide +kernel)
  by_cases h0 : i<12
  · exact y5_x0 (by omega) (by omega) five ord flat
  by_cases h1 : i<24
  · exact y5_x12 (by omega) (by omega) five ord flat
  by_cases h2 : i<36
  · exact y5_x24 (by omega) (by omega) five ord flat
  exact y5_x36 (by omega) (by omega) five ord flat

theorem y7 {i : ℕ} (cap : (2*i+1)^2*7^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*7^3))
    (flat : V*(∏p∈(((2*i+1)^2*7^3)).primeFactors,(1+p^(((2*i+1)^2*7^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*7^3))*(∏q∈S,q)) : ((2*i+1)^2*7^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=53) cap (by decide +kernel)
  by_cases h0 : i<12
  · exact y7_x0 (by omega) (by omega) five ord flat
  by_cases h1 : i<24
  · exact y7_x12 (by omega) (by omega) five ord flat
  exact y7_x24 (by omega) (by omega) five ord flat

theorem y9 {i : ℕ} (cap : (2*i+1)^2*9^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*9^3))
    (flat : V*(∏p∈(((2*i+1)^2*9^3)).primeFactors,(1+p^(((2*i+1)^2*9^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*9^3))*(∏q∈S,q)) : ((2*i+1)^2*9^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=37) cap (by decide +kernel)
  by_cases h0 : i<12
  · exact y9_x0 (by omega) (by omega) five ord flat
  exact y9_x12 (by omega) (by omega) five ord flat

theorem y11 {i : ℕ} (cap : (2*i+1)^2*11^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*11^3))
    (flat : V*(∏p∈(((2*i+1)^2*11^3)).primeFactors,(1+p^(((2*i+1)^2*11^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*11^3))*(∏q∈S,q)) : ((2*i+1)^2*11^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=27) cap (by decide +kernel)
  by_cases h0 : i<12
  · exact y11_x0 (by omega) (by omega) five ord flat
  exact y11_x12 (by omega) (by omega) five ord flat

theorem y13 {i : ℕ} (cap : (2*i+1)^2*13^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*13^3))
    (flat : V*(∏p∈(((2*i+1)^2*13^3)).primeFactors,(1+p^(((2*i+1)^2*13^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*13^3))*(∏q∈S,q)) : ((2*i+1)^2*13^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=21) cap (by decide +kernel)
  exact y13_x0 (by omega) (by omega) five ord flat

theorem y15 {i : ℕ} (cap : (2*i+1)^2*15^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*15^3))
    (flat : V*(∏p∈(((2*i+1)^2*15^3)).primeFactors,(1+p^(((2*i+1)^2*15^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*15^3))*(∏q∈S,q)) : ((2*i+1)^2*15^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=17) cap (by decide +kernel)
  exact y15_x0 (by omega) (by omega) five ord flat

theorem y17 {i : ℕ} (cap : (2*i+1)^2*17^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*17^3))
    (flat : V*(∏p∈(((2*i+1)^2*17^3)).primeFactors,(1+p^(((2*i+1)^2*17^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*17^3))*(∏q∈S,q)) : ((2*i+1)^2*17^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=14) cap (by decide +kernel)
  exact y17_x0 (by omega) (by omega) five ord flat

theorem y19 {i : ℕ} (cap : (2*i+1)^2*19^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*19^3))
    (flat : V*(∏p∈(((2*i+1)^2*19^3)).primeFactors,(1+p^(((2*i+1)^2*19^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*19^3))*(∏q∈S,q)) : ((2*i+1)^2*19^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=12) cap (by decide +kernel)
  exact y19_x0 (by omega) (by omega) five ord flat

theorem y21 {i : ℕ} (cap : (2*i+1)^2*21^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*21^3))
    (flat : V*(∏p∈(((2*i+1)^2*21^3)).primeFactors,(1+p^(((2*i+1)^2*21^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*21^3))*(∏q∈S,q)) : ((2*i+1)^2*21^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=10) cap (by decide +kernel)
  exact y21_x0 (by omega) (by omega) five ord flat

theorem y23 {i : ℕ} (cap : (2*i+1)^2*23^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*23^3))
    (flat : V*(∏p∈(((2*i+1)^2*23^3)).primeFactors,(1+p^(((2*i+1)^2*23^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*23^3))*(∏q∈S,q)) : ((2*i+1)^2*23^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=9) cap (by decide +kernel)
  exact y23_x0 (by omega) (by omega) five ord flat

theorem y25 {i : ℕ} (cap : (2*i+1)^2*25^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*25^3))
    (flat : V*(∏p∈(((2*i+1)^2*25^3)).primeFactors,(1+p^(((2*i+1)^2*25^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*25^3))*(∏q∈S,q)) : ((2*i+1)^2*25^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=8) cap (by decide +kernel)
  exact y25_x0 (by omega) (by omega) five ord flat

theorem y27 {i : ℕ} (cap : (2*i+1)^2*27^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*27^3))
    (flat : V*(∏p∈(((2*i+1)^2*27^3)).primeFactors,(1+p^(((2*i+1)^2*27^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*27^3))*(∏q∈S,q)) : ((2*i+1)^2*27^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=7) cap (by decide +kernel)
  exact y27_x0 (by omega) (by omega) five ord flat

theorem y29 {i : ℕ} (cap : (2*i+1)^2*29^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*29^3))
    (flat : V*(∏p∈(((2*i+1)^2*29^3)).primeFactors,(1+p^(((2*i+1)^2*29^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*29^3))*(∏q∈S,q)) : ((2*i+1)^2*29^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=6) cap (by decide +kernel)
  exact y29_x0 (by omega) (by omega) five ord flat

theorem y31 {i : ℕ} (cap : (2*i+1)^2*31^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*31^3))
    (flat : V*(∏p∈(((2*i+1)^2*31^3)).primeFactors,(1+p^(((2*i+1)^2*31^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*31^3))*(∏q∈S,q)) : ((2*i+1)^2*31^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=5) cap (by decide +kernel)
  exact y31_x0 (by omega) (by omega) five ord flat

theorem y33 {i : ℕ} (cap : (2*i+1)^2*33^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*33^3))
    (flat : V*(∏p∈(((2*i+1)^2*33^3)).primeFactors,(1+p^(((2*i+1)^2*33^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*33^3))*(∏q∈S,q)) : ((2*i+1)^2*33^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=5) cap (by decide +kernel)
  exact y33_x0 (by omega) (by omega) five ord flat

theorem y35 {i : ℕ} (cap : (2*i+1)^2*35^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*35^3))
    (flat : V*(∏p∈(((2*i+1)^2*35^3)).primeFactors,(1+p^(((2*i+1)^2*35^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*35^3))*(∏q∈S,q)) : ((2*i+1)^2*35^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=4) cap (by decide +kernel)
  exact y35_x0 (by omega) (by omega) five ord flat

theorem y37 {i : ℕ} (cap : (2*i+1)^2*37^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*37^3))
    (flat : V*(∏p∈(((2*i+1)^2*37^3)).primeFactors,(1+p^(((2*i+1)^2*37^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*37^3))*(∏q∈S,q)) : ((2*i+1)^2*37^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=4) cap (by decide +kernel)
  exact y37_x0 (by omega) (by omega) five ord flat

theorem y39 {i : ℕ} (cap : (2*i+1)^2*39^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*39^3))
    (flat : V*(∏p∈(((2*i+1)^2*39^3)).primeFactors,(1+p^(((2*i+1)^2*39^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*39^3))*(∏q∈S,q)) : ((2*i+1)^2*39^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=4) cap (by decide +kernel)
  exact y39_x0 (by omega) (by omega) five ord flat

theorem y41 {i : ℕ} (cap : (2*i+1)^2*41^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*41^3))
    (flat : V*(∏p∈(((2*i+1)^2*41^3)).primeFactors,(1+p^(((2*i+1)^2*41^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*41^3))*(∏q∈S,q)) : ((2*i+1)^2*41^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact y41_x0 (by omega) (by omega) five ord flat

theorem y43 {i : ℕ} (cap : (2*i+1)^2*43^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*43^3))
    (flat : V*(∏p∈(((2*i+1)^2*43^3)).primeFactors,(1+p^(((2*i+1)^2*43^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*43^3))*(∏q∈S,q)) : ((2*i+1)^2*43^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact y43_x0 (by omega) (by omega) five ord flat

theorem y45 {i : ℕ} (cap : (2*i+1)^2*45^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*45^3))
    (flat : V*(∏p∈(((2*i+1)^2*45^3)).primeFactors,(1+p^(((2*i+1)^2*45^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*45^3))*(∏q∈S,q)) : ((2*i+1)^2*45^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact y45_x0 (by omega) (by omega) five ord flat

theorem y47 {i : ℕ} (cap : (2*i+1)^2*47^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*47^3))
    (flat : V*(∏p∈(((2*i+1)^2*47^3)).primeFactors,(1+p^(((2*i+1)^2*47^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*47^3))*(∏q∈S,q)) : ((2*i+1)^2*47^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=3) cap (by decide +kernel)
  exact y47_x0 (by omega) (by omega) five ord flat

theorem y49 {i : ℕ} (cap : (2*i+1)^2*49^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*49^3))
    (flat : V*(∏p∈(((2*i+1)^2*49^3)).primeFactors,(1+p^(((2*i+1)^2*49^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*49^3))*(∏q∈S,q)) : ((2*i+1)^2*49^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y49_x0 (by omega) (by omega) five ord flat

theorem y51 {i : ℕ} (cap : (2*i+1)^2*51^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*51^3))
    (flat : V*(∏p∈(((2*i+1)^2*51^3)).primeFactors,(1+p^(((2*i+1)^2*51^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*51^3))*(∏q∈S,q)) : ((2*i+1)^2*51^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y51_x0 (by omega) (by omega) five ord flat

theorem y53 {i : ℕ} (cap : (2*i+1)^2*53^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*53^3))
    (flat : V*(∏p∈(((2*i+1)^2*53^3)).primeFactors,(1+p^(((2*i+1)^2*53^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*53^3))*(∏q∈S,q)) : ((2*i+1)^2*53^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y53_x0 (by omega) (by omega) five ord flat

theorem y55 {i : ℕ} (cap : (2*i+1)^2*55^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*55^3))
    (flat : V*(∏p∈(((2*i+1)^2*55^3)).primeFactors,(1+p^(((2*i+1)^2*55^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*55^3))*(∏q∈S,q)) : ((2*i+1)^2*55^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y55_x0 (by omega) (by omega) five ord flat

theorem y57 {i : ℕ} (cap : (2*i+1)^2*57^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*57^3))
    (flat : V*(∏p∈(((2*i+1)^2*57^3)).primeFactors,(1+p^(((2*i+1)^2*57^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*57^3))*(∏q∈S,q)) : ((2*i+1)^2*57^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y57_x0 (by omega) (by omega) five ord flat

theorem y59 {i : ℕ} (cap : (2*i+1)^2*59^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*59^3))
    (flat : V*(∏p∈(((2*i+1)^2*59^3)).primeFactors,(1+p^(((2*i+1)^2*59^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*59^3))*(∏q∈S,q)) : ((2*i+1)^2*59^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y59_x0 (by omega) (by omega) five ord flat

theorem y61 {i : ℕ} (cap : (2*i+1)^2*61^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*61^3))
    (flat : V*(∏p∈(((2*i+1)^2*61^3)).primeFactors,(1+p^(((2*i+1)^2*61^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*61^3))*(∏q∈S,q)) : ((2*i+1)^2*61^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=2) cap (by decide +kernel)
  exact y61_x0 (by omega) (by omega) five ord flat

theorem y63 {i : ℕ} (cap : (2*i+1)^2*63^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*63^3))
    (flat : V*(∏p∈(((2*i+1)^2*63^3)).primeFactors,(1+p^(((2*i+1)^2*63^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*63^3))*(∏q∈S,q)) : ((2*i+1)^2*63^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y63_x0 (by omega) (by omega) five ord flat

theorem y65 {i : ℕ} (cap : (2*i+1)^2*65^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*65^3))
    (flat : V*(∏p∈(((2*i+1)^2*65^3)).primeFactors,(1+p^(((2*i+1)^2*65^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*65^3))*(∏q∈S,q)) : ((2*i+1)^2*65^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y65_x0 (by omega) (by omega) five ord flat

theorem y67 {i : ℕ} (cap : (2*i+1)^2*67^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*67^3))
    (flat : V*(∏p∈(((2*i+1)^2*67^3)).primeFactors,(1+p^(((2*i+1)^2*67^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*67^3))*(∏q∈S,q)) : ((2*i+1)^2*67^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y67_x0 (by omega) (by omega) five ord flat

theorem y69 {i : ℕ} (cap : (2*i+1)^2*69^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*69^3))
    (flat : V*(∏p∈(((2*i+1)^2*69^3)).primeFactors,(1+p^(((2*i+1)^2*69^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*69^3))*(∏q∈S,q)) : ((2*i+1)^2*69^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y69_x0 (by omega) (by omega) five ord flat

theorem y71 {i : ℕ} (cap : (2*i+1)^2*71^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*71^3))
    (flat : V*(∏p∈(((2*i+1)^2*71^3)).primeFactors,(1+p^(((2*i+1)^2*71^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*71^3))*(∏q∈S,q)) : ((2*i+1)^2*71^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y71_x0 (by omega) (by omega) five ord flat

theorem y73 {i : ℕ} (cap : (2*i+1)^2*73^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*73^3))
    (flat : V*(∏p∈(((2*i+1)^2*73^3)).primeFactors,(1+p^(((2*i+1)^2*73^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*73^3))*(∏q∈S,q)) : ((2*i+1)^2*73^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y73_x0 (by omega) (by omega) five ord flat

theorem y75 {i : ℕ} (cap : (2*i+1)^2*75^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*75^3))
    (flat : V*(∏p∈(((2*i+1)^2*75^3)).primeFactors,(1+p^(((2*i+1)^2*75^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*75^3))*(∏q∈S,q)) : ((2*i+1)^2*75^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y75_x0 (by omega) (by omega) five ord flat

theorem y77 {i : ℕ} (cap : (2*i+1)^2*77^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*77^3))
    (flat : V*(∏p∈(((2*i+1)^2*77^3)).primeFactors,(1+p^(((2*i+1)^2*77^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*77^3))*(∏q∈S,q)) : ((2*i+1)^2*77^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y77_x0 (by omega) (by omega) five ord flat

theorem y79 {i : ℕ} (cap : (2*i+1)^2*79^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*79^3))
    (flat : V*(∏p∈(((2*i+1)^2*79^3)).primeFactors,(1+p^(((2*i+1)^2*79^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*79^3))*(∏q∈S,q)) : ((2*i+1)^2*79^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y79_x0 (by omega) (by omega) five ord flat

theorem y81 {i : ℕ} (cap : (2*i+1)^2*81^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*81^3))
    (flat : V*(∏p∈(((2*i+1)^2*81^3)).primeFactors,(1+p^(((2*i+1)^2*81^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*81^3))*(∏q∈S,q)) : ((2*i+1)^2*81^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y81_x0 (by omega) (by omega) five ord flat

theorem y83 {i : ℕ} (cap : (2*i+1)^2*83^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*83^3))
    (flat : V*(∏p∈(((2*i+1)^2*83^3)).primeFactors,(1+p^(((2*i+1)^2*83^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*83^3))*(∏q∈S,q)) : ((2*i+1)^2*83^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y83_x0 (by omega) (by omega) five ord flat

theorem y85 {i : ℕ} (cap : (2*i+1)^2*85^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*85^3))
    (flat : V*(∏p∈(((2*i+1)^2*85^3)).primeFactors,(1+p^(((2*i+1)^2*85^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*85^3))*(∏q∈S,q)) : ((2*i+1)^2*85^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y85_x0 (by omega) (by omega) five ord flat

theorem y87 {i : ℕ} (cap : (2*i+1)^2*87^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*87^3))
    (flat : V*(∏p∈(((2*i+1)^2*87^3)).primeFactors,(1+p^(((2*i+1)^2*87^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*87^3))*(∏q∈S,q)) : ((2*i+1)^2*87^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y87_x0 (by omega) (by omega) five ord flat

theorem y89 {i : ℕ} (cap : (2*i+1)^2*89^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*89^3))
    (flat : V*(∏p∈(((2*i+1)^2*89^3)).primeFactors,(1+p^(((2*i+1)^2*89^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*89^3))*(∏q∈S,q)) : ((2*i+1)^2*89^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y89_x0 (by omega) (by omega) five ord flat

theorem y91 {i : ℕ} (cap : (2*i+1)^2*91^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*91^3))
    (flat : V*(∏p∈(((2*i+1)^2*91^3)).primeFactors,(1+p^(((2*i+1)^2*91^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*91^3))*(∏q∈S,q)) : ((2*i+1)^2*91^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y91_x0 (by omega) (by omega) five ord flat

theorem y93 {i : ℕ} (cap : (2*i+1)^2*93^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*93^3))
    (flat : V*(∏p∈(((2*i+1)^2*93^3)).primeFactors,(1+p^(((2*i+1)^2*93^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*93^3))*(∏q∈S,q)) : ((2*i+1)^2*93^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y93_x0 (by omega) (by omega) five ord flat

theorem y95 {i : ℕ} (cap : (2*i+1)^2*95^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*95^3))
    (flat : V*(∏p∈(((2*i+1)^2*95^3)).primeFactors,(1+p^(((2*i+1)^2*95^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*95^3))*(∏q∈S,q)) : ((2*i+1)^2*95^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y95_x0 (by omega) (by omega) five ord flat

theorem y97 {i : ℕ} (cap : (2*i+1)^2*97^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*97^3))
    (flat : V*(∏p∈(((2*i+1)^2*97^3)).primeFactors,(1+p^(((2*i+1)^2*97^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*97^3))*(∏q∈S,q)) : ((2*i+1)^2*97^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y97_x0 (by omega) (by omega) five ord flat

theorem y99 {i : ℕ} (cap : (2*i+1)^2*99^3≤1000000) {V k : ℕ} {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣((2*i+1)^2*99^3))
    (flat : V*(∏p∈(((2*i+1)^2*99^3)).primeFactors,(1+p^(((2*i+1)^2*99^3)).factorization p))*(∏q∈S,(q+1))=2^k*(((2*i+1)^2*99^3))*(∏q∈S,q)) : ((2*i+1)^2*99^3)∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  have limit := bound_x (n:=1) cap (by decide +kernel)
  exact y99_x0 (by omega) (by omega) five ord flat
/- Every balanced, odd squareful core through one million is on the list of
65 possible values left after the fixed-source multiplicity test. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem bounded {c V k : ℕ} (oc : Odd c) (sf : ∀p∈c.primeFactors,2≤c.factorization p)
    (bound : c≤1000000) {S : Finset ℕ} (five : 5∣V)
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) :
    c∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) := by
  obtain ⟨x,y,rep⟩ := square_cube oc.pos sf
  have xd : x∣c := by rw [rep]; exact (dvd_pow_self x (by decide : 2≠0)).trans (dvd_mul_right ..)
  have yd : y∣c := by rw [rep]; exact (dvd_pow_self y (by decide : 3≠0)).trans (dvd_mul_left ..)
  obtain ⟨i,xi⟩ := oc.of_dvd_nat xd
  obtain ⟨j,yj⟩ := oc.of_dvd_nat yd
  have xp : 0<x := by omega
  have yp : y≤100 := by
    by_contra! large
    have lo := Nat.pow_le_pow_left (show 101≤y by omega) 3
    have step := Nat.mul_le_mul_right (y^3) (show 1≤x^2 from Nat.one_le_pow 2 x xp)
    simp only [one_mul] at step
    omega
  have jlo : j<50 := by omega
  have eqx : x=2*i+1 := by omega
  have eqy : y=2*j+1 := by omega
  rw [rep,eqx,eqy] at bound ord flat ⊢
  interval_cases j
  · exact y1 bound five ord flat
  · exact y3 bound five ord flat
  · exact y5 bound five ord flat
  · exact y7 bound five ord flat
  · exact y9 bound five ord flat
  · exact y11 bound five ord flat
  · exact y13 bound five ord flat
  · exact y15 bound five ord flat
  · exact y17 bound five ord flat
  · exact y19 bound five ord flat
  · exact y21 bound five ord flat
  · exact y23 bound five ord flat
  · exact y25 bound five ord flat
  · exact y27 bound five ord flat
  · exact y29 bound five ord flat
  · exact y31 bound five ord flat
  · exact y33 bound five ord flat
  · exact y35 bound five ord flat
  · exact y37 bound five ord flat
  · exact y39 bound five ord flat
  · exact y41 bound five ord flat
  · exact y43 bound five ord flat
  · exact y45 bound five ord flat
  · exact y47 bound five ord flat
  · exact y49 bound five ord flat
  · exact y51 bound five ord flat
  · exact y53 bound five ord flat
  · exact y55 bound five ord flat
  · exact y57 bound five ord flat
  · exact y59 bound five ord flat
  · exact y61 bound five ord flat
  · exact y63 bound five ord flat
  · exact y65 bound five ord flat
  · exact y67 bound five ord flat
  · exact y69 bound five ord flat
  · exact y71 bound five ord flat
  · exact y73 bound five ord flat
  · exact y75 bound five ord flat
  · exact y77 bound five ord flat
  · exact y79 bound five ord flat
  · exact y81 bound five ord flat
  · exact y83 bound five ord flat
  · exact y85 bound five ord flat
  · exact y87 bound five ord flat
  · exact y89 bound five ord flat
  · exact y91 bound five ord flat
  · exact y93 bound five ord flat
  · exact y95 bound five ord flat
  · exact y97 bound five ord flat
  · exact y99 bound five ord flat

end OMA.CapCensus



namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R2

/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

/-- The bounded direct-seed count on the finite list of surviving cores. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2^a ∧ p % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)).card ≤ K

/-- The direct-seed count for squareful cores beyond the certified range. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    1000000<c →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2^a ∧ p % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧ q % 3 = 1 ∧ 1 + p = 2 * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 c odd sf
  by_cases small : c≤1000000
  · by_cases hit : c∈([1,25,27,81,121,225,243,625,1125,2187,3025,3267,5625,6075,8575,9261,9801,16875,27225,27783,30375,30625,32761,41503,50625,54675,54925,60025,64827,75625,77175,83349,91125,114075,136125,151875,165375,177147,180625,194481,204363,214375,231525,264627,273375,290521,342225,453789,455625,483025,496125,540225,583443,600625,680625,694575,750141,759375,765625,819025,826875,845883,884547,950625,990025] : List ℕ)
    · exact h1 c odd sf hit
    · refine ⟨0, ?_⟩
      intro a S b u ha _ box ordinary balance
      by_cases ar : a%4=2
      · exfalso
        apply hit
        have pr (q) (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣c := by
          refine ⟨(ordinary q h).1, ?_, fun d => (ordinary q h).2 (d.mul_left _)⟩
          have := (Finset.mem_Icc.mp (box h)).1
          omega
        have flat : (2^a+1)*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏q∈S,(q+1))=
            2^(a+1)*c*(∏q∈S,q) := by
          change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
            2*(2^a*c)*(∏q∈S,q) at balance
          rw [split_core (a:=a) (by omega) odd] at balance
          simpa only [pow_succ,Nat.add_comm 1,mul_assoc,mul_left_comm,mul_comm] using balance
        let l := a/4
        have parity : Odd (2*l+1) := ⟨l,rfl⟩
        have five : 5∣2^a+1 := by
          rw [show a=2*(2*l+1) by dsimp [l]; omega,pow_mul]
          simpa using parity.nat_add_dvd_pow_add_pow 4 1
        exact OMA.CapCensus.bounded odd sf small five pr flat
      · simp [ar]
  · exact h2 c odd sf (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R2
