import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

/-!
Write the binary exponent as a = 8m, with m odd, and write e for the exponent
of 257. In the original unitary balance, allocate the positive factors
|Φ_d(−256)| for all d dividing m to their respective sets of ordinary
primes. Every squarefree divisor has a normalized cyclotomic value close
to 257/256 or 256/257, according to its Möbius sign. Each piece receiving
only a power of two grows by a factor greater than 100387/100000. The
combined growth is less than two, so at most 179 such pieces receive a pure
power of two. All remaining squarefree pieces consume distinct occurrences
of 257. Thus 2^ω(m) ≤ e + 179.

For every odd prime p dividing m, the layers at indices p^(2i+3) must
also consume 257. A pure layer would force a Mersenne prime whose exponent
is divisible by three. In particular every multiplicity is at most 2e+2.
Across all primes the multiplicities also satisfy Ω(m) ≤ 2e + 2ω(m).
Together these bounds reduce the registered problem to the largest prime
divisor, at a fixed multiplicity in the prime-power case or at a fixed
number of distinct primes in the mixed case.

The largest-first factor allocation adapts @IBaklanov’s merged 1052
reduction in R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R2.
The pure Mersenne leaf theorem and its forest estimates are due to
@RGerhardt-Pressmind, whose prime-power layer argument for the normalized
991 source appears with PR 62857, commit 79e311bb11357a0dad6255530fd198389652fd0f,
research/Erdos1052/Weight257IndexMultiplicity.lean. The full unitary
balance and ordinary prime rules come from the registered parent imports.
-/
-- Credit: @by14

namespace CyclotomicBudget
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem cyclotomic_family : ∃ f : ℕ→ℕ,
    (∀n : ℕ,0 < n → 0 < f n) ∧
    (∀n : ℕ,Odd n → (∏d∈n.divisors,f d)=256^n+1) ∧
    (∀n k : ℕ,Odd n → Squarefree n → f n ≤ 2^k → 100000*2^k ≤ 100387*f n → False) ∧
    (∀p : ℕ,p.Prime → Odd p → ∀k : ℕ,f (p^(k+1))*(2^(8*p^k)+1)=2^(8*p^(k+1))+1) := by
  classical
  let factor (n : ℕ) : ℕ := ((cyclotomic n ℤ).eval (-256)).natAbs
  let scaled (n : ℕ) : ℚ := (factor n : ℚ)/256^n.totient

  have allFactors {n : ℕ} (hn : 0<n) :
      (∏d∈n.divisors,factor d)=(((-256:ℤ)^n)-1).natAbs := by
    have e := congrArg (fun f : ℤ[X] => f.eval (-256)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at e
    simpa only [map_prod,Int.natAbsHom_apply,factor] using congrArg Int.natAbsHom e

  have oddFactors {n : ℕ} (hn : Odd n) : (∏d∈n.divisors,factor d)=256^n+1 := by
    have nz : 0<n := by obtain ⟨k,h⟩ := hn;omega
    rw [allFactors nz,show (-256:ℤ)=-(256:ℤ) by decide,hn.neg_pow]
    have eq : -(256:ℤ)^n-1 = -((256:ℤ)^n+1) := by ring
    rw [eq,Int.natAbs_neg]
    exact_mod_cast (Int.natAbs_natCast (256^n+1))

  have factor_pos {n : ℕ} (hn : 0<n) : 0<factor n := by
    have nz : ((-256:ℤ)^n-1).natAbs≠0 := by
      intro z
      have e := Int.natAbs_eq_zero.mp z
      have one : (-256:ℤ)^n=1 := by omega
      have h := congrArg Int.natAbs one
      rw [Int.natAbs_pow] at h
      change (256:ℕ)^n=1 at h
      exact (Nat.one_lt_pow hn.ne' (by decide : 1<256)).ne' h
    have all := (allFactors hn).trans_ne nz
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp all n (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩))

  have normalized {n : ℕ} (hn : Odd n) :
      scaled n = ∏ i∈n.divisorsAntidiagonal,(1+1/(256:ℚ)^i.2)^μ i.1 := by
    let oddSet : Set ℕ := {n | Odd n}
    have inheritOdd (m n : ℕ) (d : m∣n) (odd : n∈oddSet) : m∈oddSet := by
      obtain ⟨k,rfl⟩ := d
      exact (Nat.odd_mul.mp odd).1
    have bridge (k : ℕ) (kp : 0<k) (ok : k∈oddSet) :
        (∏i∈k.divisors,scaled i)=1+1/(256:ℚ)^k := by
      simp only [scaled,Finset.prod_div_distrib,←Nat.cast_prod,Finset.prod_pow_eq_pow_sum,
        Nat.sum_totient,oddFactors ok]
      push_cast
      field_simp
    have sf (k : ℕ) (pos : 0<k) : scaled k≠0 := by
      unfold scaled
      exact div_ne_zero (by exact_mod_cast (factor_pos pos).ne') (by positivity)
    have norm := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (f:=scaled)
      (g:=fun k => (1:ℚ)+1/256^k) oddSet inheritOdd sf (fun k _ => by positivity)).mp bridge
    exact (norm n (by obtain ⟨k,eq⟩ := hn;omega) hn).symm
  let w (i : ℕ) : ℚ := 1+1/256^i

  have envelope (S : Finset ℕ) (m : ℕ) (floor : ∀ k ∈ S, m ≤ k) :
      (∏i∈S,w i)≤1+2/(256:ℚ)^m := by
    induction S using Finset.induction_on_min generalizing m with
    | empty => simp;positivity
    | insert p S lt ih =>
      have prior := ih (p+1) (fun i hi => lt i hi)
      have pm := floor p (mem_insert_self ..)
      have wp : 0≤w p := by unfold w;positivity
      have pp : 1≤(256:ℚ)^p := one_le_pow₀ (by norm_num)
      rw [prod_insert (fun h => (lt_irrefl p) (lt p h))]
      calc
        _ ≤ w p*(1+2/(256:ℚ)^(p+1)) := mul_le_mul_of_nonneg_left prior wp
        _ ≤ 1+2/(256:ℚ)^p := by
          unfold w;rw [pow_succ];field_simp;nlinarith
        _ ≤ _ := by gcongr;norm_num

  have band (std : ℕ) (s : ℤ) (sgn : s=0 ∨ s=1 ∨ s= -1) :
      (w std)⁻¹≤(w std)^s ∧ (w std)^s≤w std := by
    have lo : 1≤w std := le_add_of_nonneg_right (by positivity)
    have dl : (w std)⁻¹≤1 := inv_le_one_of_one_le₀ lo
    rcases sgn with rfl|rfl|rfl <;> simp only [zpow_zero,zpow_one,zpow_neg_one]
    · exact ⟨dl,lo⟩
    · exact ⟨dl.trans lo,le_rfl⟩
    · exact ⟨le_rfl,dl.trans lo⟩

  have otherFactors (n : ℕ) :
      let A := n.divisorsAntidiagonal.erase (n,1)
      let ratio := ∏ i∈A,(w i.2)^μ i.1
      (32769/32768:ℚ)⁻¹ ≤ ratio ∧ ratio≤32769/32768 := by
    let A := n.divisorsAntidiagonal.erase (n,1)
    let W := ∏i∈A,w i.2
    have inj {i : ℕ×ℕ} (hi : i∈A) {k : ℕ×ℕ} (hk : k∈A) (same : i.2=k.2) : i=k := by
      have ip := (Nat.mem_divisorsAntidiagonal.mp (mem_erase.mp hi).2).1
      have kp := (Nat.mem_divisorsAntidiagonal.mp (mem_erase.mp hk).2).1
      have nz := Nat.right_ne_zero_of_mem_divisorsAntidiagonal (mem_erase.mp hk).2
      apply Prod.ext _ same
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero nz) (by rwa [same,←kp] at ip)
    have floor (q : ℕ) (hq : q∈A.image Prod.snd) : 2≤q := by
      obtain ⟨p,pm,rfl⟩ := mem_image.mp hq
      have prop := mem_erase.mp pm
      have nz := Nat.right_ne_zero_of_mem_divisorsAntidiagonal prop.2
      have eq := (Nat.mem_divisorsAntidiagonal.mp prop.2).1
      by_contra! low
      have one : p.2=1 := by omega
      rw [one,mul_one] at eq
      exact prop.1 (Prod.ext eq one)
    have raw := envelope (A.image Prod.snd) 2 floor
    rw [prod_image (by intro i hi k hk eq;exact inj hi hk eq)] at raw
    have up : W≤32769/32768 := raw.trans (by norm_num)
    have wpos (i : ℕ) : 0<w i := by unfold w;positivity
    have Wpos : 0<W := Finset.prod_pos (fun _ _ => wpos _)
    have low : W⁻¹≤∏i∈A,(w i.2)^μ i.1 := by
      dsimp only [W];rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun _ _ => (inv_pos.mpr (wpos _)).le)
        (fun i _ => (band _ _ (moebius_eq_or i.1)).1)
    refine ⟨(inv_anti₀ Wpos up).trans low,?_⟩
    apply le_trans _ up
    exact Finset.prod_le_prod (fun _ _ => (zpow_pos (wpos _) _).le)
      (fun i _ => (band _ _ (moebius_eq_or i.1)).2)
  have normalized_band {n : ℕ} (hn : Odd n) :
      (257/256:ℚ)^μ n*(32769/32768:ℚ)⁻¹ ≤ scaled n ∧
      scaled n ≤ (257/256:ℚ)^μ n*(32769/32768:ℚ) := by
    have np : 0<n := by obtain ⟨k,e⟩ := hn;omega
    have here : (n,1)∈n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,np.ne'⟩
    let f (i : ℕ×ℕ) : ℚ := (w i.2)^μ i.1
    have split := Finset.mul_prod_erase n.divisorsAntidiagonal f here
    have full : scaled n = f (n,1) * ∏i∈n.divisorsAntidiagonal.erase (n,1),f i :=
      (normalized hn).trans split.symm
    have h := otherFactors n
    change (32769/32768:ℚ)⁻¹ ≤ (∏i∈n.divisorsAntidiagonal.erase (n,1),f i) ∧ _ at h
    have head : f (n,1)=(257/256:ℚ)^μ n := by
      change (1+1/(256:ℚ)^1)^μ n=_
      norm_num
    have pos : 0 ≤ (257/256:ℚ)^μ n := (zpow_pos (by norm_num) _).le
    rw [full,head]
    exact ⟨mul_le_mul_of_nonneg_left h.1 pos,mul_le_mul_of_nonneg_left h.2 pos⟩

  have no_dyadic_slot_tight {n k : ℕ} (hn : Odd n) (sq : Squarefree n)
      (low : factor n ≤ 2^k) (high : 100000*2^k ≤ 100387*factor n) : False := by
    let K := 8*n.totient
    have poweq : (256:ℚ)^n.totient=2^K := by dsimp only [K];rw [pow_mul];norm_num
    have kp : 0<(2:ℚ)^K := by positivity
    have h := normalized_band hn
    have base : scaled n*(2:ℚ)^K = factor n := by
      unfold scaled;rw [poweq,div_mul_cancel₀ _ kp.ne']
    have left : (factor n:ℚ) ≤ (2:ℚ)^k := by exact_mod_cast low
    have right : 100000*(2:ℚ)^k ≤ 100387*factor n := by exact_mod_cast high
    rw [←base] at left right
    have signs := sq_eq_one_iff.mp (moebius_sq_eq_one_of_squarefree sq)
    rcases signs with s|s
    · rw [s,zpow_one] at h
      have lower : (1:ℚ)< scaled n := lt_of_lt_of_le (by norm_num) h.1
      have upper : 100387*scaled n<(200000:ℚ) := by linarith [h.2]
      have kl : K<k := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (by nlinarith [mul_pos (sub_pos.mpr lower) kp])
      have ku : k<K+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (by rw [pow_succ];nlinarith [mul_pos (sub_pos.mpr upper) kp])
      omega
    · rw [s,zpow_neg_one] at h
      have lower : (1:ℚ)<2*scaled n := by linarith [h.1]
      have upper : 100387*scaled n<(100000:ℚ) := by linarith [h.2]
      have kl : K<k+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (by rw [pow_succ];nlinarith [mul_pos (sub_pos.mpr lower) kp])
      have ku : k<K := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp (by nlinarith [mul_pos (sub_pos.mpr upper) kp])
      omega
  have primeLayer {p : ℕ} (pp : p.Prime) (po : Odd p) (k : ℕ) :
      factor (p^(k+1))*(2^(8*p^k)+1)=2^(8*p^(k+1))+1 := by
    have a := oddFactors (po.pow (n:=k))
    have b := oddFactors (po.pow (n:=k+1))
    rw [Nat.prod_divisors_prime_pow pp] at a b
    rw [Finset.prod_range_succ,a] at b
    simpa only [pow_mul,show 2^8=256 by decide,mul_comm (factor _)] using b

  exact ⟨factor,fun _ hn => factor_pos hn,fun _ od => oddFactors od,
    fun _ _ od sq lo hi => no_dyadic_slot_tight od sq lo hi,
    fun _ pp po k => primeLayer pp po k⟩

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction
/-- In a balanced product, each factor of the source can be increased
until their product is the smooth numerator. Process simple primes from
largest to smallest. No remaining shifted prime can supply the largest. -/
theorem allocate_sets {ι : Type*} (I : Finset ι) (P : Finset ℕ) (M : ℕ)
    (q : ι → ℕ) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (∏ i ∈ I, q i)*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P,p)) :
    ∃ (c : ι → ℕ) (T : ι → Finset ℕ), (∀ i ∈ I, q i ≤ c i) ∧ (∏ i ∈ I, c i) = M ∧
      ∀ i∈I,T i⊆P ∧ q i*(∏p∈T i,(p+1))=c i*(∏p∈T i,p) := by
  classical
  induction P using Finset.induction_on_max generalizing q with
  | empty =>
    exact ⟨q,fun _ => ∅,fun _ _ => le_rfl,by simpa using balance,by simp⟩
  | insert p S lt ih =>
    have hp := pr p (Finset.mem_insert_self p S)
    have pnot : p ∉ S := fun h => (lt p h).false
    have pd : p ∣ (∏ i ∈ I, q i)*(∏ j ∈ insert p S, (j+1)) := by
      rw [balance]
      exact (Finset.dvd_prod_of_mem (fun j : ℕ => j) (Finset.mem_insert_self p S)).mul_left _
    have source : p ∣ ∏ i ∈ I, q i := by
      rcases hp.1.dvd_mul.mp pd with h | h
      · exact h
      · obtain ⟨j,hj,hdiv⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp h
        rcases Finset.mem_insert.mp hj with rfl | hrem
        · rw [Nat.add_comm] at hdiv
          exact False.elim (hp.1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl j)).mpr hdiv))
        · have jl := lt j hrem
          have ub := Nat.le_of_dvd (Nat.succ_pos _) hdiv
          have jo := Nat.odd_iff.mp ((pr j (Finset.mem_insert_of_mem hrem)).1.odd_of_ne_two
            (pr j (Finset.mem_insert_of_mem hrem)).2)
          have po := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2)
          omega
    obtain ⟨i,hi,hd⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp source
    obtain ⟨z,hz⟩ := hd
    let q' := Function.update q i ((p+1)*z)
    have inc (j : ι) : q j ≤ q' j := by
      by_cases same : j=i
      · subst j
        simp [q',hz,Nat.add_mul]
      · simp [q',same]
    have eqrest : (∏ j ∈ I.erase i, q' j) = ∏ j ∈ I.erase i, q j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [q',(Finset.mem_erase.mp hj).1]
    have total : (∏ j ∈ I, q' j)*p = (∏ j ∈ I, q j)*(p+1) := by
      rw [←I.mul_prod_erase q' hi,←I.mul_prod_erase q hi,eqrest,hz]
      simp only [q',Function.update_self]
      ac_rfl
    rw [Finset.prod_insert pnot,Finset.prod_insert pnot] at balance
    have next : (∏ i ∈ I, q' i)*(∏ j ∈ S, (j+1)) = M*(∏ j ∈ S, j) := by
      apply Nat.eq_of_mul_eq_mul_right hp.1.pos
      calc
        (∏ i ∈ I, q' i)*(∏ j ∈ S, (j+1))*p =
            (∏ i ∈ I, q' i)*p*(∏ j ∈ S, (j+1)) := by ac_rfl
        _ = (∏ i ∈ I, q i)*(p+1)*(∏ j ∈ S, (j+1)) := by rw [total]
        _ = (M*(∏ j ∈ S,j))*p := by
          simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
    obtain ⟨c,T,mon,prod,parts⟩ := ih q' (fun j hj => pr j (Finset.mem_insert_of_mem hj)) next
    refine ⟨c,Function.update T i (insert p (T i)),fun j hj => (inc j).trans (mon j hj),prod,?_⟩
    intro j hj
    obtain ⟨sub,bill⟩ := parts j hj
    by_cases same : j=i
    · subst j
      rw [Function.update_self]
      have off : p∉T i := fun h => pnot (sub h)
      refine ⟨Finset.insert_subset_insert _ sub,?_⟩
      simp only [q',Function.update_self] at bill
      rw [Finset.prod_insert off,Finset.prod_insert off,hz]
      calc
        _ = p*((p+1)*z*(∏r∈T i,(r+1))) := by ring
        _ = _ := by rw [bill];ring
    · simpa only [Function.update_of_ne same] using
        And.intro (sub.trans (Finset.subset_insert p S)) (show q j*(∏r∈T j,(r+1))=c j*(∏r∈T j,r) by
          simpa only [q',Function.update_of_ne same] using bill)

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction

theorem factor_count_mono {a b : ℕ} (hd : a∣b) (bn : b≠0) : cardFactors a ≤ cardFactors b := by
  obtain ⟨k,rfl⟩ := hd
  rw [cardFactors_mul (left_ne_zero_of_mul bn) (right_ne_zero_of_mul bn)]
  omega

theorem prime_product_count {ι : Type*} (S : Finset ι) (f : ι→ℕ) (pr : ∀i∈S,(f i).Prime) :
    cardFactors (∏i∈S,f i)=S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S fresh ih =>
    have p := pr i (mem_insert_self ..)
    have ps (j : ι) (hj : j∈S) := pr j (mem_insert_of_mem hj)
    rw [prod_insert fresh,card_insert_of_notMem fresh,cardFactors_mul p.ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun j hj => (ps j hj).ne_zero)),cardFactors_apply_prime p,ih ps,add_comm]

theorem odd_charge {ι : Type*} {I S : Finset ι} {c : ι→ℕ} {i j v : ℕ}
    (vpos : 0<v) (sub : S⊆I) (pos : ∀k∈S,0<c k) (multiple : (∏k∈I,c k)=2^i*(257^j*v))
    (nontwo : ∀k∈S,∀a : ℕ,c k≠2^a) : S.card≤j+cardFactors v := by
  classical
  have get (k : ι) (hk : k∈S) : ∃p : ℕ,p.Prime ∧ p≠2 ∧ p∣c k := by
    by_contra! absent
    have only {p : ℕ} (pp : p.Prime) (dv : p∣c k) : p=2 := by
      by_contra off
      exact absent p pp off dv
    exact nontwo k hk _ (Nat.eq_prime_pow_of_unique_prime_dvd (pos _ hk).ne' only)
  choose! f hf using get
  have pd : (∏k∈S,f k) ∣ 2^i*(257^j*v) := by
    rw [←multiple]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun k hk => (hf k hk).2.2)).trans
      (Finset.prod_dvd_prod_of_subset S I c sub)
  have prime2 : (∏k∈S,f k).Coprime 2 := Nat.Coprime.prod_left (fun k hk =>
    (Nat.coprime_primes (hf k hk).1 Nat.prime_two).mpr (hf k hk).2.1)
  have oddD := (prime2.pow_right i).dvd_of_dvd_mul_left pd
  have count := factor_count_mono oddD (by positivity)
  rw [prime_product_count S f (fun k hk => (hf _ hk).1),cardFactors_mul (by positivity) vpos.ne',
    cardFactors_apply_prime_pow (by norm_num : Nat.Prime 257)] at count
  exact count


end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction

theorem many_squarefree (m : ℕ) (mp : 0 < m) :
    2^m.primeFactors.card  ≤  (m.divisors.filter (fun d => Squarefree d)).card := by
  classical
  rw [←Finset.card_powerset]
  let prod (T : Finset ℕ) := ∏p∈T,p
  have pr {T : Finset ℕ} (sub : T∈m.primeFactors.powerset) (p : ℕ) (mem : p∈T) : p.Prime :=
    (Nat.mem_primeFactors.mp ((mem_powerset.mp sub) mem)).1
  apply Finset.card_le_card_of_injOn prod
  · intro T sub
    have dv : prod T∣m := (Finset.prod_dvd_prod_of_subset T m.primeFactors id (mem_powerset.mp sub)).trans m.prod_primeFactors_dvd
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,mp.ne'⟩,?_⟩
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (pr sub p hp).squarefree)
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr sub _ hp) (pr sub _ hq)).mpr ne)
  · intro S hs T ht eq
    have a := Nat.primeFactors_prod (pr hs)
    have b := Nat.primeFactors_prod (pr ht)
    change prod S=prod T at eq
    exact a.symm.trans ((congrArg Nat.primeFactors eq).trans b)


end CyclotomicBudget

namespace OMA.QIndex
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1


theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : (∏p∈T,(1+1/(p:ℚ)))≤ (∏p∈S,(1+1/(p:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    (∏p∈S,(1+1/(p:ℚ))) ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : (∏p∈S,(1+1/(p:ℚ))) ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*(∏p∈S,(1+1/(p:ℚ)))=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*(∏p∈S,(1+1/(p:ℚ)))=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : (∏p∈S,(1+1/(p:ℚ))) < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*((∏p∈S,(1+1/(p:ℚ)))*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change (∏p∈S,(1+1/(p:ℚ))) ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*((∏p∈S,(1+1/(p:ℚ)))*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem no_three_mersenne {n : ℕ} (h : 3∣n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h (by decide : 2^3 ≡ 1 [MOD 7])
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*(∏p∈S,(1+1/(p:ℚ)))=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end OMA.QIndex

/- The closure and uniqueness of a purely dyadic forest follow from its
exact balance and the distinct primes in its denominator. -/

namespace OMA.QIndex
open Finset

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*(∏p∈S,(1+1/(p:ℚ)))=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : (∏p∈S,(1+1/(p:ℚ)))*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

/-- A pure complementary factor of the reduced binary seed forces the leaf
of Mersenne exponent 8d+1 in its own denominator. -/
theorem pure_leaf {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have k4 : (4:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ 8*u-8*d by omega)
  apply tail_forces_leaf (by omega : 16≤8*d) (show Even (8*d) from ⟨4*d,by omega⟩) k4 pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QIndex

namespace CyclotomicBudget
open Finset ArithmeticFunction

theorem near_power {d u F : ℕ} (d2 : 2 ≤ d) (du : d < u)
    (src : F*(2^(8*d)+1)=2^(8*u)+1) :
    3*2^(8*u-8*d) < 4*F ∧ F < 2^(8*u-8*d) := by
  let K := 2^(8*u-8*d)
  let T := 2^(8*d)
  have base : K*T=2^(8*u) := by dsimp [K,T];rw [←pow_add];congr 1;omega
  have eq : F*(T+1)=K*T+1 := by rw [base];exact src
  have four : 4 ≤ T := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have large : 1 < K := Nat.one_lt_pow (by omega) (by decide)
  change 3*K < 4*F ∧ F < K
  constructor
  · by_contra! bad
    have lb := Nat.mul_le_mul_right (T+1) bad
    nlinarith [Nat.mul_le_mul_left K four]
  · by_contra! bad
    have lb := Nat.mul_le_mul_right (T+1) bad
    nlinarith

theorem isolated_layer {d u F c : ℕ} {S : Finset ℕ}
    (d2 : 2 ≤ d) (du : d < u) (d3 : 3∣8*d+1)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (low : F ≤ c) (cap : c < 2*F)
    (layer : F*(2^(8*d)+1)=2^(8*u)+1)
    (forest : F*(∏p∈S,(p+1))=c*(∏p∈S,p)) : ∀i : ℕ,c≠2^i := by
  rintro i rfl
  have near := near_power d2 du layer
  have up : i < (8*u-8*d)+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [pow_succ];omega)
  have above : 8*u-8*d < i+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [pow_succ];omega)
  have ieq : i=8*u-8*d := by omega
  subst i
  have noThree : 3∉S := by
    intro three
    have rest : (∏p∈S.erase 3,p) ≤ ∏p∈S.erase 3,(p+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
    have den : 0 < ∏p∈S.erase 3,p := prod_pos (fun p hp => (pr _ (mem_erase.mp hp).2).1.pos)
    rw [←S.mul_prod_erase (fun p => p+1) three,←S.mul_prod_erase (fun p : ℕ => p) three] at forest
    change F*(4*(∏p∈S.erase 3,(p+1))) = 2^(8*u-8*d)*(3*(∏p∈S.erase 3,p)) at forest
    have w := Nat.mul_le_mul_left (4*F) rest
    have v := Nat.mul_lt_mul_of_pos_right near.1 den
    nlinarith
  have hp := (OMA.QIndex.pure_leaf d2 du (fun p hp => ⟨(pr p hp).1,(pr p hp).2,fun eq => noThree (eq ▸ hp)⟩) layer forest).2
  exact OMA.QIndex.no_three_mersenne d3 (by omega) hp


end CyclotomicBudget

namespace CyclotomicBudget
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem raw_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ p≠2) ∧
      (2^(padicValNat 2 n)+1)*(1+257^(n.factorization 257))*(∏p∈P,(p+1))
      =2^(padicValNat 2 n+1)*257^(n.factorization 257)*(∏p∈P,p) := by
  obtain ⟨div,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨pr,eq⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257),div,hn.2.ne'⟩) (by decide) simple
  rw [n.factorization_def Nat.prime_two] at eq
  exact ⟨_,pr,eq⟩

theorem index_excludes_three {a e : ℕ} {P : Finset ℕ} (phase : a%16=8)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (raw : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : ¬3∣a/8 := by
  intro dv
  obtain ⟨k,eq⟩ := dv
  have odd : Odd k := ⟨k/2,by omega⟩
  have power : a=24*k := by omega
  have hit : 97∣2^a+1 := by
    rw [power,pow_mul]
    exact (by decide : 97∣2^24+1).trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^24) 1)
  obtain ⟨_,root,_,_,_,sq,_,_⟩ := facts pr (prime_dvd_prime_pow (e:=e) (by norm_num : Nat.Prime 257)) raw
  have member := root 97 (by norm_num) (by decide) (by decide) hit
  exact sq 7 (by norm_num) (by decide) (by decide) 97 member (by decide)

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction

set_option maxHeartbeats 2000000 in
theorem physical_index {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (phase : padicValNat 2 n%16=8) :
    let m := padicValNat 2 n/8
    let e := n.factorization 257
    ¬3∣m ∧ 2^m.primeFactors.card ≤ e+179 ∧ (∀p∈m.primeFactors,m.factorization p ≤ 2*e+2) ∧ cardFactors m ≤ 2*e+2*m.primeFactors.card := by
  classical
  obtain ⟨factor,posFactor,oddPieces,noSlot,primePiece⟩ := cyclotomic_family
  let pool (m : ℕ) := insert 0 m.divisors
  let piece (e d : ℕ) := if d=0 then 257^e+1 else factor d

  let Frame (m e a : ℕ) (P : Finset ℕ) (c : ℕ→ℕ) (T : ℕ→Finset ℕ) : Prop :=
    (∀d∈pool m,0 < piece e d) ∧ (∀d∈pool m,piece e d ≤ c d) ∧
    (∏d∈pool m,c d)=2^(a+1)*(257^e*1) ∧
    (∏d∈pool m,c d) < 2*(∏d∈pool m,piece e d) ∧
    ∀d∈pool m,T d⊆P ∧ piece e d*(∏p∈T d,(p+1))=c d*(∏p∈T d,p)
  have frame {a e : ℕ} {P : Finset ℕ} (phase : a%16=8) (pr : ∀p∈P,p.Prime ∧ p≠2)
      (raw : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
      ∃ c T, Frame (a/8) e a P c T := by
    let m := a/8
    have odd : Odd m := ⟨a/16,by dsimp [m];omega⟩
    have mp : 0 < m := by obtain ⟨k,eq⟩ := odd;omega
    have np {d : ℕ} (hd : d∈m.divisors) : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 mp
    have z0 : 0∉m.divisors := fun h => (np h).false
    have same : 256^m=2^a := calc
      _ = (2^8)^m := rfl
      _ = 2^a := by rw [←pow_mul,show 8*m=a by dsimp [m];omega]
    have pf : (∏d∈pool m,piece e d)=(2^a+1)*(1+257^e) := by
      dsimp only [pool]
      rw [prod_insert z0,show piece e 0=257^e+1 by simp [piece],mul_comm]
      have part : (∏d∈m.divisors,piece e d)=256^m+1 :=
        (prod_congr rfl (fun d hd => if_neg (np hd).ne')).trans (oddPieces _ odd)
      rw [part,same,add_comm (257^e)]
    have raw' : (∏d∈pool m,piece e d)*(∏p∈P,(p+1))=(2^(a+1)*257^e)*(∏p∈P,p) := by rw [pf,raw]
    obtain ⟨c,T,grow,total,subforest⟩ := allocate_sets (pool m) P _ (piece e) pr raw'
    refine ⟨c,T,?_,grow,by simpa using total,?_,subforest⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl|hd
      · simp [piece]
      · simpa [piece,(np hd).ne'] using posFactor _ (np hd)
    · rw [total,pf,pow_succ]
      nlinarith [show 0 < 2^a by positivity, show 0 < 257^e by positivity]

  have smallFrame {m e a : ℕ} {P : Finset ℕ} {c T} (h : Frame m e a P c T)
      {d : ℕ} (hd : d∈pool m) : c d < 2*piece e d := by
    have pos : 0 < ∏k∈(pool m).erase d,piece e k := prod_pos (fun k hk => h.1 k (mem_erase.mp hk).2)
    have rest : (∏k∈(pool m).erase d,piece e k) ≤ ∏k∈(pool m).erase d,c k :=
      prod_le_prod' (fun k hk => h.2.1 k (mem_erase.mp hk).2)
    apply Nat.lt_of_mul_lt_mul_right (a:=∏k∈(pool m).erase d,piece e k)
    calc
      c d*(∏k∈(pool m).erase d,piece e k) ≤ c d*(∏k∈(pool m).erase d,c k) := Nat.mul_le_mul_left _ rest
      _ = _ := (pool m).mul_prod_erase c hd
      _ < _ := h.2.2.2.1
      _ = _ := by rw [mul_assoc,(pool m).mul_prod_erase (piece e) hd]

  have distinctFrame {m e a : ℕ} {P : Finset ℕ} {c T} (h : Frame m e a P c T)
      (mp : 0 < m) (od : Odd m) : 2^m.primeFactors.card ≤ e+179 := by
    classical
    let I := pool m
    let S := m.divisors.filter (fun d => Squarefree d)
    let isPure := fun d : ℕ => ∃k : ℕ,c d=2^k
    let H := S.filter isPure
    let C := S.filter (fun d => ¬isPure d)
    let ratio := fun d : ℕ => (c d:ℚ)/piece e d
    have si : S⊆I := fun d hd => mem_insert_of_mem (mem_filter.mp hd).1
    have hi : H⊆I := fun d hd => si (mem_filter.mp hd).1
    have ci : C⊆I := fun d hd => si (mem_filter.mp hd).1
    have pos (d : ℕ) (hd : d∈I) : (0:ℚ)<piece e d := by exact_mod_cast h.1 d hd
    have minone (d : ℕ) (hd : d∈I) : 1 ≤ ratio d :=
      (le_div_iff₀ (pos d hd)).mpr (by simpa [one_mul] using (show (piece e d:ℚ) ≤ c d by exact_mod_cast h.2.1 d hd))
    have total : (∏d∈I,ratio d) < 2 := by
      change (∏d∈I,(c d:ℚ)/(piece e d:ℚ)) < 2
      rw [prod_div_distrib]
      apply (div_lt_iff₀ (prod_pos pos)).mpr
      exact_mod_cast h.2.2.2.1
    have heavy (d : ℕ) (hd : d∈H) : (100387/100000:ℚ) ≤ ratio d := by
      obtain ⟨mem,k,ck⟩ := mem_filter.mp hd
      have data := mem_filter.mp mem
      obtain ⟨v,mul⟩ := (Nat.mem_divisors.mp data.1).1
      have dOdd := (Nat.odd_mul.mp (mul ▸ od : Odd (d*v))).1
      have dp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp data.1).1 mp
      have eq : piece e d=factor d := if_neg dp.ne'
      have lb := h.2.1 d (si mem)
      rw [eq,ck] at lb
      have imposs := noSlot d k dOdd data.2 lb
      have huge : 100387*factor d < 100000*2^k := lt_of_not_ge imposs
      change _ ≤ (c d:ℚ)/piece e d
      apply (le_div_iff₀ (pos _ (hi hd))).mpr
      rw [eq,ck]
      have cast : 100387*(factor d:ℚ) < 100000*(2:ℚ)^k := by exact_mod_cast huge
      push_cast;linarith
    have power : (100387/100000:ℚ)^H.card < 2 := by
      apply lt_of_le_of_lt _ total
      calc
        _ = ∏_∈H,(100387/100000:ℚ) := by rw [prod_const]
        _ ≤ ∏d∈H,ratio d := prod_le_prod (fun _ _ => by norm_num) heavy
        _ ≤ _ := prod_le_prod_of_subset_of_one_le hi
          (fun d hd => zero_le_one.trans (minone d (hi hd))) (fun d hd _ => minone d hd)
    have countH : H.card ≤ 179 := by
      by_contra! ge
      have cross : (2:ℚ) ≤ (100387/100000:ℚ)^180 := by decide +kernel
      exact (not_lt_of_ge (cross.trans (pow_le_pow_right₀ (by norm_num) ge))) power
    have pay (d : ℕ) (hd : d∈C) (k : ℕ) (eq : c d=2^k) := (mem_filter.mp hd).2 ⟨k,eq⟩
    have countC := odd_charge (v:=1) (by decide) ci
      (fun d hd => (h.1 d (ci hd)).trans_le (h.2.1 d (ci hd))) h.2.2.1 pay
    rw [cardFactors_one,Nat.add_zero] at countC
    have split := Finset.card_filter_add_card_filter_not (s:=S) isPure
    have count := many_squarefree m mp
    change H.card+C.card=S.card at split
    change 2^m.primeFactors.card ≤ S.card at count
    omega

  have square_class {p : ℕ} (pp : p.Prime) (off : p≠3) (i : ℕ) :
      3∣8*p^(2*(i+1))+1 := by
    have no : ¬3∣p := fun h => off ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp h).symm
    have res : p%3=1 ∨ p%3=2 := by omega
    have square : p^2%3=1 := by rw [Nat.pow_mod];rcases res with h|h <;> rw [h]
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod,square,one_pow]
    decide

  have powerSet {m e a : ℕ} {P : Finset ℕ} {c T} (h : Frame m e a P c T)
      (mp : 0 < m) (pr : ∀p∈P,p.Prime ∧ p≠2) {p : ℕ} (pp : p.Prime) (po : Odd p) (off : p≠3) :
      let n := (m.factorization p-1)/2
      let S := (range n).image (fun i => p^(2*(i+1)+1))
      S⊆pool m ∧ S.card=n ∧ ∀q∈S,∀k : ℕ,c q≠2^k := by
    let n := (m.factorization p-1)/2
    let idx (i : ℕ) := p^(2*(i+1)+1)
    let S := (range n).image idx
    have valid {i : ℕ} (hi : i∈range n) : idx i∈m.divisors := by
      refine Nat.mem_divisors.mpr ⟨(pp.pow_dvd_iff_le_factorization mp.ne').mpr ?_,mp.ne'⟩
      have lt := mem_range.mp hi
      dsimp [n] at lt
      omega
    have sub : S⊆pool m := by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_insert_of_mem (valid hi)
    have payer (q : ℕ) (hq : q∈S) : ∀k : ℕ,c q≠2^k := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      have idxmem := valid hi
      have idxpos : 0 < idx i := pow_pos pp.pos _
      have root : piece e (idx i)=factor (idx i) := if_neg idxpos.ne'
      have ub := smallFrame h (sub (mem_image_of_mem idx hi))
      have lb := h.2.1 (idx i) (sub (mem_image_of_mem idx hi))
      obtain ⟨subset,eq⟩ := h.2.2.2.2 _ (sub (mem_image_of_mem idx hi))
      rw [root] at eq ub lb
      have d2 : 2 ≤ p^(2*(i+1)) := pp.two_le.trans
        (by simpa using Nat.pow_le_pow_right pp.pos (show 1 ≤ 2*(i+1) by omega))
      have du : p^(2*(i+1)) < p^(2*(i+1)+1) := Nat.pow_lt_pow_right pp.one_lt (by omega)
      exact isolated_layer d2 du (square_class pp off i) (fun r hr => pr r (subset hr))
        lb ub (primePiece _ pp po (2*(i+1))) eq
    have card : S.card=n := by
      dsimp only [S]
      rw [card_image_of_injective _ (by
        intro i k eq
        have same := Nat.pow_right_injective pp.one_lt (show p^(2*(i+1)+1)=p^(2*(k+1)+1) from eq)
        omega),card_range]
    exact ⟨sub,card,payer⟩

  have omegaBound {m e a : ℕ} {P : Finset ℕ} {c T} (h : Frame m e a P c T)
      (od : Odd m) (no3 : ¬3∣m) (pr : ∀p∈P,p.Prime ∧ p≠2) :
      cardFactors m ≤ 2*e+2*m.primeFactors.card := by
    classical
    let n (p : ℕ) := (m.factorization p-1)/2
    let sel (p : ℕ) := (range (n p)).image (fun i => p^(2*(i+1)+1))
    let A := m.primeFactors.biUnion sel
    have mp : 0 < m := by obtain ⟨k,eq⟩ := od;omega
    have data (p : ℕ) (hp : p∈m.primeFactors) :
        sel p⊆pool m ∧ (sel p).card=n p ∧ ∀q∈sel p,∀k : ℕ,c q≠2^k := by
      obtain ⟨pp,dv,nz⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨b,eq⟩ := dv
      exact powerSet h mp pr pp (Nat.odd_mul.mp (eq ▸ od : Odd (p*b))).1
        (fun ep => no3 (ep ▸ eq ▸ dvd_mul_right p b))
    have dis : (m.primeFactors : Set ℕ).PairwiseDisjoint sel := by
      intro p hp q hq ne
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨i,_,ei⟩ := mem_image.mp hz
      obtain ⟨k,_,ek⟩ := mem_image.mp hz'
      have pp := (Nat.mem_primeFactors.mp hp).1
      have qp := (Nat.mem_primeFactors.mp hq).1
      have pd : p∣q^(2*(k+1)+1) := (ei.trans ek.symm) ▸ (dvd_pow_self p (by omega : 2*(i+1)+1≠0))
      exact ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow pd))
    have size : A.card=∑p∈m.primeFactors,n p := by
      rw [show A=m.primeFactors.biUnion sel by rfl,card_biUnion dis]
      exact sum_congr rfl (fun p hp => (data p hp).2.1)
    have sub : A⊆pool m := by
      intro q hq
      obtain ⟨p,hp,mq⟩ := mem_biUnion.mp hq
      exact (data p hp).1 mq
    have out (q : ℕ) (hq : q∈A) : ∀k : ℕ,c q≠2^k := by
      obtain ⟨p,hp,mq⟩ := mem_biUnion.mp hq
      exact (data p hp).2.2 q mq
    have charge := odd_charge (S:=A) (v:=1) (by decide) sub
      (fun d hd => (h.1 d (sub hd)).trans_le (h.2.1 d (sub hd))) h.2.2.1 out
    rw [size,cardFactors_one,Nat.add_zero] at charge
    have per (p : ℕ) : m.factorization p ≤ 2*n p+2 := by dsimp [n];omega
    have all := sum_le_sum (s:=m.primeFactors) (fun p _ => per p)
    rw [sum_add_distrib,←mul_sum,sum_const] at all
    have actual : cardFactors m=∑p∈m.primeFactors,m.factorization p := cardFactors_eq_sum_factorization
    rw [actual]
    simp only [smul_eq_mul] at all
    omega

  let a := padicValNat 2 n
  let m := a/8
  have od : Odd m := ⟨a/16,by dsimp only [m];change a%16=8 at phase;omega⟩
  have mp : 0 < m := by obtain ⟨k,eq⟩ := od;omega
  obtain ⟨P,pr,raw⟩ := raw_sources hn hs
  have no3 := index_excludes_three phase pr raw
  obtain ⟨c,T,fr⟩ := frame phase pr raw
  refine ⟨no3,distinctFrame fr mp od,?_,omegaBound fr od no3 pr⟩
  intro p hp
  have dat := Nat.mem_primeFactors.mp hp
  obtain ⟨k,eq⟩ := dat.2.1
  have po := (Nat.odd_mul.mp (eq ▸ od : Odd (p*k))).1
  obtain ⟨sub,card,pay⟩ := powerSet fr mp pr dat.1 po (fun h => no3 (h ▸ dat.2.1))
  have count := odd_charge (v:=1) (by decide) sub (fun d hd => (fr.1 d (sub hd)).trans_le (fr.2.1 d (sub hd))) fr.2.2.1 pay
  rw [card,cardFactors_one,Nat.add_zero] at count
  omega

end CyclotomicBudget

namespace CyclotomicBudget
open Finset ArithmeticFunction

theorem smooth_index {m E B : ℕ} (mp : 0 < m)
    (rank : 2^m.primeFactors.card ≤ E+179) (count : cardFactors m ≤ 2*E+2*m.primeFactors.card)
    (smooth : ∀p∈m.primeFactors,p ≤ B) :
    m ≤ (max 1 B)^(2*E+2*Nat.log 2 (E+179)) := by
  let b := max 1 B
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
  have eq : (∏p∈m.primeFactors,p^m.factorization p)=m := Nat.prod_factorization_pow_eq_self mp.ne'
  have factors : cardFactors m=∑p∈m.primeFactors,m.factorization p := cardFactors_eq_sum_factorization
  have size := Nat.le_log_of_pow_le (by decide : 1 < 2) rank
  calc
    m = _ := eq.symm
    _ ≤ ∏p∈m.primeFactors,b^m.factorization p := prod_le_prod' (fun p hp =>
      Nat.pow_le_pow_left ((smooth p hp).trans (le_max_right ..)) _)
    _ = b^(cardFactors m) := by rw [prod_pow_eq_pow_sum,factors]
    _ ≤ _ := Nat.pow_le_pow_right bp (by omega)

end CyclotomicBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1
open Finset CyclotomicBudget

/-- For a single prime-power index, bound the prime base at each fixed multiplicity. -/
def H1 : Prop :=
  ∀ E k : ℕ, ∃ B : ℕ, ∀ n p : ℕ, 0 < k → k ≤ 2*E+2 → (
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) →
    p.Prime → p≠2 → p≠3 → padicValNat 2 n/8=p^k → p ≤ B

/-- For a mixed index with a fixed number of distinct primes, bound only its largest prime. -/
def H2 : Prop :=
  ∀ E r : ℕ, ∃ B : ℕ, ∀ n : ℕ, 2 ≤ r → 2^r ≤ E+179 → (
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) →
    let m := padicValNat 2 n/8
    m.primeFactors.card=r → ¬3∣m → (∀q∈m.primeFactors,m.factorization q ≤ 2*E+2) →
    ∀p∈m.primeFactors,(∀q∈m.primeFactors,q ≤ p) → p ≤ B

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H2 := by
  classical
  let admissible (E n : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)
  intro one many E
  let L := (range (2*E+3)).sup (fun k => (one E k).choose)
  let R := (range (Nat.log 2 (E+179)+1)).sup (fun r => (many E r).choose)
  let B := max L R
  refine ⟨8*(max 1 B)^(2*E+2*Nat.log 2 (E+179)),?_⟩
  intro n hn hs phase even limit level avoid
  have good : admissible E n := ⟨hn,hs,phase,even,limit,level,avoid⟩
  let a := padicValNat 2 n
  let m := a/8
  have mp : 0 < m := by change a%16=8 at phase;dsimp only [m];omega
  obtain ⟨no3,rank,degree,omegaCount⟩ := physical_index hn hs phase
  have rankE : 2^m.primeFactors.card ≤ E+179 := rank.trans (Nat.add_le_add_right limit 179)
  have degreeE (p : ℕ) (hp : p∈m.primeFactors) : m.factorization p ≤ 2*E+2 :=
    (degree p hp).trans (by omega)
  have smooth (q : ℕ) (hq : q∈m.primeFactors) : q ≤ B := by
    have non : m.primeFactors.Nonempty := ⟨q,hq⟩
    by_cases s : m.primeFactors.card=1
    · obtain ⟨p,eq⟩ := Finset.card_eq_one.mp s
      have qp : q=p := mem_singleton.mp (eq ▸ hq)
      subst p
      have degreePos := (Nat.mem_primeFactors.mp hq).1.factorization_pos_of_dvd mp.ne' (Nat.mem_primeFactors.mp hq).2.1
      have form : m=q^m.factorization q := by
        have prod : (∏p∈m.primeFactors,p^m.factorization p)=m := Nat.prod_factorization_pow_eq_self mp.ne'
        rw [eq,prod_singleton] at prod;exact prod.symm
      have q2 : q≠2 := by
        rintro rfl
        have od : m%2=1 := by change a%16=8 at phase;dsimp [m];omega
        have dv := (Nat.mem_primeFactors.mp hq).2.1
        omega
      have q3 : q≠3 := fun eq => no3 (eq ▸ (Nat.mem_primeFactors.mp hq).2.1)
      have small := (one E (m.factorization q)).choose_spec n q degreePos (degreeE _ hq) good
        (Nat.mem_primeFactors.mp hq).1 q2 q3 form
      have mem : m.factorization q∈range (2*E+3) := mem_range.mpr (by have := degreeE q hq;omega)
      exact small.trans ((le_sup (f:=fun k => (one E k).choose) mem).trans (le_max_left L R))
    · let p := m.primeFactors.max' non
      have pm : p∈m.primeFactors := max'_mem _ _
      have top (z : ℕ) (hz : z∈m.primeFactors) : z ≤ p := le_max' _ _ hz
      have two : 2 ≤ m.primeFactors.card := by have := Finset.card_pos.mpr non;omega
      have cap := (many E m.primeFactors.card).choose_spec n two rankE good rfl no3 degreeE p pm top
      have mem : m.primeFactors.card∈range (Nat.log 2 (E+179)+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) rankE))
      exact (top q hq).trans (cap.trans ((le_sup (f:=fun r => (many E r).choose) mem).trans (le_max_right L R)))
  have bound := smooth_index mp rankE (omegaCount.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 limit) _)) smooth
  change a%16=8 at phase
  have aeq : a=8*m := by dsimp [m];omega
  calc
    a = 8*m := aeq
    _ ≤ _ := Nat.mul_le_mul_left 8 bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1
