import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

/-! Unitary perfect numbers with a single repeated odd prime, occurring as 5^4.

The structural argument in PR #39239 is by Aryan-Poonacha. The bound 758
on a supplier of 3 is due to CataP97, using Graham's path argument and
prior weights of adammcarter and MatriX-. The finite proof adapts
MatriX-'s checker in PR #42675 and the author's exponent-eleven work.
This file prices the remaining prime chains, certifies their finite
possibilities, and recovers Wall's known number as the only member of
this family. Wall's number and its discovery are due to Charles R. Wall.
The small-exponent sieve uses adammcarter's registered reduction.

https://github.com/CataP97/open-math-agents/blob/2d0b6a2ab0aed5c55f495b83130f217c9a33f18c/research/erdos1052-five-four-supplier/SupplierBound.lean
https://doi.org/10.4153/CMB-1975-021-9
-/

/- Generic finite certificate checker adapted from MatriX- (PR #42675). -/
namespace FiveEvent
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(5^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*5^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*5^j := by
      have hpos : 0 < (2:Nat)^k*5^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*5^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(5^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*5^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*5^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=5 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_five.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=5 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hdvd : n ∣ 2^K*5^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*5^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 5
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*5^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=5 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 5 ∉ slots := fun hc => by have := (hp 5 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 5 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 5 Nat.prime_five
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=5
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp5 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
def windowDoubles (K lo hi z : ℕ) : List ℕ :=
  let offset := ((lo+1)/z).log2
  doubles (hi+1) (K-offset) (z * 2^offset)

theorem window_complete {K lo hi z e p : ℕ} (hz : 0<z) (hf : e<K)
    (he : p+1=z*2^e) (hlo : lo<p) (hhi : p≤hi) :
    p+1 ∈ windowDoubles K lo hi z := by
  let off := ((lo+1)/z).log2
  have hdiv : (lo+1)/z ≤ 2^e := by
    have h := Nat.div_le_div_right (c:=z) (show lo+1 ≤ p+1 by omega)
    simpa [he,Nat.mul_div_cancel_left _ hz] using h
  have hOff : off ≤ e := by
    by_cases h : (lo+1)/z=0
    · simp [off,h]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
        ((Nat.log2_self_le h).trans hdiv)
  have hpow : p+1 = (z*2^off)*2^(e-off) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hOff, he]
  change p+1 ∈ doubles (hi+1) (K-off) (z*2^off)
  rw [hpow]
  exact doubles_complete _ _ _ _ (by omega) (by rw [← hpow]; omega)

def boundedCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  (products ((hi+1)/2) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      (windowDoubles K lo hi (2*(5^j*d))).filterMap
        (fun z => if lo+1 < z then some (z-1) else none)

theorem bounded_candidate_of_prime_dvd {K b lo hi p : ℕ} {slots : List ℕ}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ boundedCandidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have heven : 2 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k,j,hk,hK,hb,hform⟩ := divisor_form (by omega : p+1≠0) heven hnd hs hdvd
  let d := (slots.filter (fun c => decide (c ∣ p+1))).prod
  have hd : 0<d := List.prod_pos (fun c hc => (hs c (List.mem_filter.mp hc).1).1.pos)
  let e := k-1
  have he : k = e+1 := by dsimp [e]; omega
  have hshift : p+1=(2*(5^j*d))*2^e := by rw [hform,he,pow_succ]; dsimp [d]; ac_rfl
  have hdhi : d ≤ (hi+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have h1 : 1≤5^j := Nat.one_le_pow j 5 (by decide)
    have h2 : 1≤2^e := Nat.one_le_pow e 2 (by decide)
    calc
      d*2 = 2*(1*d)*1 := by ring
      _ ≤ (2*(5^j*d))*2^e := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d h1)) h2
      _ = p+1 := hshift.symm
      _ ≤ hi+1 := by omega
  have hdm := products_filter_complete ((hi+1)/2) slots (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hdhi
  apply List.mem_flatMap.mpr
  refine ⟨d,hdm,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_filterMap.mpr
  exact ⟨p+1,window_complete (by positivity) (by omega) hshift hlo hhi,by simp [hlo]⟩

def smallFactorReject (p : ℕ) : Bool :=
  let g := Nat.gcd p 2305567963945518424753102147331756070
  decide (1 < g ∧ g < p)

theorem smallFactorReject_sound {p : ℕ} (h : smallFactorReject p = true) : ¬p.Prime := by
  intro hp
  have hb := of_decide_eq_true h
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p 2305567963945518424753102147331756070)
  change 1 < p.gcd 2305567963945518424753102147331756070 ∧ _ at hb
  omega

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)
def pool (p : Nat) : Nat :=
  let i := p%509
  (if i < 254 then (if i < 127 then (if i < 63 then (if i < 31 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 72146933007473 else (if i < 2 then 32844061359862995730017069182682806933 else 301873958946327545855)) else (if i < 5 then (if i < 4 then 242123145023552804129594942030872961 else 1872349459537799502820204527463865069) else (if i < 6 then 280753661532870544541731526690497 else 3685687916453742973880953261610171451045800288621))) else (if i < 11 then (if i < 9 then (if i < 8 then 3026642243097609054281820039211964317092492329857631 else 13138850405820597513622832488950463108140901) else (if i < 10 then 182322333656930112373413530015165505011 else 381373204922516617)) else (if i < 13 then (if i < 12 then 65120761306263877119431367375278307617 else 153628254746923611814511109587959) else (if i < 14 then 521221248113213292197219573198577653676296956894695525643 else 1155862613507357012071146981752429)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 77037901323862455139040806024292267 else 92868652111651186369428337) else (if i < 18 then 66575128099833010691459571532507 else 1637391088627512793364260529250214223)) else (if i < 21 then (if i < 20 then 160886117419648727873 else 221959196035361813220520650102685067010463367951893493) else (if i < 22 then 431448338248044931460895341762219532267529977540683 else 868150906453067873331839529185454225251))) else (if i < 27 then (if i < 25 then (if i < 24 then 13783103647726514740407314393754089166788375419 else 898304411117834049197089650134137752665658343867) else (if i < 26 then 19683433023641360835659237623 else 232393411395849402678247423102610192506063721)) else (if i < 29 then (if i < 28 then 1458510128501639762567 else 28363016429259619158233677603828893647) else (if i < 30 then 18637990513101125914250948805462310729 else 853636681458147317701449340907252592999190963))))) else (if i < 47 then (if i < 39 then (if i < 35 then (if i < 33 then (if i < 32 then 226042787811428051811198899001033239315 else 15383107643729152867123474263572812737062505173) else (if i < 34 then 1799532974491068131589992802609938250353 else 8122980512822049093013478560154039)) else (if i < 37 then (if i < 36 then 36322724759699303067358793408084645069 else 31742369467146047366265632078905819) else (if i < 38 then 1913462462835921676151098848526518674830531 else 2397382012561281530929))) else (if i < 43 then (if i < 41 then (if i < 40 then 223544368586355711479710716096833 else 2434295992058523707824607880317077) else (if i < 42 then 6888358407461518786992689377049259212743 else 32104530288179176097070869575237)) else (if i < 45 then (if i < 44 then 4840146355083096380894519807541763434262289 else 122075234861244404456015475148070332290497) else (if i < 46 then 19975979163504204198106164043548725454546115293722179148074186615709722583 else 4271330925111433486198535044404675140784930697)))) else (if i < 55 then (if i < 51 then (if i < 49 then (if i < 48 then 3157452452621518537598852713 else 865593885279039005311029016713943156864320799) else (if i < 50 then 2835150047994638037652157699605948801 else 97962913872243462999124145139707311)) else (if i < 53 then (if i < 52 then 87390633832388974470974102610382506138679277 else 1078672866793019317) else (if i < 54 then 1020331796546948989199545286576200864613 else 1284403868193223813107569959619))) else (if i < 59 then (if i < 57 then (if i < 56 then 581804849272274097271284096168941398765 else 300816183970420551742332425462743) else (if i < 58 then 18588972081716862410694982698272868410459 else 100146388874513184857)) else (if i < 61 then (if i < 60 then 95000672171263340115324161 else 3485480158023573864002044748514021691544840873045) else (if i < 62 then 38578793155427836457974692171923268495678089 else 2483735401601931244794873430196401970441)))))) else (if i < 95 then (if i < 79 then (if i < 71 then (if i < 67 then (if i < 65 then (if i < 64 then 249293969599377830280608769292607123059 else 8763514524000652218369485290988038046089973) else (if i < 66 then 18279145945640149934565491940493351 else 1762384225505082443870192298409583411)) else (if i < 69 then (if i < 68 then 94734129770669669808715304966629603852357 else 406205632086865367732741290007612132455) else (if i < 70 then 463645497500698420062888093836754913165107711906521 else 4191826544423918441164385778515413153488954678068381))) else (if i < 75 then (if i < 73 then (if i < 72 then 133065423609236404902443315424832386840588048298771585 else 346070584196512499379320897330689223728649951393) else (if i < 74 then 46478591457913765089424505 else 3714398350908899369851360315630797753249149868307)) else (if i < 77 then (if i < 76 then 18184421940468649993759712253437443 else 4999761137187219861740976735245018027638598126461) else (if i < 78 then 139134668518606250116619879 else 16097729724223)))) else (if i < 87 then (if i < 83 then (if i < 81 then (if i < 80 then 267428172435417625510704042281776075813 else 57470489780533418557794751) else (if i < 82 then 216401916854585351046765773942036079560053935361975013848057 else 1630079701299634012455779833)) else (if i < 85 then (if i < 84 then 36583196109393178696698283951945 else 6058649843824698374434671048149) else (if i < 86 then 1266313788648483305 else 2692567230358899338741030149))) else (if i < 91 then (if i < 89 then (if i < 88 then 5023588574244778278501227689864678063 else 5642247506044010629997565170681293823775084412813651) else (if i < 90 then 27580605761417449504099137013893325347329798143064181937 else 3646060323859345616186929)) else (if i < 93 then (if i < 92 then 14058348084856103829480989449 else 108717007409348393785) else (if i < 94 then 706899251934287720847789057108863933 else 35640640677534440755132938972073963514523616883035))))) else (if i < 111 then (if i < 103 then (if i < 99 then (if i < 97 then (if i < 96 then 757878679689538383911275322661054983 else 1166005041695833) else (if i < 98 then 457993307294410405713885021281 else 251263285270354304502943539802261313486050306082735)) else (if i < 101 then (if i < 100 then 27579383471546440630403532593 else 644099620710244164157192014697) else (if i < 102 then 768060980876844993419993336695109677786166133263348633624666731 else 395198782757282600851181161330326176737))) else (if i < 107 then (if i < 105 then (if i < 104 then 5429790359133308476024815797 else 77568825454370543522077468749398632900051107731) else (if i < 106 then 329148360970613319275667259736603947717 else 41699577394271731410039056350524851)) else (if i < 109 then (if i < 108 then 150651411244006728074700120621598602155123571275037977354759 else 211417394348807292904026527837530533559) else (if i < 110 then 8060221682197830199157358775725249652690916321 else 283990951200152117482729606447302806395951)))) else (if i < 119 then (if i < 115 then (if i < 113 then (if i < 112 then 1524831275658812423813728968679727563 else 55455346019250785273396732899792149649) else (if i < 114 then 292886260952503149910713075553063074661 else 3193878245798417883932733519793549807963731995)) else (if i < 117 then (if i < 116 then 51777002316996374683400035 else 1014712877562439079717614107345772849) else (if i < 118 then 1159727065778241900073610451030434216746068402527471 else 436925156889213254971180124635980597279652664485))) else (if i < 123 then (if i < 121 then (if i < 120 then 178575200831462617807576042139265410754972318799 else 77112496155921355267515797651903731623592841012646565) else (if i < 122 then 7783586533948233087049820189443 else 824860238492441115502981)) else (if i < 125 then (if i < 124 then 400948190206644259041470894042919457 else 5048625955116637097749561141) else (if i < 126 then 218858741691781104585337629814091664586107198509 else 519948196962287354593092533))))))) else (if i < 190 then (if i < 158 then (if i < 142 then (if i < 134 then (if i < 130 then (if i < 128 then 7716366691438997287887226520131 else (if i < 129 then 10983303188597848542619565 else 92589364223775620193390637289)) else (if i < 132 then (if i < 131 then 99163870875018062798232105282155072506298341 else 6967242399757043119) else (if i < 133 then 6632266610664134193911642051374168718266697 else 7129532218898300760355304999491027))) else (if i < 138 then (if i < 136 then (if i < 135 then 66558710398137495696963542681237340243401156980926671537 else 130871629725452628795766062312964859339) else (if i < 137 then 2766325480417919922954734102429318222849 else 827342065836445094740560829)) else (if i < 140 then (if i < 139 then 117220503974075256213692324306691137209070249 else 43258928231996631107350731643999) else (if i < 141 then 599130362792727977643993803 else 55532428746640239994714426652250271828376809)))) else (if i < 150 then (if i < 146 then (if i < 144 then (if i < 143 then 25051948871219636790601877207622258533 else 192887719002017111672919763) else (if i < 145 then 4951597873140974859966257361550518992531833 else 244013385891796736948161081503588097976494568285)) else (if i < 148 then (if i < 147 then 514419261333201708929 else 452430028473654775157620168216449040506821) else (if i < 149 then 13729486418795893106145932280557568595605503 else 6455199046646761702774184497))) else (if i < 154 then (if i < 152 then (if i < 151 then 3390736368524292706197554343634885536559164909645527 else 28400832948912553178748148501539234979) else (if i < 153 then 1701577793559722368890487506681683 else 6726808018170274117253967228076783)) else (if i < 156 then (if i < 155 then 840100281096179 else 1069886822587556778766956776092550448222582696251849) else (if i < 157 then 345044077285414333062007961480968965181099 else 2761999249213568713))))) else (if i < 174 then (if i < 166 then (if i < 162 then (if i < 160 then (if i < 159 then 4939843885382403453958611593890074246186694407587 else 79519163796379064801795189681) else (if i < 161 then 7752231245641452921725726218511620528085147457968112907 else 632608581213400764503684347114778714646237109874077)) else (if i < 164 then (if i < 163 then 170883993969312399858846641165902314403 else 92743693232175838554947166618655999) else (if i < 165 then 1641039396680547294443 else 1820583931569467711773035193589))) else (if i < 170 then (if i < 168 then (if i < 167 then 9784054820917463670452189851837 else 1708813502493411738910910036729) else (if i < 169 then 149371956791475950109491868945620918998586659 else 16989173614361975371447164851)) else (if i < 172 then (if i < 171 then 22615258228970877947996818575453489196444688180511271 else 67382222783082040068458398904039) else (if i < 173 then 64300020570779686875147989287024950578821 else 998041786466737548326497831)))) else (if i < 182 then (if i < 178 then (if i < 176 then (if i < 175 then 604345857084169367877653 else 31013157344451907580258065526761) else (if i < 177 then 2044111977144552618181993069969499 else 2117807764964770958700249719943257)) else (if i < 180 then (if i < 179 then 117972022941123958195656180341155641564835 else 9844230062466816975509618010640619544698722067) else (if i < 181 then 245072175393896867041284206191 else 28851726378008158624636116995689271855671))) else (if i < 186 then (if i < 184 then (if i < 183 then 10982117167539297614404247381002661 else 6127770923129297560159535784087082411235945161) else (if i < 185 then 3213954132622524265389133421185163 else 6204183703218932910130448662136407)) else (if i < 188 then (if i < 187 then 11484058315297684891039885723757 else 4112187103975939452808333) else (if i < 189 then 40047562373220792155086233257183302672361 else 3186376554697308626385808135265834758980893)))))) else (if i < 222 then (if i < 206 then (if i < 198 then (if i < 194 then (if i < 192 then (if i < 191 then 132834576227295018444751333793232129263 else 31772082740894143296421354636591) else (if i < 193 then 637807761139234196907382928934757 else 9156893533682053320299335573)) else (if i < 196 then (if i < 195 then 305376210764563748993372671 else 172192263073276265857478557550624473) else (if i < 197 then 3894848696493663076648611331 else 1177982237959915439810921323))) else (if i < 202 then (if i < 200 then (if i < 199 then 5628675302254198473360730607063496199 else 279447366077423946798088201) else (if i < 201 then 726282292639412292603099447487081 else 4246986890402990508077)) else (if i < 204 then (if i < 203 then 59520172794937627378417747379 else 748994850651617471394796062879395368162015661) else (if i < 205 then 1267760645725343149074979 else 40295978594983836717883682542767338287051210165)))) else (if i < 214 then (if i < 210 then (if i < 208 then (if i < 207 then 39615835250043761993261671 else 5218623718380303511637) else (if i < 209 then 721667115235404700579460009098406359 else 31317466742254451415966801217504171771045742273464397)) else (if i < 212 then (if i < 211 then 22526063242157717580067931 else 2454669777386171712193035983) else (if i < 213 then 21148440187878176864169989551448906451463904017789429619 else 335947146184418731300212877))) else (if i < 218 then (if i < 216 then (if i < 215 then 136111000017740626801929431500068766418221675207779832529 else 185065301468249761242296872720663596767) else (if i < 217 then 2278080917994688377788127768844328218932318986707 else 130010565502269808130486210049093052994939)) else (if i < 220 then (if i < 219 then 636008815111253581 else 30352906724725160920058558367941881872094846175057629591) else (if i < 221 then 392453642978065124836935226012173383159477 else 42570920980305681119479))))) else (if i < 238 then (if i < 230 then (if i < 226 then (if i < 224 then (if i < 223 then 129614263826564096090862539 else 4044553994418033344328506772401246758489) else (if i < 225 then 281778184064758664611115804304340837573597 else 86061367110290977854011117266432368533)) else (if i < 228 then (if i < 227 then 1849533661198815043393169666907725511937 else 17653106364620848088296495701707546401) else (if i < 229 then 1131551789191802924698763504036872700294362744061945260774607 else 44372140521014834682500671824503))) else (if i < 234 then (if i < 232 then (if i < 231 then 2854378104082683247009468079906239618583333 else 9566534527542746377105060085780876069) else (if i < 233 then 14460260166404184775602415404198705634627 else 325925330456128963)) else (if i < 236 then (if i < 235 then 50650911988612259 else 427398199340730119878518378491744485) else (if i < 237 then 21764481876619443216953245276089001 else 373432612582408470126845480222875680717554527180682507)))) else (if i < 246 then (if i < 242 then (if i < 240 then (if i < 239 then 98383918240077352302396298354534749983 else 8912038728428145226902283278194297506075284216728698073) else (if i < 241 then 332658872858955704331492099590459 else 177120404599858358901402800758841406089637941)) else (if i < 244 then (if i < 243 then 3597832205351331942122929400165 else 165585817054523071355554982977) else (if i < 245 then 467598889325962121939084001151 else 6188213025469381715922504193549860037684066775366063770829077569259))) else (if i < 250 then (if i < 248 then (if i < 247 then 11503887541521642487447622239018551584813 else 5076682602757194716599590304117762617385387) else (if i < 249 then 3608129809203794331364536770683278686197985644957799904756677 else 32946777914242007725036882333263437609)) else (if i < 252 then (if i < 251 then 111837624636789138790218814814029 else 2266592372083114371488680787811820426144742200986723776461) else (if i < 253 then 86333189060590421254903096546432889331047569 else 296929148942084212511845051322521)))))))) else (if i < 381 then (if i < 317 then (if i < 285 then (if i < 269 then (if i < 261 then (if i < 257 then (if i < 255 then 2793147977676482813714145397 else (if i < 256 then 276584061685432065424816275198635215571 else 149966599251053568654799024618013364969977857699134381745)) else (if i < 259 then (if i < 258 then 606677557131935 else 108882512395295794059876649690969221011) else (if i < 260 then 37416775194631 else 143861111876221094571265507))) else (if i < 265 then (if i < 263 then (if i < 262 then 104346149324089297049640121583025665 else 39213520212089424195961) else (if i < 264 then 6214587230609029890024455517121 else 140452246834755898177698300282613404457915812689)) else (if i < 267 then (if i < 266 then 618447684491034236382220869790441983027834632255 else 5850779427419524985835357251347938844868823893837) else (if i < 268 then 531738214213493258043459851 else 3666187353363875993)))) else (if i < 277 then (if i < 273 then (if i < 271 then (if i < 270 then 8358654419713234894343967553964931966580824218189 else 26799057672587711913305915352427063499) else (if i < 272 then 734916870503858448001959302037659104289 else 35142503310138729754465179302702676347)) else (if i < 275 then (if i < 274 then 163079467273393636560517009567370193814790921076039491 else 1788024763083292855194088052729) else (if i < 276 then 78486404142241539234084220626178999423327 else 53467317633890323319193999823))) else (if i < 281 then (if i < 279 then (if i < 278 then 3613948360684004145143692244485539490264104095 else 75202172841446491226270156660455263746851042353825849799) else (if i < 280 then 3031107626229916837 else 143946730414160203433788835143781226706416901)) else (if i < 283 then (if i < 282 then 3742302072861973374385880893813585043 else 42511664978074612467402411726661743023) else (if i < 284 then 2235730670524715788708614526888998537307111666854647 else 128642156748125811391214886841490258594765108147339788313279))))) else (if i < 301 then (if i < 293 then (if i < 289 then (if i < 287 then (if i < 286 then 11015948263812515609248381654057 else 20010612355595420055304543) else (if i < 288 then 1178985737823992349888709 else 9966860668130811490177955)) else (if i < 291 then (if i < 290 then 2010989426580086595738520285251553 else 774787612671374559375216349) else (if i < 292 then 12118563811252795627658819969872541 else 177440519700392552315813))) else (if i < 297 then (if i < 295 then (if i < 294 then 168783023845930734775467245050849592020292725362974057 else 167829953086325667048177656641) else (if i < 296 then 10454501392350274957657841147137197177205 else 29526698812573433179662059920915)) else (if i < 299 then (if i < 298 then 93735215050053676671895780271695242961976419 else 10058919278700372438335322424839824492141164786399393) else (if i < 300 then 2458963777659830068794593623727 else 65506648460662937471022480937)))) else (if i < 309 then (if i < 305 then (if i < 303 then (if i < 302 then 238771196780552126463083664391637841865247796715151503 else 21919584697855193069990593099675894838768905) else (if i < 304 then 20396930695528151 else 32624897595883802917027304693)) else (if i < 307 then (if i < 306 then 221651651705428240068023545282955268986542363 else 9325994622024059251363532145761680254700474704109) else (if i < 308 then 33610877397471283154626376372293057061 else 388187545003154492821266774035436463))) else (if i < 313 then (if i < 311 then (if i < 310 then 2149340885563069472554581328095997710309647101 else 1913166480858537884534522818868811393473) else (if i < 312 then 30522353609914870477579955006947 else 313792243570779807869864769148124729)) else (if i < 315 then (if i < 314 then 22929708077707621071851639184420671576351836656407699 else 2779480112023908000941288630017) else (if i < 316 then 1674001604502819416605085197802321810929397263 else 50923150297336958385929050841931802575160735799465)))))) else (if i < 349 then (if i < 333 then (if i < 325 then (if i < 321 then (if i < 319 then (if i < 318 then 11281107217507837 else 268338658484205369525298643360210749373129) else (if i < 320 then 3260218560012130500915241 else 5002034884330693940681)) else (if i < 323 then (if i < 322 then 37234535848726318715652696987628488509357483662620203 else 392106915404553949383780281) else (if i < 324 then 17631689301629244737109292707557 else 3571090904677598874043890036715634599))) else (if i < 329 then (if i < 327 then (if i < 326 then 293326291019519406241 else 3698213812750184616519862517830668476381) else (if i < 328 then 890697724648210591669492418188724299 else 16438884098900382732930919964353348410695)) else (if i < 331 then (if i < 330 then 3745525934983244952332076471487615096566180064129 else 49757730198274657534190916581836409) else (if i < 332 then 585622461680160376433016150438343314481889016978530521 else 2347313111330388944900602153505)))) else (if i < 341 then (if i < 337 then (if i < 335 then (if i < 334 then 59228632907011087861744361231 else 10904654999405145134763300409) else (if i < 336 then 12400727697182681903617169003 else 904023034742923417593428923)) else (if i < 339 then (if i < 338 then 192027976043006503835254756365962938404869 else 18922060089337770406324794961) else (if i < 340 then 13192090035640893350215729 else 92615929306062431780631375737886207732519066018757271))) else (if i < 345 then (if i < 343 then (if i < 342 then 184549552104950528914854752893 else 20261493580476349401365463350793037412827) else (if i < 344 then 4554653313042505106952855110446654585250953 else 186507241826748123817616589653594752187297986891)) else (if i < 347 then (if i < 346 then 788738309681326050279553709393503 else 2606003977351041102613427370310580113) else (if i < 348 then 2440491971651930000942652534608437847833 else 420161075809912372235359450260565549541921252839358018407))))) else (if i < 365 then (if i < 357 then (if i < 353 then (if i < 351 then (if i < 350 then 256783583553317873619889632202861 else 15128438048563) else (if i < 352 then 84071980026054951331260846342403991 else 58169780070925992159779624677103633785531420897)) else (if i < 355 then (if i < 354 then 6152452603455224991021267666131656529493251 else 6553445697301577320849041988031735426871663517) else (if i < 356 then 2015693903 else 259271030539895099560019656655327893))) else (if i < 361 then (if i < 359 then (if i < 358 then 3371640485364504599480201119162279 else 8752146335490391179847927337273) else (if i < 360 then 1703615814709896198686656760662970746987577489 else 3028309469841024119)) else (if i < 363 then (if i < 362 then 13807650669054207757696950811999853471 else 190125326713639402291937851496190659) else (if i < 364 then 46344238812696056006743689689383946532051194147 else 12049362121289292899579297395)))) else (if i < 373 then (if i < 369 then (if i < 367 then (if i < 366 then 43604600485922072142864177901963 else 9593610592933976335006321940800170811) else (if i < 368 then 4350001074945089160940109729093 else 734431701673158924704505710971103044658227201)) else (if i < 371 then (if i < 370 then 3533172921809174976234475467795900929 else 2345630427129472636397886128093) else (if i < 372 then 28942340113186720872740602821750229 else 25227189832604291931953730920142290796805110269581729))) else (if i < 377 then (if i < 375 then (if i < 374 then 14019725673963538611937700316319873 else 78389461612297709381437925556910577779) else (if i < 376 then 1089299587794941144245814519 else 217448498049978818275804070625220609)) else (if i < 379 then (if i < 378 then 14402194155252391581999737376852595319 else 64327102918651459646849605924458683027) else (if i < 380 then 15327733805246172115317797857987094112888484206401 else 6565893132280910664806147945))))))) else (if i < 445 then (if i < 413 then (if i < 397 then (if i < 389 then (if i < 385 then (if i < 383 then (if i < 382 then 531703886761796735939853573939737 else 30930402319711831702296054136736553116272689242429) else (if i < 384 then 15852036103684523973149519 else 206869637783923910765407435429765633895246845)) else (if i < 387 then (if i < 386 then 22007645348306907127335431671 else 294533445279729552476342294333331433) else (if i < 388 then 1301214013648379250524627 else 49842766946313742249714807))) else (if i < 393 then (if i < 391 then (if i < 390 then 6163982313401088590012087 else 321565271887734789264511190380721) else (if i < 392 then 1818051710911559606561652281 else 42316069954518832395625244976762559865)) else (if i < 395 then (if i < 394 then 11417290806999332587775921323327817 else 3515024745385220886731111) else (if i < 396 then 10152122919403253396282148368967714840447217560805512995971 else 5025000182677914629843322995949271)))) else (if i < 405 then (if i < 401 then (if i < 399 then (if i < 398 then 1809852991198431337293187432453 else 950734945888838891767483668722740571537965) else (if i < 400 then 7405868241449072357956155142804658203 else 33628937999309319069285754274610299)) else (if i < 403 then (if i < 402 then 29395001926634052262467661575547073 else 1667769718374713002441945678140109) else (if i < 404 then 57863916643287091322308359311624007553662793866754229 else 19065392011636517842355163197603229706139))) else (if i < 409 then (if i < 407 then (if i < 406 then 183635521344329473 else 5022761247399607534319622755677837052420439853249487) else (if i < 408 then 492152410480272270506155137517555780673249726453984285623337411 else 4890503893653842140001491254347056735471)) else (if i < 411 then (if i < 410 then 1929657079331936624871451702550076541 else 42468505237813209159807558295941083) else (if i < 412 then 2526940968641149213446402410862950008760976937 else 79753922156779088305594023291408347286949))))) else (if i < 429 then (if i < 421 then (if i < 417 then (if i < 415 then (if i < 414 then 1258618732081968268688755231536743885490779310622796621 else 106464132675183085243726429667) else (if i < 416 then 22145903130740492356730095 else 2797485889090784050329089182369081795)) else (if i < 419 then (if i < 418 then 163219172312263541339292035332583794466936177148631327297 else 4393774474370409498453549418889705) else (if i < 420 then 12420306560867715897456950337349300843 else 3790153907245185034087665723847668683203776451))) else (if i < 425 then (if i < 423 then (if i < 422 then 3561681144461391076706701962812934505780211711443193 else 36861958429909732960652935136921) else (if i < 424 then 2488945891652643350559743484766051 else 18042649988041654631)) else (if i < 427 then (if i < 426 then 438896939745255715729049645382030961 else 24171289618522204905453880361) else (if i < 428 then 20156100921988034103849515519141053346995129759 else 3915194237250105470462130945617)))) else (if i < 437 then (if i < 433 then (if i < 431 then (if i < 430 then 76122100343784276290203 else 1672671289020713) else (if i < 432 then 13742887304841590848045901 else 1237204503581908736761146004542053)) else (if i < 435 then (if i < 434 then 32055867512894803177157044147352989709 else 403593733416223665653791196873607093643) else (if i < 436 then 39609005147863382748349913475487 else 3334334812017689339634397514376172311391))) else (if i < 441 then (if i < 439 then (if i < 438 then 629546896263997351 else 1227544315351277381221143033939228433816984513009523) else (if i < 440 then 2678137399301871574099680754332992641 else 128372317988720011162999034779)) else (if i < 443 then (if i < 442 then 83545891429102043213201687399581605482336411566889 else 726153466352517848059841899427) else (if i < 444 then 217067395361847021864299 else 821749963686603413001480606295849)))))) else (if i < 477 then (if i < 461 then (if i < 453 then (if i < 449 then (if i < 447 then (if i < 446 then 11830088379800588256046026558123545 else 124771249841122370834558439335168991634271) else (if i < 448 then 531793978362563127254461323704486614319 else 22640602369770909108114065321658274225849)) else (if i < 451 then (if i < 450 then 7212910800796863898019068629258847061 else 154787321579860073300398401091993608707769602103530227) else (if i < 452 then 631333669046672724892714295058806169740759 else 240261932641493256595844887587254872686940823793563))) else (if i < 457 then (if i < 455 then (if i < 454 then 367146837023178001723775598869799729111649720249940047 else 34448611637246510533899814130815536636875157100862920912901) else (if i < 456 then 3064701727587863523091027053711451 else 88078509623823467077520795432355013)) else (if i < 459 then (if i < 458 then 15940600512057543766604346511583 else 17188246997342509739881150815574066407723407946933176901907) else (if i < 460 then 59249310775472104554764455123022973373154540051359350517 else 445196582316584070524883749099599)))) else (if i < 469 then (if i < 465 then (if i < 463 then (if i < 462 then 37962651334887938341791008353 else 2671742924951788341951624608001130098712711283) else (if i < 464 then 59413489483356220981874242854321508546457 else 362405943814667346954642518665527063611)) else (if i < 467 then (if i < 466 then 10188683308253909557554984575333509 else 6726222446708131868770701439402260621539417) else (if i < 468 then 2823618591341501527497684528176352179113 else 1815044397454294054561383751))) else (if i < 473 then (if i < 471 then (if i < 470 then 3686491893835563020481143227842837312595857720057939905155 else 49615199644525136400720701710409) else (if i < 472 then 1235838913062149137589554035148843619686957176269 else 1777743694474650431654416913)) else (if i < 475 then (if i < 474 then 14328716730737503 else 68188905486371471) else (if i < 476 then 445976222252437136552888814115 else 51044582003518001054468157907174369621))))) else (if i < 493 then (if i < 485 then (if i < 481 then (if i < 479 then (if i < 478 then 28369648612284965528098434278923 else 110396227436855760167145891173995195509338287565433759303371) else (if i < 480 then 3930669708802193101588199350793039031253 else 45272552033004784626234435621879329864897)) else (if i < 483 then (if i < 482 then 6570686256140001301330783243222331535900240749 else 55957194647471951661063732477171223) else (if i < 484 then 7232146611818531361271280959723 else 29652649870723216067678345773765859435479))) else (if i < 489 then (if i < 487 then (if i < 486 then 1256758525492095805487272823586287513 else 70503935092764672212587681474919731023479071) else (if i < 488 then 3276571463187010760979384641 else 133772068640961639759363166523243647)) else (if i < 491 then (if i < 490 then 642413240554037438154600977543049587205285207817 else 97870341934585062229623265607229270742050627034214872171469) else (if i < 492 then 2427190787588697475917497662650177893019749 else 25846935203894389446416469474188115733)))) else (if i < 501 then (if i < 497 then (if i < 495 then (if i < 494 then 32408706062702272298660660529216862215255760346627758940866956609817 else 302124943180269950108295010828185911099641697998822016967043) else (if i < 496 then 905625354697213756366104235938265185881816831 else 558726527513735109303239837839296765721628797)) else (if i < 499 then (if i < 498 then 17400017410098220584468072800090881371106781269 else 244460344061626146452123428951) else (if i < 500 then 6567846805229981746472109557036806748196243321811000091117 else 14924391095799849996339534249095697361561))) else (if i < 505 then (if i < 503 then (if i < 502 then 7670722841520439221879272513949872897737 else 23372054546695519438363864979575246643079601) else (if i < 504 then 905905051372597917735116890057909519 else 41245918040320411789815769604820211294955893)) else (if i < 507 then (if i < 506 then 667341358409653506433309435103591880985028275039 else 129016480367209367489844930069665282990419065473775526591755071755) else (if i < 508 then 26673754040987383812077476543932532447 else 1)))))))))

def witness (p : Nat) : Nat :=
  if p = 14659 then 107 else if p = 48613 then 173 else if p = 54463 then 107 else if p = 100423 then 233 else if p = 3908383 then 1117 else if p = 4253911 then 853 else if p = 270008113 then 11399 else 0
def poolReject (p : Nat) : Bool :=
  let g := Nat.gcd p (pool p)
  decide (1 < g ∧ g < p)
theorem poolReject_sound {p : ℕ} (h : poolReject p = true) : ¬p.Prime := by
  intro hp
  have hb := of_decide_eq_true h
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (pool p))
  change 1 < p.gcd (pool p) ∧ _ at hb
  omega
def preReject (p : Nat) : Bool :=
  smallFactorReject p || poolReject p || divisorReject p 3 || divisorReject p (witness p)
theorem preReject_sound {p : Nat} (h : preReject p = true) : ¬p.Prime := by
  simp only [preReject,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact smallFactorReject_sound h
  · exact poolReject_sound h
  · exact divisorReject_sound h
  · exact divisorReject_sound h

def autoReject (fuel p : Nat) : Bool :=
  preReject p || (trialReject p || fermatBases.any (fermatReject fuel p))
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  simp only [autoReject, Bool.or_eq_true] at h
  rcases h with h | (h | h)
  · exact preReject_sound h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
structure Witness where
  p : Nat
  fermat : Bool
  a : Nat
  deriving DecidableEq, Repr
def witnessOK (fuel p : Nat) (w : Witness) : Bool :=
  (p == w.p) && (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a)
theorem witnessOK_sound {fuel p : Nat} {w : Witness} (h : witnessOK fuel p w = true) :
    ¬ p.Prime := by
  unfold witnessOK at h
  have hr := ((Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h).2
  change (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a) = true at hr
  split at hr
  · exact fermatReject_sound hr
  · exact divisorReject_sound hr
def lookupReject (fuel : Nat) (lookup : Nat → Option Witness) (p : Nat) : Bool :=
  match lookup p with
  | none => false
  | some w => witnessOK fuel p w
theorem lookupReject_sound {fuel p : Nat} {lookup : Nat → Option Witness}
    (h : lookupReject fuel lookup p = true) : ¬ p.Prime := by
  unfold lookupReject at h
  cases he : lookup p with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    exact witnessOK_sound h
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
end FiveEvent
namespace FiveLarge
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.lower.d < cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.upper.d < cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    FiveEvent.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (FiveEvent.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  FiveEvent.boundedCandidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 5^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
    (FiveEvent.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 7 ≤ q ∧ (q ≤ s.last ∨ q ∈ cfg.fixed)
  future_prime : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 5^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL,decide_eq_true_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU,decide_eq_true_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num <;> ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 5 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 5 :=
      Finset.sum_le_sum (fun p hp => Nat.prime_five.factorization_pos_of_dvd (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 5 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt => by
    rcases (h.slots_prime p (List.mem_toFinset.mp hp)).2.2 with hm | hm
    · exact (not_lt_of_ge (hm.trans hx)) (hTx p hpt)
    · exact h.excluded p hpt hm)
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({5} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 7 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 5 ∣ p+1)
  let RM := R.filter (fun p => ¬ 5 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 5 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 5 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 5^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_five.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 5 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 5) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 5^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 5^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 5
    · subst q
      have hbound : (p+1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 5^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 7 ≤ c ∧ (c ≤ s.last ∨ c ∈ cfg.fixed) :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 5 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 5 ∉ e.consumed := fun hc => by have := (hcons 5 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 5 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      rcases (h.slots_prime e.p ho).2.2 with hle | hm
      · omega
      · exact h.excluded e.p hp hm
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 7 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,hle.imp_left (by intro hl; change c ≤ e.p; omega)⟩
    · exact ⟨hpp.1,hpp.2.1,Or.inl le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 5^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_five.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 5) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      FiveEvent.bounded_candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      FiveEvent.cover_prime hcand hraw hppPrime hskip
        (fun q hq => FiveEvent.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
def checkWindow (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
    reject (es.map Edge.p) && es.all (shape s)

/-- A branch whose upper cutoff comes from a separately verified estimate. -/
theorem branch_window (reject : Nat → Bool) (reject_sound : ∀ p, reject p = true → ¬ p.Prime) (cfg : Cfg) (s : St) (lo hi : ℕ) (es : List Edge)
    (hck : checkWindow reject cfg s lo hi es = true)
    (noTail : ∀ T : Finset ℕ, Valid cfg s T → (∀ p ∈ T, hi < p) → False)
    (hclosed : ∀ e ∈ es, ¬ Viable cfg (next s e)) : ¬ Viable cfg s := by
  classical
  intro hv
  obtain ⟨T,h⟩ := hv
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
  rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hcand,hshape⟩
  have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
  have hT : T.Nonempty := by
    by_contra hne
    have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hWL := h.weight_lo
    rw [hzero, Finset.prod_empty, mul_one] at hWL
    exact (not_lt_of_ge hWL) hwlt
  let p := T.min' hT
  have hp : p ∈ T := Finset.min'_mem T hT
  have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
  obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
  have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
  have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
    rw [← Finset.mul_prod_erase T AW hp]
    apply mul_le_mul_of_nonneg_left _ hwpos.le
    have hh := weight_prod_ge (T.erase p)
    nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
  have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
  have hplo : lo < p := by
    rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
    · have he' : lo = s.last := by simpa using he
      omega
    · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
        intro hh
        simp [hh] at he
      have hlo0 : 0 < lo := by omega
      have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
        Nat.mul_pos h.weight_pos.2 hlo0
      have hge : cfg.upper.val ≤ s.w.val * AW lo := by
        by_contra! hlt
        apply hnlt
        apply (ltU_iff (cfg := cfg) hloDen).mpr
        rw [val_mul,val_a hlo0]
        exact hlt
      by_contra! hple
      have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
      exact (not_lt_of_ge (hge.trans hl)) hltU
  have hphi : p ≤ hi := by
    by_contra! hlt
    exact noTail T h (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
  have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
  have hraw : p ∈ cand cfg s lo hi :=
    FiveEvent.bounded_candidate_of_prime_dvd h.slots_nodup
      (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
      hppPrime hpp5 hplo hphi hdiv
  have hdpos : 0 < (s.w.mul (aWeight p)).d :=
    Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
  have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
    apply (ltU_iff (cfg := cfg) hdpos).mpr
    rw [val_mul,val_a (by omega)]
    exact hltU
  have hskip : skip cfg s p = false := by
    simp [skip,h.excluded p hp,hpass]
  have hpcand : p ∈ es.map Edge.p :=
    FiveEvent.cover_prime hcand hraw hppPrime hskip
      reject_sound
  obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
  have hp' : e.p ∈ T := by rw [hep]; exact hp
  have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
  exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end FiveLarge
namespace FivePreorder
open FiveLarge
def Closed (V : St → Prop) (ss : List St) : Prop :=
  ∀ s ∈ ss, ¬ V s
theorem closed_nil (V : St → Prop) : Closed V [] := by
  intro s hs
  simp at hs
theorem closed_cons {V : St → Prop} {s : St} {ss : List St}
    (h : ¬ V s) (hs : Closed V ss) : Closed V (s::ss) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · subst q
    exact h
  · exact hs q he
inductive Step where
  | ref
  | node (lo hi : Nat) (es : List Edge)
def check (cfg : Cfg) : List Step → List St → List St → Bool
  | [], refs, goals => decide (refs=[] ∧ goals=[])
  | _::_, _, [] => false
  | .ref::_, [], _::_ => false
  | .ref::rest, r::rs, s::ss =>
    if s=r then check cfg rest rs ss else false
  | .node lo hi es::rest, refs, s::ss =>
    checkBranch cfg s lo hi es &&
      check cfg rest refs (es.map (next s) ++ ss)
theorem check_sound {cfg : Cfg} {V : St → Prop} (r : Rules cfg V)
    (steps : List Step) (refs goals : List St)
    (h : check cfg steps refs goals = true)
    (hr : Closed V refs) : Closed V goals := by
  induction steps generalizing refs goals with
  | nil =>
    have he : refs=[] ∧ goals=[] := decide_eq_true_eq.mp h
    rw [he.2]
    exact closed_nil _
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | ref =>
        cases refs with
        | nil => simp [check] at h
        | cons t ts =>
          by_cases he : s=t
          · have hrest : check cfg rest ts ss = true := by
              simpa [check,he] using h
            have ht : ¬ V t := hr t (by simp)
            have hts : Closed V ts := fun q hq => hr q (List.mem_cons_of_mem _ hq)
            exact closed_cons (he.symm ▸ ht) (ih ts ss hrest hts)
          · simp [check,he] at h
      | node lo hi es =>
        have hboth : (checkBranch cfg s lo hi es &&
            check cfg rest refs (es.map (next s) ++ ss)) = true := h
        obtain ⟨hb,hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hboth
        have hall := ih refs (es.map (next s) ++ ss) hrest hr
        have hchildren : ∀ e ∈ es, ¬ V (next s e) := by
          intro e he
          exact hall (next s e) (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)))
        have htail : Closed V ss := fun q hq =>
          hall q (List.mem_append.mpr (Or.inr hq))
        exact closed_cons (r.branch s lo hi es hb hchildren) htail
theorem close_chunk (cfg : Cfg) (root : St) (steps : List Step) (refs : List St)
    (h : check cfg steps refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬ Viable cfg root :=
  check_sound (rulesViable cfg) steps refs [root] h hr root (by simp)
end FivePreorder
namespace FiveLarge
def fiveCfg (fixed : List Nat) : Cfg :=
  ⟨⟨62499999999999999999999999687,31300000000000000000000000000⟩, ⟨625,313⟩,60,fixed,by decide,by decide⟩
def fiveRoot (fixed slots : List Nat) (b : Nat) : St :=
  ⟨3,slots,b,⟨(fixed.map (·+1)).prod,fixed.prod⟩⟩
end FiveLarge

/- Compact certificates record only interval choices. Actual candidates and their
integer factors are reconstructed by the checker. -/
namespace FivePriceKernel
open FiveLarge FivePreorder

def valBound (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1 + valBound p k (n/p) else 0

def edgeOf (s : St) (p : Nat) : Edge :=
  ⟨p,valBound 2 60 (p+1), valBound 5 s.b (p+1), s.slots.filter (fun r => (p+1)%r==0)⟩

def put (n : Nat) : List Nat → List Nat
  | [] => [n]
  | a::as => if n≤a then n::a::as else a::put n as

private theorem mem_put {p : Nat} (n : Nat) (l : List Nat) : p ∈ put n l ↔ p = n ∨ p ∈ l := by
  induction l with
  | nil => simp [put]
  | cons a l ih =>
    by_cases h : n ≤ a
    · simp [put,h]
    · simp only [put,h,if_false,List.mem_cons,ih]
      tauto

def sorted : List Nat → List Nat
  | [] => []
  | a::as => put a (sorted as)

private theorem mem_sorted {p : Nat} (l : List Nat) : p ∈ sorted l ↔ p ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sorted,mem_put,ih]

def edges (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) : List Edge :=
  (sorted ((cand cfg s lo hi).filter (fun p => !(skip cfg s p || reject p)))).map (edgeOf s)

private theorem coverage (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) :
    FiveEvent.cover (cand cfg s lo hi) (skip cfg s) reject
      ((edges reject cfg s lo hi).map Edge.p) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases a : skip cfg s p = true
  · simp [a]
  by_cases b : reject p = true
  · simp [b]
  have he : edgeOf s p ∈ edges reject cfg s lo hi := by
    apply List.mem_map.mpr
    exact ⟨p,(mem_sorted _).mpr (List.mem_filter.mpr ⟨hp,by simp [a,b]⟩),rfl⟩
  have hm : p ∈ (edges reject cfg s lo hi).map Edge.p := List.mem_map.mpr ⟨_,he,rfl⟩
  simp only [Bool.or_eq_true,List.contains_iff_mem]
  exact Or.inl (Or.inl hm)

def low (cfg : Cfg) (s : St) : Nat :=
  max s.last (s.w.n*cfg.upper.d / (cfg.upper.n*s.w.d-s.w.n*cfg.upper.d))

def bisect : Nat → Nat → Nat → Nat → Nat
  | 0, _, hi, _ => hi
  | k+1, lo, hi, b =>
    let m := (lo+hi)/2
    if b%2=0 then bisect k lo m (b/2) else bisect k m hi (b/2)

def high (lo hint : Nat) : Nat :=
  if hint=0 then lo else
    bisect 4 lo (lo*2^((hint-1)/16+1)) ((hint-1)%16)

def boundsOK (cfg : Cfg) (s : St) (lo hi : Nat) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo))))

variable (decode : Nat → Nat × Nat) (reject : Nat → Bool) (mass : Cfg → St → Nat → Bool)

def check (decode : Nat → Nat × Nat) (reject : Nat → Bool) (mass : Cfg → St → Nat → Bool) (cfg : Cfg) : Nat → Nat → List St → List St → Bool
  | 0, _, refs, goals => decide (refs=[] ∧ goals=[])
  | _+1, _, _, [] => false
  | k+1, data, refs, s::ss =>
    let (hint,tail) := decode data
    if hint=10000 then
      match refs with
      | [] => false
      | r::rs => if r=s then check decode reject mass cfg k tail rs ss else false
    else
      let lo := low cfg s
      let hi := high lo hint
      let es := edges reject cfg s lo hi
      boundsOK cfg s lo hi && mass cfg s hi && es.all (shape s) && check decode reject mass cfg k tail refs (es.map (next s) ++ ss)

theorem sound (reject_sound : ∀ p, reject p = true → ¬p.Prime)
    (mass_sound : ∀ cfg s hi, mass cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False) (cfg : Cfg) (fuel data : Nat) (refs goals : List St)
    (h : check decode reject mass cfg fuel data refs goals = true) (hr : Closed (Viable cfg) refs) :
    Closed (Viable cfg) goals := by
  induction fuel generalizing data refs goals with
  | zero =>
    obtain ⟨_,hg⟩ := of_decide_eq_true h
    rw [hg]
    exact closed_nil _
  | succ k ih =>
    cases goals with
    | nil => exact closed_nil _
    | cons s ss =>
      obtain ⟨hint,tail,hdec⟩ : ∃ a b, decode data = (a,b) := ⟨_,_,rfl⟩
      by_cases href : hint=10000
      · cases refs with
        | nil => simp [check,hdec,href] at h
        | cons r rs =>
          by_cases eqrs : r=s
          · have hh := ih tail rs ss (by simpa [check,hdec,href,eqrs] using h)
              (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            exact closed_cons (eqrs ▸ hr r (by simp)) hh
          · simp [check,hdec,href,eqrs] at h
      · let lo := low cfg s
        let hi := high lo hint
        let es := edges reject cfg s lo hi
        have hb : (boundsOK cfg s lo hi && mass cfg s hi && es.all (shape s) &&
            check decode reject mass cfg k tail refs (es.map (next s) ++ ss)) = true := by
          simpa [check,hdec,href,lo,hi,es] using h
        obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp hb
        obtain ⟨rangeMass,shapes⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨bounds,hmass⟩ := Bool.and_eq_true_iff.mp rangeMass
        have hs := ih tail refs _ rest hr
        apply closed_cons
        · apply branch_window reject reject_sound cfg s lo hi es
          · unfold checkWindow
            change (boundsOK cfg s lo hi && _ && _) = true
            simp [bounds,show FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
              reject (es.map Edge.p) = true from coverage reject cfg s lo hi,shapes]
          · exact mass_sound cfg s hi hmass
          · intro e he
            exact hs _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,he,rfl⟩)))
        · exact fun q hq => hs q (List.mem_append.mpr (Or.inr hq))
theorem close (reject_sound : ∀ p, reject p = true → ¬p.Prime)
    (mass_sound : ∀ cfg s hi, mass cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False) (cfg : Cfg) (root : St) (fuel data : Nat) (refs : List St)
    (h : check decode reject mass cfg fuel data refs [root] = true) (hr : Closed (Viable cfg) refs) :
    ¬ Viable cfg root := sound decode reject mass reject_sound mass_sound cfg fuel data refs [root] h hr root (by simp)
end FivePriceKernel

-- Reuses @adammcarter's path bound and @MatriX-'s finite candidate, factorization,
-- and Mersenne code from the checker. The deterministic root allocation,
-- arithmetic parent weights, and nonrepeating slot budget are proved below.
/-
An upper bound for the product of proposed parent contributions. A potentially
competing set of parents is bounded by checking one rational price inequality
per parent, using the fact that different parents consume disjoint old primes.
-/
namespace FixedSupplierPrices

theorem price_bound {P C : Finset ℕ} (child : ℕ → Finset ℕ)
    (weight price : ℕ → ℚ) (j : ℕ → ℕ) (five : ℚ) (b : ℕ)
    (hfive : 1 ≤ five) (hpos : ∀ p ∈ P, 0 ≤ weight p)
    (hc : ∀ c ∈ C, 1 ≤ price c) (hsub : ∀ p ∈ P, child p ⊆ C)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (child p) (child q))
    (hbudget : ∑ p ∈ P, j p ≤ b)
    (hp : ∀ p ∈ P, weight p ≤ five^(j p) * ∏ c ∈ child p, price c) :
    ∏ p ∈ P, weight p ≤ five^b * ∏ c ∈ C, price c := by
  have t := Finset.prod_le_prod hpos hp
  rw [Finset.prod_mul_distrib, ← Finset.prod_biUnion hdisj, Finset.prod_pow_eq_pow_sum] at t
  have hb := pow_le_pow_right₀ hfive hbudget
  have hs : P.biUnion child ⊆ C := by
    intro c hm
    obtain ⟨p,hp,hpc⟩ := Finset.mem_biUnion.mp hm
    exact hsub p hp hpc
  have hc' := Finset.prod_le_prod_of_subset_of_one_le hs (fun c hc0 => le_trans zero_le_one (hc c (hs hc0))) (fun c hc0 _ => hc c hc0)
  exact t.trans (mul_le_mul hb hc'
    (Finset.prod_nonneg fun c hc0 => le_trans zero_le_one (hc c (hs hc0))) (by positivity))

open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound two_mul_le B_step one_add_le_B B_anti)

def A (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def IsRoot (T : Finset ℕ) (p : ℕ) : Prop := ∀ c ∈ T, ¬ c ∣ p+1

theorem roots_bound {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) (β : ℕ → ℚ)
    (hA : ∀ p ∈ T, A p ≤ β p)
    (hedge : ∀ p ∈ T, ∀ c ∈ T, c ∣ p+1 → A c * β p ≤ β c) :
    ∃ R ⊆ T, (∀ p ∈ R, IsRoot T p) ∧
      ∏ p ∈ T, A p ≤ ∏ r ∈ R, β r := by
  classical
  let g (p : ℕ) := if h : ∃ c ∈ T, c ∣ p+1 then h.choose else 0
  have spec p (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases hx : ∃ c ∈ T, c ∣ p+1
    · simpa [g,hx] using hx.choose_spec.2
    · have hzero : 0 ∈ T := by simpa [g,hx] using hg
      have := (h.future_prime 0 hzero).2.1
      omega
  have spec' p (hn : g p ∉ T) : IsRoot T p := by
    intro c hc hdiv
    have hx : ∃ z ∈ T, z ∣ p+1 := ⟨c,hc,hdiv⟩
    exact hn (by simpa [g,hx] using hx.choose_spec.1)
  refine ⟨T.filter (fun p => g p ∉ T), Finset.filter_subset _ _,
    fun p hp => spec' p (Finset.mem_filter.mp hp).2,?_⟩
  apply path_bound g β T.card T rfl (fun p hp => (h.future_prime p hp).1.pos)
  · intro p hp hg
    obtain ⟨hgp,hgv,_⟩ := h.future_prime _ hg
    obtain ⟨hpp,hpv,_⟩ := h.future_prime p hp
    have := two_mul_le hgp (by omega) hpp (by omega) (spec p hg)
    omega
  · intro p hp q hq hg he
    obtain ⟨hgp,hgv,_⟩ := h.future_prime _ hg
    exact h.unique_supply p hp q hq (g p) hgp (by omega) (by omega)
      (spec p hg) (he ▸ spec q (he ▸ hg))
  · exact hA
  · exact fun p hp hg => hedge p hp _ hg (spec p hg)

theorem old_children {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {p : ℕ} (hp : p ∈ T) (hr : IsRoot T p) {c : ℕ} (hc : c.Prime)
    (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hd : c ∣ p+1) : c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc5 hd) with h | h
  · exact List.mem_toFinset.mp h
  · exact (hr c h hd).elim

end FixedSupplierPrices

/- Arithmetic weights and root prices for the 625 finite checker. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step B_anti two_mul_le one_add_le_B two_pow_of_no_odd_prime)

theorem future_mod_three {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {p : ℕ} (hp : p ∈ T) : p%3=1 := by
  obtain ⟨hpp,h7,_⟩ := h.future_prime p hp
  have h0 : ¬ 3 ∣ p := fun hh => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hh
    omega
  have h1 : ¬ 3 ∣ p+1 := by
    intro hd
    rcases Finset.mem_union.mp (h.children p hp 3 Nat.prime_three (by decide) (by decide) hd) with hs | ht
    · have := (h.slots_prime 3 (List.mem_toFinset.mp hs)).2.1
      omega
    · have := (h.future_prime 3 ht).2.1
      omega
  omega

def nextLower (reject : ℕ → Bool) (c : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k*c-1
  | d+1, k => if reject (k*c-1) then nextLower reject c d (k+6) else k*c-1

theorem nextLower_ge (reject : ℕ → Bool) (c d k : ℕ) : k*c-1 ≤ nextLower reject c d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [nextLower]
    split
    · exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right c (by omega : k ≤ k+6)) 1).trans (ih (k+6))
    · rfl

theorem nextLower_le {reject : ℕ → Bool} (hsound : ∀ n, reject n = true → ¬ n.Prime)
    {p c : ℕ} (hp : p.Prime) (d k m : ℕ) (hpos : 0 < c) (hk : k ≤ m)
    (hcon : m%6=k%6) (he : m*c = p+1) : nextLower reject c d k ≤ p := by
  induction d generalizing k with
  | zero =>
    have := Nat.mul_le_mul_right c hk
    unfold nextLower
    omega
  | succ d ih =>
    rw [nextLower]
    split
    next h =>
      have hne : k ≠ m := by
        rintro rfl
        have hk' : k*c-1=p := by omega
        exact hsound p (hk' ▸ h) hp
      exact ih (k+6) (by omega) (by omega)
    next =>
      have := Nat.mul_le_mul_right c hk
      omega

def firstParent (reject : ℕ → Bool) (c : ℕ) : ℕ := nextLower reject c 5 2
def gamma (reject : ℕ → Bool) (c : ℕ) : ℚ := A c * B (firstParent reject c)

theorem Apos (p : ℕ) : 0 < A p := by unfold A; positivity
theorem Bone {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p :=
  (show (1:ℚ) ≤ A p from le_add_of_nonneg_right (by positivity)).trans (one_add_le_B hp)

theorem gamma_le_B (reject : ℕ → Bool) {p : ℕ} (hp : 2 ≤ p) : gamma reject p ≤ B p := by
  have hlo : 2*p-1 ≤ firstParent reject p := nextLower_ge _ _ _ _
  exact B_step hp (by omega)

theorem A_le_gamma (reject : ℕ → Bool) {p : ℕ} (hp : 2 ≤ p) : A p ≤ gamma reject p := by
  have hlo : 2*p-1 ≤ firstParent reject p := nextLower_ge _ _ _ _
  have hh := Bone (by omega : 2 ≤ firstParent reject p)
  exact le_mul_of_one_le_right (Apos p).le hh

theorem gamma_edge {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {reject : ℕ → Bool} (hr : ∀ n, reject n = true → ¬ n.Prime)
    {p c : ℕ} (hp : p ∈ T) (hc : c ∈ T) (hd : c ∣ p+1) :
    A c * gamma reject p ≤ gamma reject c := by
  obtain ⟨hpp,h7,_⟩ := h.future_prime p hp
  obtain ⟨hcp,h7c,_⟩ := h.future_prime c hc
  have hpm := future_mod_three h hp
  have hcm := future_mod_three h hc
  have hoddp := hpp.eq_two_or_odd.resolve_left (by omega)
  have hodd := hcp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m,hm⟩ := hd
  have hm2 := congrArg (fun z : ℕ => z%2) hm
  have hm3 := congrArg (fun z : ℕ => z%3) hm
  change (p+1)%2=(c*m)%2 at hm2
  change (p+1)%3=(c*m)%3 at hm3
  rw [Nat.mul_mod,hodd] at hm2
  rw [Nat.mul_mod,hcm] at hm3
  simp only [one_mul,Nat.mod_mod] at hm2 hm3
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  rw [Nat.add_mod,hoddp] at hm2
  rw [Nat.add_mod,hpm] at hm3
  norm_num at hm2 hm3
  have z2 := Nat.mod_mod_of_dvd m (by decide : 2 ∣ 6)
  have z3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 6)
  have zm := Nat.mod_lt m (by decide : 0 < 6)
  have hm' : 2 ≤ m ∧ m%6=2%6 := by
    interval_cases z : m%6 <;> norm_num [z] at z2 z3 ⊢ <;> omega
  have hl := nextLower_le (c:=c) hr hpp 5 2 m (by omega) hm'.1 hm'.2 (by simpa [Nat.mul_comm] using hm.symm)
  have hb := gamma_le_B reject (by omega : 2 ≤ p)
  have hc2 : 2*c-1 ≤ firstParent reject c := nextLower_ge _ _ _ _
  exact mul_le_mul_of_nonneg_left (hb.trans (B_anti (by omega : 2 ≤ firstParent reject c) hl)) (Apos c).le

def oldKids (s : St) (p : ℕ) := s.slots.toFinset.filter (fun c => c ∣ p+1)

private theorem budgetSum {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega

theorem priced_roots {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {β price : ℕ → ℚ} {five rm : ℚ}
    (hA : ∀ p ∈ T, A p ≤ β p)
    (hedge : ∀ p ∈ T, ∀ c ∈ T, c ∣ p+1 → A c * β p ≤ β c)
    (hprice : ∀ c ∈ s.slots.toFinset, 1 ≤ price c) (hf : 1 ≤ five)
    (hMer : ∀ M ⊆ T, (∀ p ∈ M, ∃ k : ℕ, p+1=2^k) → ∏ p ∈ M, β p ≤ rm)
    (hpaid : ∀ p ∈ T, IsRoot T p → (¬ ∃ k : ℕ, p+1=2^k) →
       β p ≤ five^((p+1).factorization 5) * ∏ c ∈ oldKids s p, price c) :
    ∏ p ∈ T, A p ≤ (five^s.b * ∏ c ∈ s.slots.toFinset, price c) * rm := by
  classical
  obtain ⟨R,hRT,hroot,hprod⟩ := roots_bound h β hA hedge
  let S := R.filter (fun p => ¬ ∃ k : ℕ,p+1=2^k)
  let M := R.filter (fun p => ¬ ¬ ∃ k : ℕ,p+1=2^k)
  have hST : S ⊆ T := (Finset.filter_subset _ _).trans hRT
  have hMT : M ⊆ T := (Finset.filter_subset _ _).trans hRT
  have hb : ∑ p ∈ S, (p+1).factorization 5 ≤ s.b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; exact Nat.zero_le _)).trans (budgetSum h)
  have hwp : ∏ p ∈ S, β p ≤ five^s.b * ∏ c ∈ s.slots.toFinset, price c := by
    apply price_bound (oldKids s) β price (fun p => (p+1).factorization 5) five s.b hf
      (fun p hp => (Apos p).le.trans (hA p (hST hp))) hprice (fun _ _ => Finset.filter_subset _ _)
    · intro p hp q hq hne
      apply Finset.disjoint_left.mpr
      intro c hcp hcq
      obtain ⟨hco,hc1⟩ := Finset.mem_filter.mp hcp
      obtain ⟨hprime,h7,_⟩ := h.slots_prime c (List.mem_toFinset.mp hco)
      exact hne (h.unique_supply p (hST hp) q (hST hq) c hprime (by omega) (by omega)
        hc1 (Finset.mem_filter.mp hcq).2)
    · exact hb
    · exact fun p hp => hpaid p (hST hp) (hroot p (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
  have hmp := hMer M hMT (fun p hp => not_not.mp (Finset.mem_filter.mp hp).2)
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun p => ¬ ∃ k : ℕ, p+1=2^k) β] at hprod
  exact hprod.trans (mul_le_mul hwp hmp
    (Finset.prod_nonneg fun p hp => (Apos p).le.trans (hA p (hMT hp)))
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun c hc => le_trans zero_le_one (hprice c hc)))))

end FixedSupplierPrices

/- A finite verification interface for the 625 root-price bound. Finite
candidate coverage and Fermat/Mersenne certificates reuse the event checker. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti tail_bound two_pow_of_no_odd_prime)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (FiveEvent.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 5^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_five.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 5 <;> simp_all [eq_comm]
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
theorem root_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hroot : IsRoot T p) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 5^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 5^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 5
    · subst q
      have hbound : (p+1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := old_children h hp hroot hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _


def gammaMer (x : ℕ) : ℚ :=
  (∏ p ∈ mValues.toFinset, (if x<p then gamma FiveEvent.trialReject p else 1)) *
    ((2^60 : ℚ)/(2^60-1))

theorem merCost {M : Finset ℕ} {x : ℕ} (hp : ∀ p ∈ M, p.Prime)
    (hm : ∀ p ∈ M, ∃ k : ℕ,p+1=2^k) (hx : ∀ p ∈ M,x<p) :
    ∏ p ∈ M,gamma FiveEvent.trialReject p ≤ gammaMer x := by
  classical
  let G := gamma FiveEvent.trialReject
  let S := M.filter (fun p => p<2^62-1)
  let Q := M.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ M := Finset.filter_subset _ _
  have hQ : Q ⊆ M := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hg1 p (h2 : 2 ≤ p) : 1 ≤ G p :=
    (show (1:ℚ) ≤ A p from le_add_of_nonneg_right (by positivity)).trans (A_le_gamma _ h2)
  have hsmall : (∏ p ∈ S,G p) ≤
      ∏ p ∈ mValues.toFinset,(if x<p then G p else 1) := by
    calc
      _ = ∏ p ∈ S,(if x<p then G p else 1) :=
        Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro p hps
          rw [if_pos (hx p (hS hps))]
          exact le_trans zero_le_one (hg1 p (hp p (hS hps)).two_le)
        · intro p hpm _
          split
          · exact hg1 p (mValues_ge p (List.mem_toFinset.mp hpm))
          · rfl
  have hlarge : (∏ p ∈ Q,G p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have hh := mersenne_large (2^62-2) Q (fun p hq => hp p (hQ hq))
      (fun p hq => hm p (hQ hq))
      (fun p hq => by have := (Finset.mem_filter.mp hq).2; omega)
    have he : (mt (2^62-2)).val = (2^60 : ℚ)/(2^60-1) := by
      have ht : mt (2^62-2) = ⟨2^60,2^60-1⟩ := by decide
      rw [ht]
      norm_num [Frac.val]
    rw [he] at hh
    exact (Finset.prod_le_prod
      (fun p hq => le_trans zero_le_one (hg1 p (hp p (hQ hq)).two_le))
      (fun p hq => gamma_le_B _ (hp p (hQ hq)).two_le)).trans hh
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun p => p<2^62-1) (gamma FiveEvent.trialReject)]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hq => le_trans zero_le_one (hg1 p (hp p (hQ hq)).two_le))
    (Finset.prod_nonneg fun p hm => by
      split
      · exact le_trans zero_le_one (hg1 p (mValues_ge p (List.mem_toFinset.mp hm)))
      · norm_num)

end FixedSupplierPrices

/- Finite root checks are integer cross multiplications. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def prodF (S : Finset ℕ) (f : ℕ → Frac) : Frac := ⟨∏ p ∈ S,(f p).n,∏ p ∈ S,(f p).d⟩
theorem prodF_val (S : Finset ℕ) (f : ℕ → Frac) :
    (prodF S f).val = ∏ p ∈ S,(f p).val := by
  simp [prodF,Frac.val,Finset.prod_div_distrib]

theorem fmul (a b : Frac) : (a.mul b).val = a.val*b.val := by
  simp [Frac.mul,Frac.val,div_mul_div_comm]

theorem fpow (a : Frac) (k : ℕ) : (a.pow k).val = a.val^k := by simp [Frac.pow,Frac.val,div_pow]

theorem bval {p : ℕ} (hp : 2 ≤ p) : (bWeight p).val = B p := by
  simp [bWeight,Frac.val,B,Nat.cast_sub (by omega : 1 ≤ p)]
theorem aval {p : ℕ} (hp : 0 < p) : (aWeight p).val = A p := by
  have hz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight,Frac.val,A,Nat.cast_add,Nat.cast_one]
  field_simp

def gammaF (p : ℕ) : Frac := (aWeight p).mul (bWeight (firstParent FiveEvent.trialReject p))
theorem gammaF_val {p : ℕ} (hp : 2 ≤ p) : (gammaF p).val = gamma FiveEvent.trialReject p := by
  have hb : 2*p-1 ≤ firstParent FiveEvent.trialReject p := nextLower_ge _ _ _ _
  rw [gammaF,fmul,aval (by omega),bval (by omega)]
  rfl

def merF (x : ℕ) : Frac := (prodF mValues.toFinset
    (fun p => if x<p then gammaF p else ⟨1,1⟩)).mul ⟨2^60,2^60-1⟩
theorem merF_val (x : ℕ) : (merF x).val = gammaMer x := by
  rw [merF,fmul,prodF_val,gammaMer]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    by_cases hxp : x<p
    · rw [if_pos hxp,if_pos hxp]
      have h2 : ∀ r ∈ mValues,2 ≤ r := by decide
      exact gammaF_val (h2 p (List.mem_toFinset.mp hp))
    · simp [hxp,Frac.val]
  · norm_num [Frac.val]

def priceCap (s : St) (x : ℕ) (price : ℕ → Frac) (five : Frac) : Frac :=
  s.w.mul (((five.pow s.b).mul (prodF s.slots.toFinset price)).mul (merF x))

end FixedSupplierPrices

/- Allocate each direct non-Mersenne root to its least old prime child,
or to 5 when it has no old child. This computes and proves the prices
in one pass, with no separately transmitted or rechecked candidate hints. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def key (s : St) (p : ℕ) : ℕ :=
  if hh : (oldKids s p).Nonempty then (oldKids s p).min' hh else 5

def readPrice (tail : Frac) (t : List (ℕ × Frac)) (k : ℕ) : Frac :=
  (t.lookup k).getD tail

def smallLE (a b : Frac) : Bool := decide (a.n*b.d ≤ b.n*a.d)

theorem smallLE_iff {a b : Frac} (ha : 0<a.d) (hb : 0<b.d) :
    smallLE a b = true ↔ a.val ≤ b.val := by
  rw [smallLE,decide_eq_true_eq]
  change _ ↔ (a.n:ℚ)/a.d ≤ (b.n:ℚ)/b.d
  rw [div_le_div_iff₀ (by exact_mod_cast ha : (0:ℚ)<a.d) (by exact_mod_cast hb : (0:ℚ)<b.d)]
  norm_cast

theorem gammaDen {p : ℕ} (hp : 7≤p) : 0 < (gammaF p).d := by
  have hh : 2*p-1 ≤ firstParent FiveEvent.trialReject p := nextLower_ge _ _ _ _
  change 0 < p * (firstParent FiveEvent.trialReject p - 1)
  exact Nat.mul_pos (by omega) (by omega)

def basic (cfg : Cfg) (p : ℕ) : Bool :=
  decide (7≤p) && decide (p%3=1) && !cfg.fixed.contains p &&
    !(decide (p+1=2^(Nat.log2 (p+1))))

def tab (cfg : Cfg) (s : St) (tail : Frac) (reject : ℕ → Bool) :
    List ℕ → List (ℕ × Frac)
  | [] => []
  | p::ps =>
    let t := tab cfg s tail reject ps
    if basic cfg p && !smallLE (gammaF p) (readPrice tail t (key s p)) && !reject p
    then (key s p,gammaF p)::t else t

theorem read_cons {k a : ℕ} {v tail : Frac} {t : List (ℕ × Frac)} :
    readPrice tail ((k,v)::t) a = if a=k then v else readPrice tail t a := by
  by_cases h : a=k
  · subst a
    simp [readPrice]
  · have hh : (a == k) = false := beq_eq_false_iff_ne.mpr h
    simp [readPrice,List.lookup_cons,h,hh]

theorem tab_spec (cfg : Cfg) (s : St) (tail : Frac) (ht : 0<tail.d)
    (reject : ℕ → Bool) (ps : List ℕ) :
    (∀ k, 0 < (readPrice tail (tab cfg s tail reject ps) k).d ∧
      tail.val ≤ (readPrice tail (tab cfg s tail reject ps) k).val) ∧
    (∀ p ∈ ps, basic cfg p = true → reject p = false →
      (gammaF p).val ≤ (readPrice tail (tab cfg s tail reject ps) (key s p)).val) := by
  induction ps with
  | nil =>
    exact ⟨fun _ => ⟨ht,le_rfl⟩, by simp⟩
  | cons p ps ih =>
    let t := tab cfg s tail reject ps
    let g := gammaF p
    let k := key s p
    by_cases hguard : (basic cfg p && !smallLE g (readPrice tail t k) && !reject p) = true
    · obtain ⟨hbg,hr⟩ := Bool.and_eq_true_iff.mp hguard
      obtain ⟨hbasic,hnle⟩ := Bool.and_eq_true_iff.mp hbg
      have h7 : 7≤p := by
        simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at hbasic
        exact hbasic.1.1.1
      have hg : 0<g.d := gammaDen h7
      have hprior := ih.1 k
      have hge : (readPrice tail t k).val ≤ g.val := by
        apply le_of_lt
        by_contra! hbad
        have hy := (smallLE_iff hg hprior.1).mpr hbad
        change smallLE g (readPrice tail t k) = true at hy
        simp [hy] at hnle
      have htab : tab cfg s tail reject (p::ps) = (k,g)::t := by
        unfold tab
        exact if_pos hguard
      have hmono i : (readPrice tail t i).val ≤ (readPrice tail ((k,g)::t) i).val := by
        rw [read_cons]
        split
        next he => simpa [he] using hge
        next => rfl
      constructor
      · intro i
        rw [htab,read_cons]; split
        next he => subst i; exact ⟨hg,hprior.2.trans hge⟩
        next => exact ih.1 i
      · intro q hq hqb hqr
        rw [htab]
        rcases List.mem_cons.mp hq with he | he
        · subst q; rw [read_cons,if_pos rfl]
        · exact (ih.2 q he hqb hqr).trans (hmono (key s q))
    · have htab : tab cfg s tail reject (p::ps) = t := by
        unfold tab
        exact if_neg hguard
      constructor
      · intro i
        rw [htab]
        exact ih.1 i
      · intro q hq hqb hqr
        rw [htab]
        rcases List.mem_cons.mp hq with he | he
        · subst q
          have h7 : 7≤p := by
            simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at hqb
            exact hqb.1.1.1
          have hle : smallLE g (readPrice tail t k)=true := by
            by_contra hh
            simp [hqb,hh,hqr] at hguard
          exact (smallLE_iff (gammaDen h7) (ih.1 k).1).mp hle
        · exact ih.2 q he hqb hqr

end FixedSupplierPrices

/- Soundness of the single-pass root-price bound for valid states. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

theorem cap_from_point_cost {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (price : ℕ → Frac) (five : Frac)
    (hB5 : B (H+1) ≤ five.val)
    (hbprice : ∀ c ∈ s.slots.toFinset,B (H+1) ≤ (price c).val)
    (hfinite : ∀ p ∈ T, IsRoot T p → (¬∃ k,p+1=2^k) →
      p ∈ FiveEvent.boundedCandidates cfg.K s.b x H s.slots →
       gamma FiveEvent.trialReject p ≤ five.val^((p+1).factorization 5) *
        ∏ c ∈ oldKids s p,(price c).val) :
    s.w.val * (∏ p ∈ T, A p) ≤ (priceCap s x price five).val := by
  have hH2 : 2 ≤ H+1 := by have := h.last_ge; omega
  have hB1 := Bone hH2
  have h1price c (hc : c ∈ s.slots.toFinset) : 1 ≤ (price c).val := hB1.trans (hbprice c hc)
  have hf1 := hB1.trans hB5
  have hh := priced_roots h (β := gamma FiveEvent.trialReject)
    (fun p hp => A_le_gamma _ (by have := (h.future_prime p hp).2.1; omega))
    (fun _ hp _ hc hd => gamma_edge h (fun _ => FiveEvent.trialReject_sound) hp hc hd)
    h1price hf1 (rm := gammaMer x)
    (fun M hM hm => merCost (fun p hp => (h.future_prime p (hM hp)).1) hm (fun p hp => hTx p (hM hp)))
  have hfinal := hh (fun p hp hroot hnm => by
    obtain ⟨hpr,h7,_⟩ := h.future_prime p hp
    by_cases hsmall : p≤H
    · have hd := root_dvd h hp hroot (by omega : p+1 ≤ 2^cfg.K)
      have hmem := FiveEvent.bounded_candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩) hpr h7 (hTx p hp) hsmall hd
      exact hfinite p hp hroot hnm hmem
    · have hG := (gamma_le_B FiveEvent.trialReject (by omega : 2 ≤ p)).trans
          (B_anti hH2 (by omega : H+1 ≤ p))
      have hprec : ∀ c ∈ oldKids s p,1 ≤ (price c).val :=
        fun c hc => h1price c (Finset.mem_filter.mp hc).1
      have hone := Finset.one_le_prod hprec
      have hpow := one_le_pow₀ hf1 (n := (p+1).factorization 5)
      obtain hm|⟨c,hc,hd,ho⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1)
      · exact (hnm hm).elim
      · by_cases hc5 : c=5
        · subst c
          have hj := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1≠0) hd
          exact ((hG.trans hB5).trans (le_self_pow₀ hf1 hj.ne')).trans
            (le_mul_of_one_le_right (le_trans zero_le_one hpow) hone)
        · have ho2 : c ≠ 2 := by intro he; subst c; norm_num at ho
          have hco := old_children h hp hroot hc ho2 hc5 hd
          have hcm : c ∈ oldKids s p := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hco,hd⟩
          have hle : (price c).val ≤ ∏ r ∈ oldKids s p,(price r).val := by
            calc
              _ = ∏ r ∈ ({c} : Finset ℕ),(price r).val := by simp
              _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hcm)
                (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact le_trans zero_le_one (hprec c hcm))
                (fun r hr _ => hprec r hr)
          exact ((hG.trans (hbprice c (List.mem_toFinset.mpr hco))).trans hle).trans
            (le_mul_of_one_le_left (le_trans zero_le_one hone) hpow))
  rw [priceCap,fmul,fmul,fmul,fpow,prodF_val,merF_val]
  exact mul_le_mul_of_nonneg_left hfinal (by unfold Frac.val; positivity)

def detPrices (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) : ℕ → Frac :=
  let tail := bWeight (H+1)
  readPrice tail (tab cfg s tail reject (FiveEvent.boundedCandidates cfg.K s.b x H s.slots))

def detCap (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) : Frac :=
  let price := detPrices cfg s x H reject
  priceCap s x price (price 5)

theorem detCap_sound {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (reject : ℕ → Bool)
    (hr : ∀ {p}, reject p = true → ¬p.Prime) :
    s.w.val * (∏ p ∈ T,A p) ≤ (detCap cfg s x H reject).val := by
  let price := detPrices cfg s x H reject
  have hH2 : 2 ≤ H+1 := by have := h.last_ge; omega
  have hd : 0 < (bWeight (H+1)).d := by change 0<H+1-1; omega
  have ht := tab_spec cfg s (bWeight (H+1)) hd reject
    (FiveEvent.boundedCandidates cfg.K s.b x H s.slots)
  have hbase k : B (H+1) ≤ (price k).val := by
    simpa only [price,detPrices,bval hH2] using (ht.1 k).2
  have h1 k := (Bone hH2).trans (hbase k)
  apply cap_from_point_cost h hx hH hK hTx price (price 5) (hbase _) (fun c _ => hbase c)
  intro p hp hroot hnm hmem
  obtain ⟨hpr,h7,_⟩ := h.future_prime p hp
  have hfixed := h.excluded p hp
  have hnp : p+1 ≠ 2^Nat.log2 (p+1) := fun he => hnm ⟨_,he⟩
  have hbasic : basic cfg p = true := by
    simp [basic,h7,future_mod_three h hp,hfixed,hnp]
  have hr0 : reject p = false := by
    cases he : reject p with
    | false => rfl
    | true => exact (hr he hpr).elim
  have hbound : gamma FiveEvent.trialReject p ≤ (price (key s p)).val := by
    simpa only [price,detPrices,gammaF_val (by omega : 2≤p)] using ht.2 p hmem hbasic hr0
  apply hbound.trans
  have hone := Finset.one_le_prod (s:=oldKids s p) (fun c _ => h1 c)
  have hpow := one_le_pow₀ (h1 5) (n := (p+1).factorization 5)
  by_cases hkids : (oldKids s p).Nonempty
  · have hm : key s p ∈ oldKids s p := by simp [key,hkids,Finset.min'_mem]
    have hle : (price (key s p)).val ≤ ∏ r ∈ oldKids s p,(price r).val := by
      calc
        _ = ∏ r ∈ ({key s p} : Finset ℕ),(price r).val := by simp
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hm)
          (fun r _ => le_trans zero_le_one (h1 r)) (fun r _ _ => h1 r)
    exact hle.trans (le_mul_of_one_le_left (le_trans zero_le_one hone) hpow)
  · have hk : key s p = 5 := by simp [key,hkids]
    rw [hk]
    obtain hmer|⟨c,hc,hdv,hod⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1)
    · exact (hnm hmer).elim
    · have hc5 : c=5 := by
        by_contra hno
        have ho2 : c≠2 := by intro he; subst c; norm_num at hod
        have hco := old_children h hp hroot hc ho2 hno hdv
        exact hkids ⟨c,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hco,hdv⟩⟩
      subst c
      have hj := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1≠0) hdv
      exact (le_self_pow₀ (h1 5) hj.ne').trans
        (le_mul_of_one_le_right (le_trans zero_le_one hpow) hone)

theorem det_reject {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (reject : ℕ → Bool) (hr : ∀ {p},reject p = true → ¬p.Prime)
    (hcap : ltL cfg (detCap cfg s x H reject) = true) : False := by
  let v := detCap cfg s x H reject
  have hh : v.n*cfg.lower.d < cfg.lower.n*v.d := of_decide_eq_true hcap
  have hd : 0<v.d := by
    by_contra! he
    have hz : v.d=0 := by omega
    rw [hz,Nat.mul_zero] at hh
    omega
  have hlo := h.weight_lo.trans (detCap_sound h hx hH hK hTx reject hr)
  apply (not_lt_of_ge hlo)
  apply (div_lt_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<v.d)
    (by exact_mod_cast cfg.lowerDen : (0:ℚ)<cfg.lower.d)).mpr
  exact_mod_cast hh

end FixedSupplierPrices

/- A list-only executable equivalent of the least-child selection. -/
namespace FixedSupplierPrices
open FiveLarge

def keyFast (s : St) (p : ℕ) : ℕ :=
  ((s.slots.filter (fun c => decide (c ∣ p+1))).min?).getD 5

theorem keyFast_eq (s : St) (p : ℕ) : keyFast s p = key s p := by
  let l := s.slots.filter (fun c => decide (c ∣ p+1))
  have hmem c : c ∈ l ↔ c ∈ oldKids s p := by
    simp [l,oldKids]
  change l.min?.getD 5 = _
  unfold key
  split
  next h =>
    have hm : l.min? = some ((oldKids s p).min' h) :=
      List.min?_eq_some_iff.mpr ⟨(hmem _).mpr (Finset.min'_mem _ h),
        fun c hc => Finset.min'_le _ c ((hmem c).mp hc)⟩
    simp [hm]
  next h =>
    have he : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun c hc => h ⟨c,(hmem c).mp hc⟩)
    simp [he]

end FixedSupplierPrices

/- Precomputed Mersenne tail weights at the nine possible cutoffs. -/
namespace FixedSupplierPrices
open FiveLarge

theorem merF_congr (x y : ℕ) (h : ∀ p ∈ mValues, x<p ↔ y<p) : merF x = merF y := by
  unfold merF
  congr 1
  unfold prodF
  congr 1 <;> apply Finset.prod_congr rfl <;> intro p hp <;>
    simp only [h p (List.mem_toFinset.mp hp)]

def merFast (x : ℕ) : Frac :=
  if x<3 then ⟨24353536388033257569392073560402629202077481790546297796742362475322396801196014081644383004788407132691165876070645760,8483167627035619312797451529525249917847457361926240696111010578736726297214908411044313452632851824357963961466880000⟩ else
  if x<7 then ⟨1014730682834719065391336398350109550086561741272762408197598436471766533383167253401849291866183630528798578169610240,706930635586301609399787627460437493153954780160520058009250881561393858101242367587026121052737652029830330122240000⟩ else
  if x<31 then ⟨9060095382452848798136932128125978125772872689935378644621414611355058333778279048230797248805210986864273019371520,8415840899836923921426043184052827299451842620958572119157748590016593548824313899845549060151638714640837263360000⟩ else
  if x<127 then ⟨4566580333897605240996437564579626071458101154201299720071277525884606015009213229955038935889723279669492449280,4524645645073615011519378055942380268522496032773425870514918596783114811195867688089004871049268126150987776000⟩ else
  if x<8191 then ⟨20065471798973588833118486205443379461904620510234901047838501502234805676186433272791755729267977009233920,20060321544803925531670648258239254223072710651084565290996837078736232936067371107722409338198145554688000⟩ else
  if x<131071 then ⟨149517666521831471621614208315554421436380104436471970413638342565591635775171024164942459363655680,149515792332332395048607119925091658740613567282925445666912753185106624338331456647468500733913600⟩ else
  if x<524287 then ⟨621652859511759841353204975177024653605666361080157817473912269568859037361338329333760,621650487515339359961962985099658089168415264875090600628204035763282140557341362224800⟩ else
  if x<2147483647 then ⟨1130782120931604512100125894137152907869520064687147472549005115278208532480,1130782119878481594384717026276559146883593777822613897828860298535830028200⟩ else
  if x<2305843009213693951 then ⟨122599643269271108615498642340628099773346847363474391040,122599643269271108450674370863298531655484451377037443050⟩ else
  ⟨1152921504606846976,1152921504606846975⟩

theorem merFast_eq (x : ℕ) : merFast x=merF x := by
  unfold merFast
  split_ifs
  · rw [merF_congr x 0 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 3 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 7 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 31 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 127 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 8191 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 131071 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 524287 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 2147483647 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 2305843009213693951 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel

end FixedSupplierPrices

/- One gcd with the primorial replaces a scan of the 16 trial divisors. -/
namespace FixedSupplierPrices
open FiveLarge

def trialFast (y : ℕ) : Bool :=
  if y≤53 then FiveEvent.trialReject y else decide (y.gcd 32589158477190044730 ≠ 1)

theorem trialFast_eq (y : ℕ) : trialFast y = FiveEvent.trialReject y := by
  by_cases hy : y≤53
  · simp [trialFast,hy]
  · rw [trialFast,if_neg hy]
    apply Bool.eq_iff_iff.mpr
    change (decide (y.gcd _ ≠ 1) = true) ↔ FiveEvent.trialReject y = true
    rw [decide_eq_true_eq]
    change ¬ Nat.Coprime y 32589158477190044730 ↔ _
    have he : (∏ z ∈ FiveEvent.trialBases.toFinset,z) = 32589158477190044730 := by decide +kernel
    rw [← he,Nat.coprime_prod_right_iff]
    push Not
    simp only [List.mem_toFinset,FiveEvent.trialReject,List.any_eq_true,FiveEvent.divisorReject,decide_eq_true_eq]
    have hp : ∀ a ∈ FiveEvent.trialBases,a.Prime ∧ a≤53 := by decide +kernel
    constructor
    · rintro ⟨a,ha,hn⟩
      obtain ⟨hpr,h53⟩ := hp a ha
      have hdiv : a ∣ y := by
        by_contra hd
        exact hn ((hpr.coprime_iff_not_dvd.mpr hd).symm)
      exact ⟨a,ha,hpr.one_lt,by omega,Nat.mod_eq_zero_of_dvd hdiv⟩
    · rintro ⟨a,ha,_,_,hz⟩
      exact ⟨a,ha,fun hc => (hp a ha).1.coprime_iff_not_dvd.mp (Nat.Coprime.symm hc) (Nat.dvd_of_mod_eq_zero hz)⟩

def gammaFast (p : ℕ) : Frac := (aWeight p).mul (bWeight (firstParent trialFast p))

theorem gammaFast_eq (p : ℕ) : gammaFast p = gammaF p := by
  rw [gammaFast,show trialFast = FiveEvent.trialReject from funext trialFast_eq]
  rfl

end FixedSupplierPrices

/- Executable single-pass certificate using list products and precomputed
Mersenne cutoffs. Each replacement is proved equal to the kernel-checked bound. -/
namespace FixedSupplierPrices
open FiveLarge

def tabFast (cfg : Cfg) (s : St) (tail : Frac) (reject : ℕ → Bool) :
    List ℕ → List (ℕ × Frac)
  | [] => []
  | p :: ps =>
    let t := tabFast cfg s tail reject ps
    let k := keyFast s p
    let g := gammaFast p
    if basic cfg p && !smallLE g (readPrice tail t k) && !reject p then (k,g)::t else t

theorem tabFast_eq (cfg : Cfg) (s : St) (tail : Frac) (reject : ℕ → Bool) (L : List ℕ) :
    tabFast cfg s tail reject L = tab cfg s tail reject L := by
  induction L with
  | nil => rfl
  | cons p ps hi => simp only [tabFast,tab,keyFast_eq,gammaFast_eq,hi]

def prodList (f : ℕ → Frac) : List ℕ → Frac
  | [] => ⟨1,1⟩
  | c::cs => (f c).mul (prodList f cs)

theorem prodList_eq (f : ℕ → Frac) (L : List ℕ) (hn : L.Nodup) :
    prodList f L = prodF L.toFinset f := by
  induction L with
  | nil => simp [prodList,prodF]
  | cons c cs hi =>
    obtain ⟨hc,hn⟩ := List.nodup_cons.mp hn
    simp [prodList,hi hn,prodF,Frac.mul,Finset.prod_insert,hc]

def detCapFast (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) : Frac :=
  let tail := bWeight (H+1)
  let t := tabFast cfg s tail reject (FiveEvent.boundedCandidates cfg.K s.b x H s.slots)
  let price := readPrice tail t
  s.w.mul ((((price 5).pow s.b).mul (prodList price s.slots)).mul (merFast x))

theorem detCapFast_eq (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) (hs : s.slots.Nodup) :
    detCapFast cfg s x H reject = detCap cfg s x H reject := by
  simp [detCapFast,detCap,priceCap,detPrices,tabFast_eq,merFast_eq,prodList_eq _ _ hs]

theorem det_reject_fast {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (reject : ℕ → Bool) (hr : ∀ {p}, reject p = true → ¬p.Prime)
    (hcap : ltL cfg (detCapFast cfg s x H reject) = true) : False := by
  rw [detCapFast_eq _ _ _ _ _ h.slots_nodup] at hcap
  exact det_reject h hx hH hK hTx reject hr hcap

end FixedSupplierPrices

namespace FivePricePack
open FiveLarge FivePreorder FixedSupplierPrices
def extraPool (p : Nat) : Nat := let i := p%59; (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 1 else (if i < 2 then 295647596178095501 else 740230712023400122739)) else (if i < 5 then (if i < 4 then 30215040543055 else 41148147246450186882384991743388603) else (if i < 6 then 6164545139 else 1099007950935263550616147))) else (if i < 10 then (if i < 8 then 622755056731663174325687811626585973491 else (if i < 9 then 164580718533772654961010719 else 772044991814143)) else (if i < 12 then (if i < 11 then 15994274903455909066729 else 268770709847910307729) else (if i < 13 then 256717511708801132200873 else 31374321359225511938659)))) else (if i < 21 then (if i < 17 then (if i < 15 then 396681151358185698733 else (if i < 16 then 15502416428853063617149189 else 895215912725900351)) else (if i < 19 then (if i < 18 then 16598843926275461999 else 433262501628819635738079125729) else (if i < 20 then 1871413741591037573484497 else 33588927026762226070921))) else (if i < 25 then (if i < 23 then (if i < 22 then 75091197075799 else 52039642332983) else (if i < 24 then 783394756235892767 else 501401669929002184355031046815883)) else (if i < 27 then (if i < 26 then 485665821341 else 3398326950907083428267548559) else (if i < 28 then 903508859299 else 204194016341156578581781))))) else (if i < 44 then (if i < 36 then (if i < 32 then (if i < 30 then 16266764808880232117767 else (if i < 31 then 6325976049895350263250630240398887453 else 162659919821102590880277115081441)) else (if i < 34 then (if i < 33 then 1576594704682101788376143 else 47635879786311148019) else (if i < 35 then 15409617833728645794901439957493315599 else 3267407257868693539910327))) else (if i < 40 then (if i < 38 then (if i < 37 then 332118621780503 else 587981254106636566450350693005) else (if i < 39 then 10584992389900671287254043862193 else 876580009)) else (if i < 42 then (if i < 41 then 52223826951923437 else 5310722115125092127003) else (if i < 43 then 92134695603299892616718671377911101 else 83438619457554858511435889889059)))) else (if i < 51 then (if i < 47 then (if i < 45 then 3541463845703828888462944209075137933 else (if i < 46 then 783116484114754227364986447192559 else 70231996481617)) else (if i < 49 then (if i < 48 then 134985240980838319061 else 31363463972137141156304190621335491) else (if i < 50 then 18555972892012399 else 1823503670688638483))) else (if i < 55 then (if i < 53 then (if i < 52 then 12449851 else 3703989655668509) else (if i < 54 then 28442937382708984150065657914387 else 17703388389839)) else (if i < 57 then (if i < 56 then 3479681652844699863373935971 else 4471365579987116992022013283) else (if i < 58 then 153554053305399499 else 163393661))))))
def extraWitness (p : Nat) : Nat := 0
def extraReject (p : Nat) : Bool :=
  let g := Nat.gcd p (extraPool p)
  decide (1 < g ∧ g < p)
theorem extraReject_sound {p : ℕ} (h : extraReject p = true) : ¬p.Prime := by
  intro hp
  have hb := of_decide_eq_true h
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (extraPool p))
  change 1 < p.gcd (extraPool p) ∧ _ at hb
  omega
def reject (p : Nat) : Bool :=
  FiveEvent.preReject p || extraReject p || FiveEvent.divisorReject p (extraWitness p)
theorem rejectSound (p : ℕ) (h : reject p = true) : ¬p.Prime := by
  simp only [reject,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact FiveEvent.preReject_sound h
  · exact extraReject_sound h
  · exact FiveEvent.divisorReject_sound h
def decode (z : Nat) : Nat × Nat :=
  (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (8,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (34,z) else let z := z/2; (10000,z)) else let z := z/2; (28,z))) else let z := z/2; (if z%2=0 then let z := z/2; (4,z) else let z := z/2; (26,z))) else let z := z/2; (if z%2=0 then let z := z/2; (7,z) else let z := z/2; (if z%2=0 then let z := z/2; (6,z) else let z := z/2; (14,z)))) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (11,z) else let z := z/2; (if z%2=0 then let z := z/2; (20,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (42,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (63,z) else let z := z/2; (44,z)) else let z := z/2; (40,z)) else let z := z/2; (36,z)) else let z := z/2; (46,z)) else let z := z/2; (38,z)) else let z := z/2; (39,z))) else let z := z/2; (32,z)))) else let z := z/2; (16,z)) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (2,z) else let z := z/2; (18,z)) else let z := z/2; (13,z)))) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (15,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (24,z) else let z := z/2; (47,z)) else let z := z/2; (30,z))) else let z := z/2; (if z%2=0 then let z := z/2; (10,z) else let z := z/2; (5,z))) else let z := z/2; (if z%2=0 then let z := z/2; (1,z) else let z := z/2; (if z%2=0 then let z := z/2; (9,z) else let z := z/2; (3,z)))) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (31,z) else let z := z/2; (if z%2=0 then let z := z/2; (22,z) else let z := z/2; (12,z))) else let z := z/2; (if z%2=0 then let z := z/2; (27,z) else let z := z/2; (23,z))) else let z := z/2; (0,z))))

def hmax (cfg : Cfg) (x : Nat) : Nat := min (10*x) (2^cfg.K-1)

def mass (cfg : Cfg) (s : St) (x : Nat) : Bool :=
  let H := hmax cfg x
  decide (s.last≤x ∧ x≤H ∧ H+1≤2^cfg.K) && ltL cfg (detCapFast cfg s x H reject)

theorem massSound (cfg : Cfg) (s : St) (x : Nat) (h : mass cfg s x = true)
    (T : Finset Nat) (v : Valid cfg s T) (future : ∀ p ∈ T, x<p) : False := by
  simp only [mass,Bool.and_eq_true,decide_eq_true_eq] at h
  exact det_reject_fast v h.1.1 h.1.2.1 h.1.2.2 future reject (fun {p} => rejectSound p) h.2

theorem close (cfg : Cfg) (root : St) (fuel data : Nat) (refs : List St)
    (h : FivePriceKernel.check decode reject mass cfg fuel data refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬Viable cfg root :=
  FivePriceKernel.close decode reject mass rejectSound massSound cfg root fuel data refs h hr
end FivePricePack

/- Experimental one- and two-child direct root prices. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack

def maximum (a b : Frac) : Frac := if 0<b.d && smallLE a b then b else a

def firstLift (x d : ℕ) : ℕ :=
  let z := 2*d
  let u := z*2^((x+1)/z).log2
  let v := if x+1<u then u else 2*u
  if v%3=2 then v else 2*v

def priceBase (x H d : ℕ) (v : Frac) : Frac :=
  if H+1 < 2*d then v else
  let y := firstLift x d
  if H+1 < y then v else
  let p := y-1
  if !reject p then maximum v (gammaFast p)
  else if 4*y ≤ H+1 && !reject (4*y-1) then maximum v (gammaFast (4*y-1)) else v

def withFive (x H : ℕ) : ℕ → ℕ → Frac → Frac
  | 0, _, v => v
  | b+1, d, v => if H+1<2*d then v else withFive x H b (5*d) (priceBase x H d v)

def withPairs (x H b r : ℕ) : List ℕ → Frac → Frac
  | [],v => v
  | d::ds,v => if H+1 < 2*r*d then v else withPairs x H b r ds (withFive x H (b+1) (r*d) v)

def slotPrice (x H b r : ℕ) (rs : List ℕ) : Frac :=
  let upper := match rs with
    | a::c::_ => min (H+1) (max (x+1) (2*r*a*c-1))
    | _ => H+1
  withPairs x H b r rs (withFive x H (b+1) r (bWeight upper))

def perPrice (x H b : ℕ) : List ℕ → ℕ → Frac
  | [], _ => bWeight (H+1)
  | r::rs, n => if n=r then slotPrice x H b r rs else perPrice x H b rs n

def foldSlots (x H b : ℕ) : List ℕ → Frac
  | [] => ⟨1,1⟩
  | r::rs => (slotPrice x H b r rs).mul (foldSlots x H b rs)

def pairCap (s : St) (x H : ℕ) : Frac :=
  let lam := withFive x H s.b 5 (bWeight (H+1))
  s.w.mul (((lam.pow s.b).mul (foldSlots x H s.b s.slots)).mul (merFast x))

def sortSt (s : St) : St := {s with slots := s.slots.insertionSort (· ≤ ·)}

def massPair (cfg : Cfg) (s : St) (x : Nat) : Bool :=
  let H := hmax cfg x
  decide (s.last≤x ∧ x≤H ∧ H+1≤2^cfg.K) && ltL cfg (pairCap (sortSt s) x H)

open FivePriceKernel

def check (cfg : Cfg) : Nat → Nat → Nat → List St → List St → Bool
  | 0, _, _, refs, goals => decide (refs=[] ∧ goals=[])
  | _+1, _, _, _, [] => false
  | k+1, data, modes, refs, s::ss =>
    let (hint,tail) := decode data
    if hint=10000 then
      match refs with
      | [] => false
      | r::rs => if r=s then check cfg k tail (modes/2) rs ss else false
    else
      let lo := low cfg s
      let hi := high lo hint
      let es := edges reject cfg s lo hi
      let massOK := if modes%2=1 then massPair cfg s hi else FivePricePack.mass cfg s hi
      boundsOK cfg s lo hi && massOK && es.all (shape s) && check cfg k tail (modes/2) refs (es.map (next s) ++ ss)
end FivePairProbe

/- Bounds for a chain of powers of 2 with one fixed odd factor. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack

private theorem peel {P u n : ℕ} (h : P=u*2^n) (hne : P≠u) : ∃ k,P=(2*u)*2^k := by
  cases n with
  | zero => simp at h; exact (hne h).elim
  | succ k => exact ⟨k,by rw [h,pow_succ]; ring⟩

theorem firstLift_complete {x H d e p : ℕ} (hd : 0<d) (hf : p+1=(2*d)*2^e)
    (hx : x<p) (hp : p≤H) (hH : H≤10*x) (hm : p%3=1) :
    p+1=firstLift x d ∨ p+1=4*firstLift x d := by
  let z := 2*d
  let off := ((x+1)/z).log2
  let u := z*2^off
  let v := if x+1<u then u else 2*u
  let y := if v%3=2 then v else 2*v
  change p+1=y ∨ p+1=4*y
  have hz : 0<z := by dsimp [z]; omega
  have hdiv : (x+1)/z ≤ 2^e := by
    have hh := Nat.div_le_div_right (c:=z) (show x+1 ≤ p+1 by omega)
    simpa only [hf,show 2*d=z from rfl,Nat.mul_div_cancel_left _ hz] using hh
  have hoff : off≤e := by
    by_cases hzero : (x+1)/z=0
    · simp [off,hzero]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ((Nat.log2_self_le hzero).trans hdiv)
  have hu : p+1=u*2^(e-off) := by dsimp [u]; rw [mul_assoc,← pow_add,Nat.add_sub_of_le hoff]; exact hf
  have hu2 : x+1<2*u := by
    have hb : (x+1)/z < 2^(off+1) := Nat.lt_log2_self
    have hh := (Nat.div_lt_iff_lt_mul hz).mp hb
    simpa only [u,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hh
  have hvg : x+1<v := by dsimp [v]; split <;> omega
  obtain ⟨i,hi⟩ : ∃ i,p+1=v*2^i := by
    dsimp [v]; split
    · exact ⟨_,hu⟩
    · exact peel hu (by omega)
  have hm2 : (p+1)%3=2 := by omega
  have hv0 : v%3≠0 := by
    intro h
    rw [hi,Nat.mul_mod,h] at hm2
    simp at hm2
  have hym : y%3=2 := by dsimp [y]; split <;> omega
  have hyg : x+1<y := by dsimp [y]; split <;> omega
  obtain ⟨k,hk⟩ : ∃ k,p+1=y*2^k := by
    dsimp [y]; split
    · exact ⟨_,hi⟩
    · exact peel hi (by intro he; rw [he] at hm2; contradiction)
  have hk4 : k<4 := by
    by_contra! hno
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hno
    have hh := Nat.mul_le_mul_left y hpow
    norm_num at hh
    omega
  interval_cases k <;> norm_num at hk <;> omega

theorem max_den {a : Frac} (ha : 0<a.d) (b : Frac) : 0<(maximum a b).d := by
  unfold maximum
  split
  next h => exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  next => exact ha

theorem max_left {a b : Frac} (ha : 0<a.d) : a.val ≤ (maximum a b).val := by
  unfold maximum
  split
  next h =>
    obtain ⟨hp,hab⟩ := Bool.and_eq_true_iff.mp h
    exact (smallLE_iff ha (of_decide_eq_true hp)).mp hab
  next => rfl

theorem max_right {a b : Frac} (ha : 0<a.d) (hb : 0<b.d) : b.val ≤ (maximum a b).val := by
  unfold maximum
  split
  next => rfl
  next hn =>
    have hna : ¬ a.val ≤ b.val := by
      intro hh
      apply hn
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb,(smallLE_iff ha hb).mpr hh⟩
    exact le_of_lt (lt_of_not_ge hna)

end FivePairProbe

/- The family bound selects at most the first two permitted powers in its range. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

theorem firstLift_gt (x : ℕ) {d : ℕ} (hd : 0<d) : x+1<firstLift x d := by
  let z := 2*d
  let off := ((x+1)/z).log2
  let u := z*2^off
  have hz : 0<z := by dsimp [z]; omega
  have hb : (x+1)/z<2^(off+1) := Nat.lt_log2_self
  have hh := (Nat.div_lt_iff_lt_mul hz).mp hb
  have hu : x+1<2*u := by simpa only [u,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hh
  let v := if x+1<u then u else 2*u
  have hv : x+1<v := by dsimp [v]; split <;> omega
  change x+1 < (if v%3=2 then v else 2*v)
  split <;> omega

theorem base_den {x H d : ℕ} {v : Frac} (hv : 0<v.d) : 0<(priceBase x H d v).d := by
  simp only [priceBase]
  split <;> try exact hv
  split <;> try exact hv
  split <;> try exact max_den hv _
  split <;> first | exact max_den hv _ | exact hv

theorem base_mono {x H d : ℕ} {v : Frac} (hv : 0<v.d) : v.val≤(priceBase x H d v).val := by
  simp only [priceBase]
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · split
      · exact max_left hv
      · split
        · exact max_left hv
        · exact le_rfl

private theorem parentThin {c p : ℕ} (hc : 2≤c) (hp : 2*c+1≤p) : B p ≤ A c := by
  have h := B_anti (show 2≤2*c+1 by omega) hp
  have he : ((↑(2*c+1) : ℚ)+1)/((↑(2*c+1) : ℚ)-1) = A c := by
    unfold A
    push_cast
    rw [add_sub_cancel_right]
    have hcq : (0:ℚ)<c := by exact_mod_cast (show 0<c by omega)
    field_simp
    <;> ring
  exact h.trans_eq he

theorem priceBase_hit {x H d e p : ℕ} {v : Frac} (hv : 0<v.d) (hd : 0<d)
    (hx : 3≤x) (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=2*d*2^e) : gamma FiveEvent.trialReject p ≤ (priceBase x H d v).val := by
  let y := firstLift x d
  have hyg : x+1<y := firstLift_gt x hd
  have hs := firstLift_complete hd hf hxp hpH hH hm
  change p+1=y ∨ p+1=4*y at hs
  have hh0 : ¬ H+1<2*d := by
    have hpow : 1≤2^e := Nat.one_le_pow _ _ (by decide)
    have hmul := Nat.mul_le_mul_left (2*d) hpow
    simp only [mul_one,← hf] at hmul
    omega
  have hh1 : ¬ H+1<y := by rcases hs with ha|ha <;> omega
  have hpa : reject p = false := by
    cases he : reject p with
    | false => rfl
    | true => exact (rejectSound p he hpr).elim
  have hpd : 0<(gammaFast p).d := by
    rw [gammaFast_eq]
    have hpar : 2*p-1≤firstParent FiveEvent.trialReject p := nextLower_ge _ _ _ _
    change 0<p*(firstParent FiveEvent.trialReject p-1)
    exact Nat.mul_pos hpr.pos (by omega)
  have hp7 : 2≤p := hpr.two_le
  have hval : (gammaFast p).val=gamma FiveEvent.trialReject p := by rw [gammaFast_eq,gammaF_val hp7]
  unfold priceBase
  rw [if_neg hh0]
  change _≤(if H+1<y then v else if !reject (y-1) then maximum v (gammaFast (y-1)) else
    if 4*y≤H+1 && !reject (4*y-1) then maximum v (gammaFast (4*y-1)) else v).val
  rw [if_neg hh1]
  rcases hs with he|he
  · have he' : y-1=p := by omega
    rw [he',hpa]; simpa [← hval] using max_right hv hpd
  · have he' : 4*y-1=p := by omega
    rw [he']
    by_cases hrej : reject (y-1)=true
    · simp only [hrej,Bool.not_true, Bool.false_eq_true,reduceIte,hpa,Bool.not_false,Bool.and_true]
      rw [if_pos (decide_eq_true (by omega))]
      rw [← hval]; exact max_right hv hpd
    · have hr0 : reject (y-1)=false := by cases he : reject (y-1) <;> simp_all
      simp [hr0]
      have hc2 : 2≤y-1 := by omega
      have hd7 : 0<(gammaFast (y-1)).d := by
        rw [gammaFast_eq]
        have hu : 2*(y-1)-1 ≤ firstParent FiveEvent.trialReject (y-1) := nextLower_ge _ _ _ _
        change 0 < (y-1) * (firstParent FiveEvent.trialReject (y-1)-1)
        exact Nat.mul_pos (by omega) (by omega)
      have leG := (gamma_le_B FiveEvent.trialReject hp7).trans ((parentThin hc2 (by omega : 2*(y-1)+1≤p)).trans (A_le_gamma FiveEvent.trialReject hc2))
      refine leG.trans ?_
      rw [← gammaF_val hc2,← gammaFast_eq]
      exact max_right hv hd7

theorem five_den {x H b d : ℕ} {v : Frac} (hv : 0<v.d) : 0<(withFive x H b d v).d := by
  induction b generalizing d v with
  | zero => exact hv
  | succ b ih => simp only [withFive]; split <;> first | exact hv | exact ih (base_den hv)

theorem five_mono {x H b d : ℕ} {v : Frac} (hv : 0<v.d) : v.val≤(withFive x H b d v).val := by
  induction b generalizing d v with
  | zero => rfl
  | succ b ih => simp only [withFive]; split <;> first | rfl | exact (base_mono hv).trans (ih (base_den hv))

theorem withFive_hit {x H d j e p b : ℕ} {v : Frac} (hv : 0<v.d) (hd : 0<d) (hj : j<b)
    (hx : 3≤x) (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=(2*d*5^j)*2^e) : gamma FiveEvent.trialReject p ≤ (withFive x H b d v).val := by
  induction b generalizing d j v with
  | zero => omega
  | succ b ih =>
    have hdiv : 2*d≤p+1 := by
      calc 2*d = 2*d*1*1 := by simp
           _ ≤ 2*d*5^j*2^e := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))
           _ = _ := hf.symm
    rw [withFive,if_neg (show ¬H+1<2*d by omega)]
    cases j with
    | zero =>
      simp only [pow_zero,mul_one] at hf
      exact (priceBase_hit hv hd hx hxp hpH hH hpr hm hf).trans (five_mono (base_den hv))
    | succ j =>
      apply ih (base_den hv) (by omega : 0<5*d) (by omega : j<b)
      rw [hf,pow_succ]; ring

end FivePairProbe

/- Prices for the empty, singleton and pair sets of direct old children. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def capFloor (x H r : ℕ) : List ℕ → ℕ
  | a::c::_ => min (H+1) (max (x+1) (2*r*a*c-1))
  | _ => H+1

theorem floor_bounds (r : ℕ) (rs : List ℕ) {x H : ℕ} (hH : x≤H) :
    x+1≤capFloor x H r rs ∧ capFloor x H r rs≤H+1 := by
  cases rs with
  | nil => simp [capFloor,hH]
  | cons a rs => cases rs <;> simp [capFloor,hH]

theorem slot_eq (x H b r : ℕ) (rs : List ℕ) : slotPrice x H b r rs = withPairs x H b r rs
    (withFive x H (b+1) r (bWeight (capFloor x H r rs))) := rfl

theorem pairs_den {x H b r : ℕ} {rs : List ℕ} {v : Frac} (hv : 0<v.d) : 0<(withPairs x H b r rs v).d := by
  induction rs generalizing v with
  | nil => exact hv
  | cons c cs ih => simp only [withPairs]; split <;> first | exact hv | exact ih (five_den hv)

theorem pairs_mono {x H b r : ℕ} {rs : List ℕ} {v : Frac} (hv : 0<v.d) : v.val≤(withPairs x H b r rs v).val := by
  induction rs generalizing v with
  | nil => rfl
  | cons c cs ih => simp only [withPairs]; split <;> first | rfl | exact (five_mono hv).trans (ih (five_den hv))

theorem slot_start {x H b r : ℕ} {rs : List ℕ} (hx : 3≤x) (hH : x≤H) :
    B (capFloor x H r rs) ≤ (slotPrice x H b r rs).val := by
  have hg := (floor_bounds r rs hH).1
  have hd : 0<(bWeight (capFloor x H r rs)).d := by change 0<capFloor x H r rs-1; omega
  rw [slot_eq,← bval (by omega : 2≤capFloor x H r rs)]
  exact (five_mono hd).trans (pairs_mono (five_den hd))

theorem slot_tail {x H b r : ℕ} {rs : List ℕ} (hx : 3≤x) (hH : x≤H) :
    B (H+1) ≤ (slotPrice x H b r rs).val := by
  have hb := floor_bounds r rs hH
  exact (B_anti (by omega : 2≤capFloor x H r rs) hb.2).trans (slot_start hx hH)

theorem five_tail {x H b : ℕ} (hx : 3≤x) (hH : x≤H) :
    B (H+1) ≤ (withFive x H b 5 (bWeight (H+1))).val := by
  rw [← bval (by omega : 2≤H+1)]
  exact five_mono (by change 0<H+1-1; omega)

theorem five_hit {x H j e p b : ℕ} (hj : j<b) (hx : 3≤x) (hxp : x<p) (hpH : p≤H)
    (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1) (hf : p+1=(2*5*5^j)*2^e) :
    gamma FiveEvent.trialReject p ≤ (withFive x H b 5 (bWeight (H+1))).val :=
  withFive_hit (by change 0<H+1-1; omega) (by decide) hj hx hxp hpH hH hpr hm hf

theorem pair_base {x H r j e p b : ℕ} {rs : List ℕ} (hr : 0<r) (hj : j≤b) (hx : 3≤x)
    (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=(2*r*5^j)*2^e) : gamma FiveEvent.trialReject p ≤ (slotPrice x H b r rs).val := by
  have hz := (floor_bounds r rs (show x≤H by omega)).1
  have hv : 0<(bWeight (capFloor x H r rs)).d := by change 0<capFloor x H r rs-1; omega
  rw [slot_eq]
  exact (withFive_hit hv hr (by omega : j<b+1) hx hxp hpH hH hpr hm hf).trans (pairs_mono (five_den hv))

theorem pairs_hit {x H r d j e p b : ℕ} {rs : List ℕ} {v : Frac} (hv : 0<v.d) (hr : 0<r)
    (hd : 0<d) (hds : d∈rs) (hs : rs.Pairwise (·<·)) (hj : j≤b) (hx : 3≤x)
    (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=(2*(r*d)*5^j)*2^e) : gamma FiveEvent.trialReject p ≤ (withPairs x H b r rs v).val := by
  have hdH : 2*(r*d)≤H+1 := by
    have hc : 2*(r*d)≤p+1 := by
      calc 2*(r*d) = 2*(r*d)*1*1 := by simp
           _ ≤ 2*(r*d)*5^j*2^e := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))
           _ = _ := hf.symm
    omega
  induction rs generalizing v with
  | nil => simp at hds
  | cons a rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hds with hd0|hdin
    · subst a
      rw [withPairs,if_neg (by rw [Nat.mul_assoc]; omega)]
      exact (withFive_hit hv (Nat.mul_pos hr hd) (by omega : j<b+1) hx hxp hpH hH hpr hm hf).trans (pairs_mono (five_den hv))
    · have hmul := Nat.mul_le_mul_left (2*r) (hhead d hdin).le
      rw [← Nat.mul_assoc] at hdH
      rw [withPairs,if_neg (by omega)]
      exact ih (five_den hv) hdin htail

theorem pair_with {x H r d j e p b : ℕ} {rs : List ℕ} (hr : 0<r) (hd : 0<d)
    (hds : d∈rs) (hs : rs.Pairwise (·<·)) (hj : j≤b) (hx : 3≤x) (hxp : x<p) (hpH : p≤H)
    (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1) (hf : p+1=(2*(r*d)*5^j)*2^e) :
    gamma FiveEvent.trialReject p ≤ (slotPrice x H b r rs).val := by
  have hz := (floor_bounds r rs (show x≤H by omega)).1
  rw [slot_eq]
  exact pairs_hit (five_den (by change 0<capFloor x H r rs-1; omega)) hr hd hds hs hj hx hxp hpH hH hpr hm hf

theorem pair_many {x H b r a c p : ℕ} {rs : List ℕ} (hx : 3≤x) (hxp : x<p) (hpH : p≤H)
    (hf : 2*r*a*c≤p+1) : gamma FiveEvent.trialReject p ≤ (slotPrice x H b r (a::c::rs)).val := by
  have hb := floor_bounds r (a::c::rs) (show x≤H by omega)
  have hf' : capFloor x H r (a::c::rs)≤p := by simp only [capFloor]; omega
  exact (gamma_le_B _ (by omega : 2≤p)).trans ((B_anti (by omega) hf').trans (slot_start hx (by omega)))

theorem foldSlots_val (x H b : ℕ) (rs : List ℕ) (hn : rs.Nodup) :
    (foldSlots x H b rs).val = ∏ c ∈ rs.toFinset, (perPrice x H b rs c).val := by
  induction rs with
  | nil => simp [foldSlots,Frac.val]
  | cons r rs ih =>
    obtain ⟨hr,hnr⟩ := List.nodup_cons.mp hn
    rw [foldSlots,fmul,ih hnr,List.toFinset_cons,Finset.prod_insert (by simpa using hr)]
    simp only [perPrice,if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro c hc
    have hne : c≠r := by intro he; subst c; exact hr (List.mem_toFinset.mp hc)
    simp [hne]

end FivePairProbe

/- Replaying a bit-selected pair or full price rule. -/
namespace FivePairProbe
open FiveLarge FivePreorder FivePriceKernel FivePricePack
private theorem mem_put {p : Nat} (n : Nat) (l : List Nat) : p ∈ put n l ↔ p = n ∨ p ∈ l := by
  induction l with
  | nil => simp [put]
  | cons a l ih =>
    by_cases h : n ≤ a
    · simp [put,h]
    · simp only [put,h,if_false,List.mem_cons,ih]
      tauto

private theorem mem_sorted {p : Nat} (l : List Nat) : p ∈ sorted l ↔ p ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sorted,mem_put,ih]

private theorem coverage (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) :
    FiveEvent.cover (cand cfg s lo hi) (skip cfg s) reject
      ((edges reject cfg s lo hi).map Edge.p) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases a : skip cfg s p = true
  · simp [a]
  by_cases b : reject p = true
  · simp [b]
  have he : edgeOf s p ∈ edges reject cfg s lo hi := by
    apply List.mem_map.mpr
    exact ⟨p,(mem_sorted _).mpr (List.mem_filter.mpr ⟨hp,by simp [a,b]⟩),rfl⟩
  have hm : p ∈ (edges reject cfg s lo hi).map Edge.p := List.mem_map.mpr ⟨_,he,rfl⟩
  simp only [Bool.or_eq_true,List.contains_iff_mem]
  exact Or.inl (Or.inl hm)

theorem sound (pair_sound : ∀ cfg s hi, massPair cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False)
    (cfg : Cfg) (fuel data modes : Nat) (refs goals : List St)
    (h : check cfg fuel data modes refs goals = true) (hr : Closed (Viable cfg) refs) :
    Closed (Viable cfg) goals := by
  induction fuel generalizing data modes refs goals with
  | zero =>
    obtain ⟨_,hg⟩ := of_decide_eq_true h
    rw [hg]
    exact closed_nil _
  | succ k ih =>
    cases goals with
    | nil => exact closed_nil _
    | cons s ss =>
      obtain ⟨hint,tail,hdec⟩ : ∃ a b, decode data = (a,b) := ⟨_,_,rfl⟩
      by_cases href : hint=10000
      · cases refs with
        | nil => simp [check,hdec,href] at h
        | cons r rs =>
          by_cases eqrs : r=s
          · have hh := ih tail (modes/2) rs ss (by simpa [check,hdec,href,eqrs] using h)
              (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            exact closed_cons (eqrs ▸ hr r (by simp)) hh
          · simp [check,hdec,href,eqrs] at h
      · let lo := low cfg s
        let hi := high lo hint
        let es := edges reject cfg s lo hi
        have hb : (boundsOK cfg s lo hi && (if modes%2=1 then massPair cfg s hi else FivePricePack.mass cfg s hi) && es.all (shape s) &&
            check cfg k tail (modes/2) refs (es.map (next s) ++ ss)) = true := by
          simpa [check,hdec,href,lo,hi,es] using h
        obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp hb
        obtain ⟨rangeMass,shapes⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨bounds,hmass⟩ := Bool.and_eq_true_iff.mp rangeMass
        have hs := ih tail (modes/2) refs _ rest hr
        apply closed_cons
        · apply branch_window reject rejectSound cfg s lo hi es
          · unfold checkWindow
            change (boundsOK cfg s lo hi && _ && _) = true
            simp [bounds,show FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
              reject (es.map Edge.p) = true from coverage reject cfg s lo hi,shapes]
          · split at hmass
            next => exact pair_sound cfg s hi hmass
            next => exact FivePricePack.massSound cfg s hi hmass
          · intro e he
            exact hs _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,he,rfl⟩)))
        · exact fun q hq => hs q (List.mem_append.mpr (Or.inr hq))
theorem close (pair_sound : ∀ cfg s hi, massPair cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False)
    (cfg : Cfg) (root : St) (fuel data modes : Nat) (refs : List St)
    (h : check cfg fuel data modes refs [root] = true) (hr : Closed (Viable cfg) refs) :
    ¬ Viable cfg root := sound pair_sound cfg fuel data modes refs [root] h hr root (by simp)
end FivePairProbe
/- A direct root spends the price of its first old child, with separate
bounds for zero, one, two, or at least three old prime divisors. -/
namespace FixedSupplierPrices
open FiveLarge

def headPrice (slot : ℕ → List ℕ → Frac) (tail : Frac) : List ℕ → ℕ → Frac
  | [], _ => tail
  | r::rs, k => if k=r then slot r rs else headPrice slot tail rs k

private theorem head_le {r c : ℕ} {rs : List ℕ} (hs : (r::rs).Pairwise (·<·)) (hm : c ∈ r::rs) : r≤c := by
  rcases List.mem_cons.mp hm with h|h
  · omega
  · exact (List.pairwise_cons.mp hs).1 c h |>.le

private theorem first_two {l : List ℕ} {f : ℕ → Bool} {d e : ℕ} {ds : List ℕ}
    (hs : l.Pairwise (·<·)) (he : l.filter f=d::e::ds) :
    ∃ a c as, l=a::c::as ∧ a≤d ∧ c≤e := by
  have hde : d<e := (List.pairwise_cons.mp (he ▸ hs.filter f)).1 e (by simp)
  have hin (n : ℕ) (hn : n∈d::e::ds) : n∈l :=
    (List.mem_filter.mp (he ▸ hn : n∈l.filter f)).1
  cases l with
  | nil => simp at he
  | cons a r =>
    cases r with
    | nil =>
      have hd := hin d (by simp)
      have he := hin e (by simp)
      simp at hd he
      omega
    | cons c rest =>
      have hd := head_le hs (hin d (by simp))
      have hne : e≠a := by omega
      have hm : e∈c::rest := (List.mem_cons.mp (hin e (by simp))).resolve_left hne
      exact ⟨a,c,rest,rfl,hd,head_le (List.pairwise_cons.mp hs).2 hm⟩

theorem headRoute {p k j : ℕ} (hk : 1≤k)
    (slot : ℕ → List ℕ → Frac) (tail : Frac) (g : ℚ)
    (one : ∀ r rs, 0<r → p+1=(2*r*5^j)*2^(k-1) → g ≤ (slot r rs).val)
    (two : ∀ r rs d, 0<r → 0<d → d∈rs → rs.Pairwise (·<·) →
      p+1=(2*(r*d)*5^j)*2^(k-1) → g ≤ (slot r rs).val)
    (many : ∀ r a c rs, 2*r*a*c≤p+1 → g ≤ (slot r (a::c::rs)).val)
    (l : List ℕ) (hs : l.Pairwise (·<·)) (hpos : ∀r∈l, 0<r)
    (hn : l.filter (fun c => decide (c ∣ p+1)) ≠ [])
    (he : p+1 = 2^k*5^j*(l.filter (fun c => decide (c ∣ p+1))).prod) :
    ∃ r∈l,r ∣ p+1 ∧ g ≤ (headPrice slot tail l r).val := by
  induction l with
  | nil => simp at hn
  | cons r rs hi =>
    have hsr := (List.pairwise_cons.mp hs).2
    have hpos' : ∀ n∈rs,0<n := fun n h => hpos n (List.mem_cons_of_mem _ h)
    by_cases hr : r ∣ p+1
    · refine ⟨r,by simp,hr,?_⟩
      simp only [headPrice]
      simp only [List.filter_cons,decide_eq_true_eq,hr,if_true,List.prod_cons] at he
      have hp2 : 2^k = 2^(k-1)*2 := by
        have hk' : k=k-1+1 := by omega
        conv_lhs => rw [hk',pow_succ]
      have hrpos := hpos r (by simp)
      cases hf : rs.filter (fun c => decide (c ∣ p+1)) with
      | nil =>
        apply one r rs hrpos
        rw [hf,List.prod_nil,hp2,mul_one] at he
        exact he.trans (by ac_rfl)
      | cons d xs =>
        have hd : d∈rs := (List.mem_filter.mp (hf ▸ List.mem_cons_self : d∈rs.filter _)).1
        cases xs with
        | nil =>
          apply two r rs d hrpos (hpos' d hd) hd hsr
          rw [hf,List.prod_cons,List.prod_nil,hp2,mul_one] at he
          exact he.trans (by ac_rfl)
        | cons e ds =>
          obtain ⟨a,c,as,hrseq,had,hce⟩ := first_two hsr hf
          subst rs
          apply many
          have hds : ∀ n∈ds,0<n := by
            intro n hn
            have hm : n∈(a::c::as).filter (fun z => decide (z ∣ p+1)) := by rw [hf]; simp [hn]
            exact hpos' n (List.mem_filter.mp hm).1
          have hprod : 1 ≤ ds.prod := List.prod_pos hds
          have h2 : 2≤2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
          have h5 : 1≤5^j := Nat.one_le_pow _ _ (by decide)
          rw [hf,List.prod_cons,List.prod_cons] at he
          calc
            2*r*a*c ≤ 2*r*d*e := Nat.mul_le_mul (Nat.mul_le_mul_left _ had) hce
            _ = 2*1*(r*(d*(e*1))) := by ring
            _ ≤ 2^k*5^j*(r*(d*(e*ds.prod))) := Nat.mul_le_mul (Nat.mul_le_mul h2 h5)
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)))
            _ = _ := he.symm
    · simp only [List.filter_cons,decide_eq_true_eq,hr,if_false] at hn he
      obtain ⟨c,hc,hdiv,hval⟩ := hi hsr hpos' hn he
      have hne : c≠r := fun eq => hr (eq ▸ hdiv)
      exact ⟨c,List.mem_cons_of_mem _ hc,hdiv,by simpa only [headPrice,if_neg hne] using hval⟩

end FixedSupplierPrices

/- Adapt numerical one-child and two-child price lemmas to the full valid-state
abundance bound, including coverage of roots above the finite horizon. -/
namespace FixedSupplierPrices
open FiveLarge

private theorem doubles_high {fuel z H v : ℕ} (hm : v∈FiveEvent.doubles H fuel z) : v≤H := by
  induction fuel generalizing z with
  | zero => simp [FiveEvent.doubles] at hm
  | succ n hi =>
    rw [FiveEvent.doubles] at hm
    split at hm
    next h =>
      rcases List.mem_cons.mp hm with rfl|hr
      · exact h
      · exact hi hr
    next => simp at hm

private theorem candidate_high {cfg : Cfg} {s : St} {x H p : ℕ}
    (hm : p∈ FiveEvent.boundedCandidates cfg.K s.b x H s.slots) : p≤H := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hd
  obtain ⟨v,hv,hvp⟩ := List.mem_filterMap.mp hj
  have hhi := doubles_high hv
  split at hvp
  next he => simp at hvp; omega
  next => simp at hvp

theorem pair_route_cap {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (hK : H+1 ≤ 2^cfg.K) (hTx : ∀ p∈T,x<p)
    (hs : s.slots.Pairwise (·<·)) (slot : ℕ → List ℕ → Frac) (tail five : Frac)
    (hf : B (H+1) ≤ five.val)
    (hb : ∀ c ∈ s.slots, B (H+1) ≤ (headPrice slot tail s.slots c).val)
    (zero : ∀ p k j, x<p → p≤H → p.Prime → p%3=1 → j < s.b →
      p+1=(2*5*5^j)*2^k → gamma FiveEvent.trialReject p ≤ five.val)
    (one : ∀ p k j r rs, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b → 0<r →
      p+1=(2*r*5^j)*2^k → gamma FiveEvent.trialReject p ≤ (slot r rs).val)
    (two : ∀ p k j r rs d, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b →
      0<r → 0<d → d∈rs → rs.Pairwise (·<·) → p+1=(2*(r*d)*5^j)*2^k →
      gamma FiveEvent.trialReject p ≤ (slot r rs).val)
    (many : ∀ p r a c rs, x<p → p≤H → p.Prime → p%3=1 → 2*r*a*c≤p+1 →
      gamma FiveEvent.trialReject p ≤ (slot r (a::c::rs)).val) :
    s.w.val * (∏ p∈T,A p) ≤ (priceCap s x (headPrice slot tail s.slots) five).val := by
  let price := headPrice slot tail s.slots
  have hH2 : 2≤H+1 := by have := h.last_ge; omega
  have h1 c (hc : c∈s.slots.toFinset) : 1≤(price c).val := (Bone hH2).trans (hb c (List.mem_toFinset.mp hc))
  have hf1 := (Bone hH2).trans hf
  apply cap_from_point_cost h hx hH hK hTx price five hf (fun c hc => hb c (List.mem_toFinset.mp hc))
  intro p hp hroot hnm hm
  have hphi := candidate_high hm
  have hpr := (h.future_prime _ hp).1
  have h7 := (h.future_prime _ hp).2.1
  have hxp := hTx p hp
  have hm3 := future_mod_three h hp
  have hdvd := root_dvd h hp hroot (by omega : p+1≤2^cfg.K)
  have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
  obtain ⟨k,j,hk,_,hj,he⟩ := FiveEvent.divisor_form (by omega : p+1≠0)
    (Nat.dvd_of_mod_eq_zero (by omega) : 2∣p+1) h.slots_nodup
    (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩) hdvd
  have hprod := Finset.one_le_prod (s:=oldKids s p) (fun c hc => h1 c (Finset.mem_filter.mp hc).1)
  have hpow := one_le_pow₀ hf1 (n := (p+1).factorization 5)
  by_cases hz : s.slots.filter (fun c => decide (c∣p+1))=[]
  · rw [hz,List.prod_nil,mul_one] at he
    have hjp : 0<j := by
      by_contra! hne
      have hj0 : j=0 := by omega
      exact hnm ⟨k,by simpa [hj0] using he⟩
    have hk2 : 2^k = 2^(k-1)*2 := by conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    have hj5 : 5^j = 5^(j-1)*5 := by conv_lhs => rw [show j=j-1+1 by omega,pow_succ]
    have he' : p+1=(2*5*5^(j-1))*2^(k-1) := by rw [he,hk2,hj5]; ac_rfl
    have hd5 : 5∣p+1 := by rw [he']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5∣2*5) _) _
    have hjval := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1≠0) hd5
    exact ((zero p _ _ hxp hphi hpr hm3 (by omega) he').trans (le_self_pow₀ hf1 hjval.ne')).trans
      (le_mul_of_one_le_right (le_trans zero_le_one hpow) hprod)
  · obtain ⟨r,hr,hrd,hval⟩ := headRoute hk slot tail _
      (fun r rs hr he => one p _ _ r rs hxp hphi hpr hm3 hj hr he)
      (fun r rs d hr hd hm hs he => two p _ _ r rs d hxp hphi hpr hm3 hj hr hd hm hs he)
      (fun r a c rs he => many p r a c rs hxp hphi hpr hm3 he)
      s.slots hs (fun r hr => (h.slots_prime r hr).1.pos) hz he
    have hmem : r∈oldKids s p := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,hrd⟩
    have hprod' : (price r).val ≤ ∏ c∈oldKids s p,(price c).val := by
      calc
        _ = ∏ c∈({r} : Finset ℕ),(price c).val := by simp
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hmem)
          (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact le_trans zero_le_one (h1 r (List.mem_toFinset.mpr hr)))
          (fun c hc _ => h1 c (Finset.mem_filter.mp hc).1)
    exact (hval.trans hprod').trans (le_mul_of_one_le_left (le_trans zero_le_one hprod) hpow)

end FixedSupplierPrices

namespace FixedSupplierPrices
open FiveLarge

theorem impossible_of_marked_cap {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    (v : Frac) (hbound : s.w.val * (∏ p∈T,A p) ≤ v.val) (hc : ltL cfg v = true) : False := by
  have hz : v.n*cfg.lower.d < cfg.lower.n*v.d := of_decide_eq_true hc
  have hv : 0<v.d := by
    by_contra! hneg
    have he : v.d=0 := by omega
    rw [he,Nat.mul_zero] at hz
    omega
  have hlo := h.weight_lo.trans hbound
  apply (not_lt_of_ge hlo)
  apply (div_lt_div_iff₀ (by exact_mod_cast hv : (0:ℚ)<v.d)
    (by exact_mod_cast cfg.lowerDen : (0:ℚ)<cfg.lower.d)).mpr
  exact_mod_cast hz

end FixedSupplierPrices

/- The concrete pair cap bounds the weight of a valid remaining support. -/
namespace FivePairProbe
open FiveLarge FivePricePack FixedSupplierPrices

theorem headPrice_per (x H b : ℕ) (l : List ℕ) (r : ℕ) :
    headPrice (slotPrice x H b) (bWeight (H+1)) l r = perPrice x H b l r := by
  induction l with
  | nil => rfl
  | cons z zs ih => simp only [headPrice,perPrice,ih]

theorem concrete_pair_reject {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (hK : H+1 ≤ 2^cfg.K) (hTx : ∀ p∈T,x<p)
    (hs : s.slots.Pairwise (·<·))
    (hf : B (H+1) ≤ (withFive x H s.b 5 (bWeight (H+1))).val)
    (hb : ∀ c∈s.slots, B (H+1) ≤ (perPrice x H s.b s.slots c).val)
    (hfold : (foldSlots x H s.b s.slots).val = ∏ c∈s.slots.toFinset,(perPrice x H s.b s.slots c).val)
    (zero : ∀ p k j, x<p → p≤H → p.Prime → p%3=1 → j < s.b →
      p+1=(2*5*5^j)*2^k → gamma FiveEvent.trialReject p ≤ (withFive x H s.b 5 (bWeight (H+1))).val)
    (one : ∀ p k j r rs, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b → 0<r →
      p+1=(2*r*5^j)*2^k → gamma FiveEvent.trialReject p ≤ (slotPrice x H s.b r rs).val)
    (two : ∀ p k j r rs d, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b →
      0<r → 0<d → d∈rs → rs.Pairwise (·<·) → p+1=(2*(r*d)*5^j)*2^k →
      gamma FiveEvent.trialReject p ≤ (slotPrice x H s.b r rs).val)
    (many : ∀ p r a c rs, x<p → p≤H → p.Prime → p%3=1 → 2*r*a*c≤p+1 →
      gamma FiveEvent.trialReject p ≤ (slotPrice x H s.b r (a::c::rs)).val)
    (hcap : ltL cfg (pairCap s x H) = true) : False := by
  apply impossible_of_marked_cap h _ _ hcap
  have aux := pair_route_cap h hx hH hK hTx hs (slotPrice x H s.b) (bWeight (H+1)) _ hf
    (fun c hc => (headPrice_per x H s.b s.slots c).symm ▸ hb c hc) zero one two many
  rw [priceCap,fmul,fmul,fmul,fpow,prodF_val] at aux
  simpa only [pairCap,fmul,fpow,hfold,merFast_eq,headPrice_per] using aux

end FivePairProbe

/- Sorting the open old prime factors preserves validity. -/
namespace FivePairProbe
open FiveLarge

theorem ordered_valid {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) :
    Valid cfg {s with slots := s.slots.mergeSort} T := by
  have hperm : s.slots.mergeSort.Perm s.slots := List.mergeSort_perm _ _
  have hset : s.slots.mergeSort.toFinset=s.slots.toFinset := by ext; simpa using hperm.mem_iff
  refine { h with slots_nodup := hperm.nodup_iff.mpr h.slots_nodup,
                  slots_prime := fun r hr => h.slots_prime r (hperm.mem_iff.mp hr),
                  children := ?_ }
  intro p hp c hc h2 h5 hd
  simpa only [hset] using h.children p hp c hc h2 h5 hd

theorem ordered_strict {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) :
    s.slots.mergeSort.Pairwise (·<·) := by
  have hn : s.slots.mergeSort.Pairwise (·≠·) := (ordered_valid h).slots_nodup
  have hs : s.slots.mergeSort.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) s.slots
  exact (hs.and hn).imp (fun ⟨hle,hne⟩ => lt_of_le_of_ne hle hne)

end FivePairProbe

/- Contradiction at an ascendingly sorted price state, and at the original
state after its old prime factors are put in ascending order. -/
namespace FivePairProbe
open FiveLarge FivePricePack FixedSupplierPrices

theorem per_start {x H b : ℕ} (hx : 3≤x) (hH : x≤H) (l : List ℕ) (r : ℕ) (hmem : r∈l) :
    B (H+1) ≤ (perPrice x H b l r).val := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    simp only [perPrice]
    split
    next he => exact slot_tail hx hH
    next he => exact ih ((List.mem_cons.mp hmem).resolve_left he)

theorem pair_reject {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (h10 : H≤10*x)
    (hK : H+1≤2^cfg.K) (hTx : ∀ p∈T,x<p) (hs : s.slots.Pairwise (·<·))
    (hcap : ltL cfg (pairCap s x H) = true) : False := by
  have hx3 := h.last_ge.trans hx
  exact concrete_pair_reject h hx hH hK hTx hs (five_tail hx3 hH) (per_start hx3 hH s.slots)
    (foldSlots_val _ _ _ s.slots h.slots_nodup)
    (fun _ _ _ hxp hpH hp hm hj he => five_hit hj hx3 hxp hpH h10 hp hm he)
    (fun _ _ _ _ _ hxp hpH hp hm hj hr he => pair_base hr hj hx3 hxp hpH h10 hp hm he)
    (fun _ _ _ _ _ _ hxp hpH hp hm hj hr hd hmem hsorted he =>
      pair_with hr hd hmem hsorted hj hx3 hxp hpH h10 hp hm he)
    (fun _ _ _ _ _ hxp hpH _ _ hmul => pair_many hx3 hxp hpH hmul) hcap

theorem pair_reject_sorted {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (h10 : H≤10*x)
    (hK : H+1≤2^cfg.K) (hTx : ∀ p∈T,x<p)
    (hcap : ltL cfg (pairCap {s with slots := s.slots.mergeSort} x H) = true) : False :=
  pair_reject (ordered_valid h) hx hH h10 hK hTx (ordered_strict h) hcap

theorem massPairSound (cfg : Cfg) (s : St) (x : ℕ) (hc : massPair cfg s x = true)
    (T : Finset ℕ) (v : Valid cfg s T) (future : ∀ p ∈ T, x<p) : False := by
  simp only [massPair,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply pair_reject_sorted v hc.1.1 hc.1.2.1 (Nat.min_le_left _ _) hc.1.2.2 future
  simpa only [sortSt,List.mergeSort_eq_insertionSort] using hc.2

end FivePairProbe

namespace FiveLarge.Packed
open FivePricePack FivePreorder
private abbrev c11 := fiveCfg [3,11,79,157,313]
private abbrev c23 := fiveCfg [3,23,79,157,313]
private abbrev c29 := fiveCfg [3,29,79,157,313]
private abbrev c41 := fiveCfg [3,7,41,79,157,313]
private abbrev c47 := fiveCfg [3,47,79,157,313]
private abbrev c59 := fiveCfg [3,59,79,157,313]
private abbrev c83 := fiveCfg [3,7,79,83,157,313]
private abbrev c113 := fiveCfg [3,19,79,113,157,313]
private abbrev c149 := fiveCfg [3,79,149,157,313]
private abbrev c167 := fiveCfg [3,7,79,157,167,313]
private abbrev c191 := fiveCfg [3,79,157,191,313]
private abbrev c227 := fiveCfg [3,19,79,157,227,313]
private abbrev c239 := fiveCfg [3,79,157,239,313]
private abbrev c311 := fiveCfg [3,7,13,79,157,311,313]
private abbrev c383 := fiveCfg [3,79,157,313,383]
private abbrev c389 := fiveCfg [3,7,13,79,157,313,389]
private abbrev c419 := fiveCfg [3,7,79,157,313,419]
private abbrev c443 := fiveCfg [3,19,37,79,157,313,443]
private abbrev c479 := fiveCfg [3,79,157,313,479]
private abbrev c569 := fiveCfg [3,19,79,157,313,569]
private abbrev c599 := fiveCfg [3,79,157,313,599]
private abbrev c617 := fiveCfg [3,7,13,79,103,157,313,617]
private abbrev c743 := fiveCfg [3,31,79,157,313,743]
private def r0 : St := ⟨4567,[31,607,4567],1,⟨21694101080274842419200,10869198474479015557887⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z0 : ¬Viable c11 r0 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r0 158 0xffd7f408fa8ce0beee99ff5aef800d7fe893811b6f3c6d7f738d369599b6829caac5d2d5cdad0f6dccdbd989836f29ac5fff18a5d1db34e10b281eea53363cd86996655f075983db291e35f959d4a35372e8213631feed8497888d08 0x3fffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r1 : St := ⟨607,[31,571,607],1,⟨4749146471163494400,2379942735817607961⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z1 : ¬Viable c11 r1 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r1 291 0x1a0045ac8bf609e163dd43ec6c004fa35fd99532e5228eb80af6c4a2f237fe53e44df6c53941ce338d0657cbf3fea9105f700eb285fe4c9f448b7e3329b22ced2d5096ba9ca1a125858ff0779d609015a5e6ab55a333f066a05a118cd58778ddb8cdc5b8beb53d4e6b52a98769efa8172cb425a5b2ff9685d4711cb67ae9d079193afac4f7031b2fd7d43d79ab9b1b187b73b40e29d2cf1ea82c9b4eacc9f6df6d80e6b0ef2deead0ce2d3 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [r0] (by decide +kernel) (closed_cons z0 (closed_nil _))
private def r2 : St := ⟨571,[19,31,571],1,⟨7811096169676800,3920828230342023⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z2 : ¬Viable c11 r2 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r2 228 0x15cd195c8d78fc8b93132a88f147552dc9abb7f4e7fe5fd633b56abc363b1818a69a4b483958d4c4ca37c8cea70ede8fa759eb1a0fde7eff85c676ce00734e60478477a30260fed9fed5f637bc5a85b4a02d4583dda8ab6c79a18f1c6b28fc211522db59fbf64e36fe6e5bb62b4487799f307507f3e4833e4f378de888fe96644b382759b52a1b 0xffffffffffffffffffffffffffffffffffffffffffffbfffffffffffd [r1] (by decide +kernel) (closed_cons z1 (closed_nil _))
private def r3 : St := ⟨991,[11,13,607,991],1,⟨8236281991947878400,4130513574772766181⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z3 : ¬Viable c11 r3 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r3 378 0x7ffbafcdf2266ff569514e42b5c576f2b50d5e574d6b5d99c12e810d3c37388f625fff9bcb54224cb163642cb5b1341cf47655feebdda6352631adfa9130690c62a5b6c3d219965b96b50d5fe97206a1abf61c6b29f494f08cd5c02b5ff0fe1174ff29bc72c73177917d3e48e295a2c3ef558308a68581a5a2b782e75e87ff01bdac12ed3677759149aedda393febe087ffa096840797667c0a658ead12a31506acf561f5121e978b3c4a88cebf96a95f34b5d28cc0007db593ff6dedcff9ecb2272784a979f51ed60e83878785466c80d448a694454b851 0x3ffffffffffffffb8fedfffffffffffffffffffffffffffffffffffffffffffffffffd79ffffffffffefffc7ffdfe7f [] (by decide +kernel) (closed_nil _)
private def r4 : St := ⟨8191,[11,13,31,1213,2557,8191],0,⟨270357657884646577929191424000,135434528025123622531153576659⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z4 : ¬Viable c11 r4 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r4 4 0xf350d 0xe [] (by decide +kernel) (closed_nil _)
private def r5 : St := ⟨2557,[11,13,31,1213,2557],0,⟨33002643784746896719872000,16534553537434211028098349⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z5 : ¬Viable c11 r5 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r5 398 0x1a1f8d074eb1dd24cdf4bf9284c9d3ecd6d1ce8bd849bc98ba2e10de4d69fa375679f5604b53c25345fffa9bf50f173af6a87b42ffa79dcb46f335ffa549157cc158735ce3fe5eecebfe83c2c3ffd7fed5f5ff16d7ffd7f0a87c1eaf4a6eece7bc1ad034acfafa52bcf0523eab666bb0d40bb0d31e67f4e8821654787ff9e86cbd590c6cbc56d7fdb595fc1e16659d704045bb812b3747042fffd2afe0a5f5f89541fb8b39b354e4d3cc394f05ae7f53fbffaee7d409557559f526027ee881ef24f131dd507a9a37dd55589976e23fd6dd36c5401e014a8e1eb5afb46df39071 0x1ffffffffffffffffcffffefb3ffd77fdfefd1e2f66ffffffffffffaf721fbfdfffc6fffffffffffffffffffffff7f3fffff [r4] (by decide +kernel) (closed_cons z4 (closed_nil _))
private def r6 : St := ⟨1279,[11,13,31,1213,1279],0,⟨12901737210612547584000,6466387773732581551857⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z6 : ¬Viable c11 r6 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r6 43 0x1ed0f4db6a1aaba1dd4c3d32f6b434b5b4eb9ed635f77bde29331 0x7ff7fffffff [r5] (by decide +kernel) (closed_cons z5 (closed_nil _))
private def r7 : St := ⟨1213,[11,13,31,1213],1,⟨10079482195791052800,5055815303934778383⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z7 : ¬Viable c11 r7 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r7 168 0xfebfad66bbdfcebe8f7f99a551301fa04acfbd4a8aa9468b9b2d3793df12bd97c4d5ae5b90e44bafecad326ab29eb53794ffffefb158f1fc85eb41cf60f623fcf81e302ede0dc925faaa5f971c9780d29b521fa12d2a16944640d692ad37412 0xfffffffffffffffffffffffb7ff4bccdffdffffffd [r6] (by decide +kernel) (closed_cons z6 (closed_nil _))
private def r8 : St := ⟨8191,[11,607,1663,3967,5113,8191],0,⟨7519789746396648046302427399323648000,3766160639151357178295728952088740439⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z8 : ¬Viable c11 r8 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r8 265 0x2bfff0f01be2ef3bf55ede25dd0b290995b6b4bf6ad7ff99f8ad05307dcf694f1c3ce82dc578edf45e9c81fca96d63f8cd995cf08bfeb94dad27faaa71693e242cead281c51fcabb25a3f54ff54d7f16c31ed24c20e43a3fb321da0174764dea7ce8734e766e1bb2655a87b931e43cb1f72f5876c2d692447f6ad27e4cbd79188d3498d0efad82cc588f2ebdf31a741de694c9b3d087cbb6fb18 0x1fffffffffffffffeffffffbfffff3fdfffffebfffffffff7fdffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r9 : St := ⟨5113,[11,607,1663,3967,5113],0,⟨917943084276934575964651782144000,459792533164614476656785368341929⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z9 : ¬Viable c11 r9 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r9 216 0x1a1d59bf5512f7a3de77c7f28109605887c7b510932d6b729be92733288c9ef12a6ceee39d157b1a365b2fff54f7ff51feaa6ade8b6a71931c6224de2dff55e3ee3914d42fb5066f0846468557c8c5f339c9074ee55c520d373d4eba15d880abeda6c5d6f688a4f366f3c77479ecd8c5d5101babbe68458cd76de67de2446c6 0x7ffffffffffdfffffffffffffffffffffffffffffffffbfbffffff [r8] (by decide +kernel) (closed_cons z8 (closed_nil _))
private def r10 : St := ⟨3967,[11,607,1663,2557,3967],0,⟨179496105646643444654800896000,89926175076200758196124656433⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z10 : ¬Viable c11 r10 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r10 22 0x52d158dcfbf833045e11c5035a0b 0x3ffffd [r9] (by decide +kernel) (closed_cons z9 (closed_nil _))
private def r11 : St := ⟨2557,[11,31,607,1663,2557],0,⟨45235913721432319721472000,22668559383967924929701199⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z11 : ¬Viable c11 r11 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r11 3 0x1ed0a 0x5 [r10] (by decide +kernel) (closed_cons z10 (closed_nil _))
private def r12 : St := ⟨1663,[11,31,607,1279,1663],0,⟨17684094496259702784000,8865295026972203726907⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z12 : ¬Viable c11 r12 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r12 2 0x1a08 0x1 [r11] (by decide +kernel) (closed_cons z11 (closed_nil _))
private def r13 : St := ⟨1279,[11,13,31,607,1279],0,⟨10627460634771456000,5330905007199160389⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z13 : ¬Viable c11 r13 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r13 37 0xe4debb32bdcbd8f0d2d0ac9638e5f24765aa4266d0a 0x1ffffffffd [r12] (by decide +kernel) (closed_cons z12 (closed_nil _))
private def r14 : St := ⟨607,[11,13,31,607],1,⟨8302703620915200,4168025807036091⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z14 : ¬Viable c11 r14 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r14 324 0x3fabe850eda5fb5817d555683dcc56b2c8e2e952ac79a19556b1ad67af6e5b7a9957ccbccc30993eceb5ff5ad6d7fdc6fd53bb9426e2ca363eaef23687f92c89aec0873112db9fc640ad839db90b5af6430fdddfd7a258d723e45ae5c665b8609567faf844770f926aae58ff56eff57b5fee42f895bbe5a8e3fdbf3558144fbcc70cf37ffd95b0c29c4fd59faa7317ddc769dddb62403fafe5caf263da59a3143dcba9ed5bf78f803c7449cf6dcf3c3e7f4fa449b8013c93 0xf3fffffffefffffffffffdfee3fbfffffffdf61fffffffffffffffffffffffffffdffcfffffffffff [r3,r7,r13] (by decide +kernel) (closed_cons z3 (closed_cons z7 (closed_cons z13 (closed_nil _))))
private def r15 : St := ⟨31,[11,13,19,31],1,⟨13655762534400,6866599352613⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z15 : ¬Viable c11 r15 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r15 260 0xfff9bbc2a3104554287cadabbf49e6d4c7a5a4aff2ab4edfe57f56f450d7e950fcd6156decab5ffc5fcfc9fd53d3fee67ea967faf74aa7733367232fc6ce5ae58de1cabf64d98a93ee72c320687960d291f59d3c6b8ab7cce369aff2bdd892d7b05ebde1767f2b0c90b60e727333969f7ece3a3e3e4e47c5a2b4786ad0913a9ad35b488e364ff1f437feb594babe1b8d232 0xfffcffffdff3fdffffe437fffffeee07ffffffbffff87fffbffffff9f9c7fffeb [r2,r14] (by decide +kernel) (closed_cons z2 (closed_cons z14 (closed_nil _)))
private def r16 : St := ⟨1759,[13,37,127,1759],0,⟨3653189593202688000,1830843821922458343⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z16 : ¬Viable c11 r16 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r16 33 0xfca7fe01423f9e2d7e5c08cabc75e1c379190 0x1ffffffff [] (by decide +kernel) (closed_nil _)
private def r17 : St := ⟨2287,[37,127,2287],1,⟨4749146471163494400,2380409221567175799⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z17 : ¬Viable c11 r17 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r17 5 0x3e9349 0x1f [] (by decide +kernel) (closed_nil _)
private def r18 : St := ⟨2539,[11,13,37,2539],0,⟨5272216799281152000,2642701798670336403⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z18 : ¬Viable c11 r18 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r18 2 0x1e6 0x3 [] (by decide +kernel) (closed_nil _)
private def r19 : St := ⟨3847,[11,127,3847],1,⟨7987200883320422400,4004125175062931919⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z19 : ¬Viable c11 r19 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r19 1 0xf 0x1 [] (by decide +kernel) (closed_nil _)
private def r20 : St := ⟨4159,[11,37,127,4159],0,⟨8634811765751808000,4328868365762083143⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z20 : ¬Viable c11 r20 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r20 1 0xf 0x1 [] (by decide +kernel) (closed_nil _)
private def r21 : St := ⟨127,[11,13,37,127],1,⟨2075675905228800,1040843559933177⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z21 : ¬Viable c11 r21 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r21 405 0xd0a1e850a1f2dcfca7d71fb32abbbfd7a0fa56db5b843ff4b5eb35fb3b30608ff4d742c44a7e8df557f93d7acec236f73d4677ad2cd6622deb8d198edaaea26d5b4bdeadf33e0b7666b4dcf755b07fff3f4db35c36af09ca6b6a994d6f6d4d7b6f34803474be07ad4f6e33ee14b3f398c495b25a755d7af3054e6d4c78ffc5af8c635d6b4f9f861012d6a49f3a5bcff5454d08c32000a5cd9c7330fdf56fa2035320ccffceb4df489b331e5bd5f38b214c68e757cb4a9d1729a8f3c1ff96313fdaaa76c411ce22acd7ff6bcfc1febd5535cfa6b526ce2f777f96cca4c396f235acc80fc09562b2 0x47ffff3fbfffffffffffffffffffffffffffffffffffbffeeff7ffbfff7ffeffff7ffffffffffffffffffffffffffffffffef [r16,r17,r18,r19,r20] (by decide +kernel) (closed_cons z16 (closed_cons z17 (closed_cons z18 (closed_cons z19 (closed_cons z20 (closed_nil _))))))
private def r22 : St := ⟨37,[11,13,37],1,⟨16216218009600,8195618582151⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z22 : ¬Viable c11 r22 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r22 8 0xd0fc9af41 0x65 [r21] (by decide +kernel) (closed_cons z21 (closed_nil _))
private def r23 : St := ⟨19,[11,13,19],1,⟨426742579200,221503204923⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z23 : ¬Viable c11 r23 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r23 321 0xe7d95ff842da352f4ec09aa5cfea2fe7bba9340b30ef8d147b5b55cdd99c7bdac4382d9df8b52d164f7bab3e68ef6af0e28eaffff1f134789829c3e171132687604b41c5b20598e8c9ec8282abdf4fe14089a9fea477cb75c39eea43e8e4fd764be4806b5d1ef654478cf8ba82dc059e814b035fbf6e557dc99ee980b55d95a477c51d1b37968ffa56e46c6115ab57b52bbe4ee6a70262a7ab088e3d03d8ea9e1167bc6088164bade41fe0dfdf012c4b6d00c1f921c61942872 0x1ffffffffffffffffffffffebffeffffffffffffffffffffffffffffffffffffffffffffffffffff9 [r15,r22] (by decide +kernel) (closed_cons z15 (closed_cons z22 (closed_nil _)))
private def r24 : St := ⟨3301,[43,61,397,3301],0,⟨62665777545046986326016000,31396354660406781895650801⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z24 : ¬Viable c11 r24 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r24 59 0x7af7b5de673eba5af3cc59b59b12b2d9f2d75e2ddbd9ae7c6feb4700d2d7e58766c523 0x7ffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r25 : St := ⟨397,[13,43,61,127,397],0,⟨18978127663551479808000,9511164695670033897501⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z25 : ¬Viable c11 r25 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r25 350 0x79bbc6e86867bd717cf93cebf58334c3be6af9e8e99297f031f1ec0e4448f6ad76fe2fc8ad1356bffffc14a9c1fd335409ae746b2f6aa28186663839f11f07454f08c5107dc9b7e59a643b55b457ff490d0af76914c82e6471663a697c5b25f0fefe87ffff53af7ff54afba3e435309ffe12e50d4457ff4e4ac57a90fcf2a029c561079bffd6dd171c582aac88111805bfe8f2a3be5ac29b8c381dbf769569bb0cb731fffe15efc24f836f9b2898bfc08d641d6c7825ff51a403ff394ac7e90f623144861b2 0x3fbfffeafffffaadf1efffff4cfb7fffe647fc77ffefaa50fcffe5ced73ffff85c7ffefffefffffbfff9ce83 [r24] (by decide +kernel) (closed_cons z24 (closed_nil _))
private def r26 : St := ⟨199,[13,43,61,127,199],0,⟨47683737848119296000,23957593691864065233⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z26 : ¬Viable c11 r26 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r26 62 0x1cf5077fe003c949dd835d091fda6ceadf6811904606f0d896bb5bff376cdb57b2b0478a09 0x3ffffffffffffffd [r25] (by decide +kernel) (closed_cons z25 (closed_nil _))
private def r27 : St := ⟨127,[13,43,61,127],2,⟨238418689240596480,120389918049568167⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z27 : ¬Viable c11 r27 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r27 4 0x7a2872 0xd [r26] (by decide +kernel) (closed_cons z26 (closed_nil _))
private def r28 : St := ⟨61,[13,43,61],2,⟨1862646009692160,947952110626521⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z28 : ¬Viable c11 r28 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r28 98 0xfa1d7ff41323b7f5eab9d2033eda4e683daeda9884aabe83197c9427caa6b61a534885bd8d3be0ad02e1ad55623a3dd39386fef14c4e2cc92 0x2ffffffffffffffffffffffff [r27] (by decide +kernel) (closed_cons z27 (closed_nil _))
private def r29 : St := ⟨43,[13,31,43],2,⟨30042677575680,15540198534861⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z29 : ¬Viable c11 r29 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r29 8 0x3d3fa41413 0xfd [r28] (by decide +kernel) (closed_cons z28 (closed_nil _))
private def r30 : St := ⟨31,[11,13,31],2,⟨682788126720,361399965927⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z30 : ¬Viable c11 r30 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r30 8 0x7f4fe450a 0xfc [r29] (by decide +kernel) (closed_cons z29 (closed_nil _))
private def r31 : St := ⟨13,[11,13],2,⟨21337128960,11658063417⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z31 : ¬Viable c11 r31 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r31 3 0xd0a03 0x0 [r23,r30] (by decide +kernel) (closed_cons z23 (closed_cons z30 (closed_nil _)))
private def r32 : St := ⟨601,[37,61,127,601],1,⟨7791522764382692966400,3912700118899746097077⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z32 : ¬Viable c11 r32 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r32 144 0x7f4dfbf994fa4e6be7accba12b6b904ecd0e378a43f8e978ebf6f957ff47d4426dc824ed3a2856d61569149f1b2f0dae2daa63e2af9483252645b7d5169069ecd9876962440b004361613d201e28d27ac1b6059b 0xffffffffffffffffffffffffffffffedffff [] (by decide +kernel) (closed_nil _)
private def r33 : St := ⟨127,[7,37,43,61,127],1,⟨12942728844489523200,6510316337603570877⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z33 : ¬Viable c11 r33 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r33 336 0xfff87e687fff50b5b956642d4ebc6ef6578ddebe4c9969133e1fc00b5ac72d737eb02befcd58769cf6704fc5584895d213b078d4964c7f7378bac5611a449cd0ccc5c8ed3f49e306784ec90f1a92dbc5222983f7a78a1104716a4a135e903c1ff5c53cfb988adfea0623a214f371d232bafa4f33727bb5eae709f6c42e607b40d9beabcd04787ffff96287afeb9fd7af153da65a02a858bb19ab39c12e2519829d96b9ee012c441e7f9975b4ad5745a66a98d567d2542e1f6df748ed0e2c8cab2 0xfeffffffffffffffffffbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [r32] (by decide +kernel) (closed_cons z32 (closed_nil _))
private def r34 : St := ⟨61,[7,37,43,61],1,⟨101115069097574400,51262333366957251⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z34 : ¬Viable c11 r34 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r34 13 0x3cabc8ded3134a18 0x1ffd [r33] (by decide +kernel) (closed_cons z33 (closed_nil _))
private def r35 : St := ⟨16381,[43,73,127,991,1279,1783,16381],0,⟨1051931010823039007871931047902969856000,526832863425999057856787333909323174131⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z35 : ¬Viable c11 r35 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r35 343 0x3f28ebcde4e4985cdcb4b599ea4bcb2f76c1b7fd166f758aff3faf55e98dd32e6ab2b1b0e7e25f9de6a65f64dbe9a18413271b41a7fab6f05c2150f3f4e21b19ce697967f8f8e731d871a3cb15f1edffbcef3a0fd569a7bcd221b21fcf736fcab572960d74366fe5ff61eef097eb95d9738eabfaf4babb6f02f18fde0bbfbb469bd8f2bdab2517bde7fdff334360e116eb1e78ffdd68f9fde41a7b2ecac747107edc57cb7569e8c6f9f87bb4522292538a28c030f3d48786b368c68a6b7def7e9a1aab79b25871591 0x7fffffffffffffffffffffff7ffffffff7fffbfffffefffffffffe3f8d1bfffe7dff51fbfee1ffffffffff [] (by decide +kernel) (closed_nil _)
private def r36 : St := ⟨18541,[43,991,1279,1783,8191,18541],0,⟨1190630252880038413134009613613531136000,596301087893379435426573100421998716291⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z36 : ¬Viable c11 r36 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r36 233 0x7b4cdee7f15aada6e768960f88e6f469a6a6a1073be6cd6512ca7061e039e04d9db88caf5bbce31cee92b45a58281a7ba374ca33cdf8a935f73be7125f17e954d2801a1369b52646ff474c01b16a7664aeda70255e6524c5b00445a789ccc646d8d1f94670f9e718aee859899606d7e57ad9c3673cfdf7213db3a8386ed2c5e760ae0e546362ca33862d823b 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r37 : St := ⟨8191,[43,73,127,991,1279,1783,8191],0,⟨64212612063425650584295632273408000,32161215031194619245271188200312751⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z37 : ¬Viable c11 r37 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r37 246 0xfcb73ceab5a66abeec56f16b29400f7c5a6030ab78a25bc792dc41806f635c6cd9c2c6bc71b532850fcbfbf161ee40bd6aa5d2f8deff7a8912734313fdfd6d713f3a904dc888829f6dd36f53f72863fbe9e135f4e76f1107b281e1bedcd186f8df9134ff4f602234bbce0f78cad55830f7707b6f118b3bf8b9d86d717bc2c97fd38705e66548a213fc4b22248822c9f6a547890 0x3fffffffbeffffffcffffffffefff7ffff1ffd67fcc02effdffc01b7e3e0ff [r35,r36] (by decide +kernel) (closed_cons z35 (closed_cons z36 (closed_nil _)))
private def r38 : St := ⟨1783,[43,73,127,991,1279,1783],0,⟨7838453621023638987340775424000,3926408867195045689814575534161⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z38 : ¬Viable c11 r38 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r38 161 0x1fca09f69fc5aeadd7871366dd919f2bdcf13bc9b3ff7210e1a8cca5b81bfd7a29b65dcb4ed1dd6278789a5821a98f3c77cba7fecdcebf1d376c9c7042a07839d91d40538fcc46e3e1f5e2ad7e25308464c69bd91e6f6ba1e38a9b2bb7631dd1 0x1bfffffffffffffffffffffffffffffffffffffff [r37] (by decide +kernel) (closed_cons z37 (closed_nil _))
private def r39 : St := ⟨1279,[43,73,127,223,991,1279],0,⟨4393752029721770732814336000,2202136212672487767703070967⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z39 : ¬Viable c11 r39 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r39 287 0xfffbc3950fe8aff35461db26aa307bdcc38cc3ce760796eb556a67ffd673cce40caf9aeead4eb69fcf5ce68dd13361b7ff0ca37164696f1b3fdb229fe10539cecb48cbfc2730f419609f2176f367980d13eaf5a9c42fd6f728adb6791522236ff0ff14d7ff4ea16898ca2bc3f6a343c84aa3448a696182d96bada78ec09cfe77fda307058feaa25fca9d579334cab3b3f2b17efb105154e390f141bab3febfb3863891c684b2 0x7fffffffffffffffffffffffff8f61feffffde9ffbbe0786f03fffffffffffffffffbf1d [r38] (by decide +kernel) (closed_cons z38 (closed_nil _))
private def r40 : St := ⟨991,[43,73,127,223,991],1,⟨3432618773220133385011200,1721764044309998254654473⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z40 : ¬Viable c11 r40 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r40 179 0x3ffeafffe20ffdfc3dfe57af4cbd4cf6a53784a50f4679ba72aa7598704d2f5547697ad652b6d5a8f3c3bca6b18d3b23827a64fc82b1cdf57b0a1529182916b1e35c0ae001a14e387f9301438f5f8b696cd3daaad650a812845cdcf3001036c31ef31d81d032 0x7fffffffffffffffffffffffffffffffffffffffffffd [r39] (by decide +kernel) (closed_cons z39 (closed_nil _))
private def r41 : St := ⟨6277,[127,1783,3967,5113,6277],0,⟨2574974659958082545774395469715688390656000,1289860422398985646959220886182693643181849⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z41 : ¬Viable c11 r41 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r41 253 0x361e79a6e4d49166b0d0042171545bda47be5603b75ad7266a3cc632b6e5235f402e1cf15212db91adadca765236a7499bacf11b46d6b06f05f7984058d09f5da76818b319fcbca80948db28f8d98f32a70b15e3106f85fed3b4c5a63fc509cd77b1ea360f16c055c9b691db52af26ff953cbb9aac68be52336ddfe645111f1e69691a78c11a3495b43f2d1f1aa8761a684a8edac98c3d 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r42 : St := ⟨7933,[43,73,127,1783,5113,7933],0,⟨3254197029644381477886915204957673095168000,1630151781247594892038792303662148904151921⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z42 : ¬Viable c11 r42 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r42 263 0x7f5ec99bb42fad0ef09e764a0dfdfeaccf33d5a564687bae110f3fde3ff22e5940dbc47f9e5b7f2dfde86ab24ed5d945ab3c59826447da9c1fca7f12d7ef6af7943cdffe808aa2cd4e7281c9929cae8d31580bea22794c4a7c5a584233b54cf98a79d5a6f308924e17f2bba4486337ea94e11a5a102322966012f7fba0c28029a16957fc5ef2853d9e3eed759a06c4e87bbf75f7a81447e9744ca8e39 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffff [] (by decide +kernel) (closed_nil _)
private def r43 : St := ⟨5113,[43,73,127,1783,3967,5113],0,⟨410158435800905152241859743503613952000,205489950995536983743702546787110664837⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z43 : ¬Viable c11 r43 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r43 326 0x3f2a8aa1411bd6bb5a8ebb639de0f35ef922399eb4592b0114087d0f0d29a467d3d88d1632b5b05eebad706d78f17bfbfd0a965195fc62c01ee99b1b72d0a227824b79cd3bd8f69e36590c7f93717a0a58da8eb5c470e6b0943c7f54c46430469f03587fe8314418ff29f26ca1551d62fa9457e76e97d45f934606b24af151a341f457c5cde8d6511e3c66cb7b7d6779133598a705c60b91366cdf2f6912f630c6238a5d2e828dc667d1ef04b082a5e6a65d9221b41b28da84216262a3587b5d950bb0f89 0x3e7ffffffffffffffffffffffffffffffffffffffffffffffeefeffbbcffffffffffffffffffffffff [r41,r42] (by decide +kernel) (closed_cons z41 (closed_cons z42 (closed_nil _)))
private def r44 : St := ⟨3967,[43,73,127,1783,2557,3967],0,⟨80203057450313874118470814138368000,40189702913267550116116281397831149⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z44 : ¬Viable c11 r44 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r44 21 0x7babdf1da5ef470f36a50d0a 0x1ffffd [r43] (by decide +kernel) (closed_cons z43 (closed_nil _))
private def r45 : St := ⟨2557,[31,43,73,127,1783,2557],0,⟨20212464075179907791953330176000,10131006532207600230934278144147⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z45 : ¬Viable c11 r45 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r45 36 0x7b557fe997a2caad37f2b477b1d1931e7b431426a03 0xffffffffd [r44] (by decide +kernel) (closed_cons z44 (closed_nil _))
private def r46 : St := ⟨1783,[31,43,73,127,1279,1783],0,⟨7901666956677055430787072000,3962067474465232784878481871⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z46 : ¬Viable c11 r46 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r46 3 0x39a1b 0x5 [r45] (by decide +kernel) (closed_cons z45 (closed_nil _))
private def r47 : St := ⟨1279,[31,43,73,127,223,1279],0,⟨4429185513832430174208000,2222135431556496233807337⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z47 : ¬Viable c11 r47 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r47 5 0x2bd350a 0x1d [r46] (by decide +kernel) (closed_cons z46 (closed_nil _))
private def r48 : St := ⟨223,[31,43,73,127,223],1,⟨3460301182681586073600,1737400650161451316503⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z48 : ¬Viable c11 r48 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r48 347 0x3d3a26750a1d1956e7831ca5eadfec4570a3b72b588d8fc7fa48e1f6ae06961f7eb3df6f9f2169f20299e3696135984c5e62d52e7564ed779b523ad7256bfa46670b10d1db4147589dbf18f96b6f97fb5bc8e5f5d812b00e92bbb61975c32014829315b4f977e439980887925fef62e43dfd148e46bbf93798ddf18d4806ffa6c2866c3dbd08119b191ec46b3ad6f9873cb7cf5ae9b44899baa35f39fdee6c54a35caaec43b739e4ffc8a4fb87614d4c03eecd376f925d8cfa766e77b89c1e2452fd5cff9a41974c810 0x7e7ffffffffffffffffffffffffffffffe7d9ff9fbfffffffffffffffffffffffffffffffffffffffffffff [r40,r47] (by decide +kernel) (closed_cons z40 (closed_cons z47 (closed_nil _)))
private def r49 : St := ⟨127,[7,31,43,73,127],1,⟨15447773136971366400,7791034305656732361⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z49 : ¬Viable c11 r49 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r49 14 0x7fedfdbdf5ea84b2 0x3ffd [r48] (by decide +kernel) (closed_cons z48 (closed_nil _))
private def r50 : St := ⟨73,[7,31,43,73],1,⟨120685727632588800,61346726816194743⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z50 : ¬Viable c11 r50 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r50 3 0x14a00 0x5 [r49] (by decide +kernel) (closed_cons z49 (closed_nil _))
private def r51 : St := ⟨43,[7,31,37,43],1,⟨1630888211251200,840366120769791⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z51 : ¬Viable c11 r51 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r51 5 0x1eda1413 0x19 [r34,r50] (by decide +kernel) (closed_cons z34 (closed_cons z50 (closed_nil _)))
private def r52 : St := ⟨37,[11,7,31,37],1,⟨37065641164800,19543398157437⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z52 : ¬Viable c11 r52 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r52 83 0x1e1fffa1073187f5e88401a61a205fae56914254e7caee7bc7851c0ee49045b0afb11dc0d2ced80fa16f20c71c6f20450a 0x7ffff7fffffd7cbe0fefc [r51] (by decide +kernel) (closed_cons z51 (closed_nil _))
private def r53 : St := ⟨31,[11,7,19,31],1,⟨975411609600,528199950201⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z53 : ¬Viable c11 r53 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r53 4 0x1ea504 0x8 [r52] (by decide +kernel) (closed_cons z52 (closed_nil _))
private def r54 : St := ⟨19,[11,7,19],1,⟨30481612800,17038708071⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z54 : ¬Viable c11 r54 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r54 2 0x1a08 0x0 [r53] (by decide +kernel) (closed_cons z53 (closed_nil _))
private def r55 : St := ⟨7,[11,7],2,⟨1524080640,896774109⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z55 : ¬Viable c11 r55 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r55 3 0xd0a18 0x0 [r31,r54] (by decide +kernel) (closed_cons z31 (closed_cons z54 (closed_nil _)))
private def r56 : St := ⟨3,[11],2,⟨190510080,128110587⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z56 : ¬Viable c11 r56 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r56 3 0x7d08b2 0x5 [r55] (by decide +kernel) (closed_cons z55 (closed_nil _))
private def r57 : St := ⟨9739,[37,367,1663,9739],0,⟨187284207388937962150428672000,93801559473475041473799448389⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z57 : ¬Viable c23 r57 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r57 7 0xf76285ba 0x7f [] (by decide +kernel) (closed_nil _)
private def r58 : St := ⟨11743,[37,487,1663,11743],1,⟨225817836917421707134972723200,113103163866620537224235231793⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z58 : ¬Viable c23 r58 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r58 7 0x1ea8de3b1 0x7f [] (by decide +kernel) (closed_nil _)
private def r59 : St := ⟨11839,[367,487,1663,11839],0,⟨227663759290043682942615552000,114027791621980800493717185489⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z59 : ¬Viable c23 r59 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r59 5 0x7ec02a 0x1f [] (by decide +kernel) (closed_nil _)
private def r60 : St := ⟨1663,[37,367,487,1663],1,⟨19228358048145581329612800,9631539118336075723770351⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z60 : ¬Viable c23 r60 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r60 400 0xfa142875cd771bbf6add4185c1c08fff388ffc7fdcfd2d9959e4d72cbb42f7577b5eeb3d1af7c9fd64a49c621dbb09b53dcdfdbbe5c6c3ff49ff6afda7834daf64314eda29d91f584cdc1d1fdd3f5aafd7bc4bffe32f31679312d7ba1a83a87964b2b17fd50c1dc0ee1b8fd579aad01d6d170a78876b5ef7ba5e7ba3b2fd7b3feeb9aace7ab5bc664c121580e1acbdc2b544557ca8ff70dd17bb8296f3293a47f3dc04c69de7b71e7b0dc6d1cdf56ad6ad37cf74477f5dbb96413a2bdb5f70648874e8964d2a7ba9f79cda76bc0cb1eb7b7ab5b899692da3e9f99e8ef62383616efd5a71 0x8ffffffffffffffffffff455affffe43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f8ded03f [r57,r58,r59] (by decide +kernel) (closed_cons z57 (closed_cons z58 (closed_cons z59 (closed_nil _))))
private def r61 : St := ⟨487,[13,37,367,487],1,⟨11555503634702873395200,5791665134297099052177⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z61 : ¬Viable c23 r61 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r61 54 0x1ffbf513fffd554cd6ba7775fc35402774049fb436c59b2efc58ffad28b2 0x3fffffffdfffdb [r60] (by decide +kernel) (closed_cons z60 (closed_nil _))
private def r62 : St := ⟨499423,[13,37,733,1279,8191,131071,499423],0,⟨363472396460222714553347380735827349579235328000,182027824732514704922432143754356750269570381987⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z62 : ¬Viable c23 r62 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r62 316 0x7f7fc497e2ffe4c0e1cdbf8fac9c69fd9cde7e07f216740212d8b012f9d2c1caf121c81b5a8bf2a49c6cb0845be5825ffca997fb8b3a43d1feb8237a9e530f57b5db321fa45cb2393d465fefd6f45de5fb8affe940f768e97fdca3e8b41261ca0d8e2c3faae1b4a4896cacd6f95cf2553e1905e23cfb8c69d465e0d6487bcd4ee49107deb7168a231ed2070db00c6413ee10a6bb9a750faaf22f2a584c74dd7dbe4f071d4b174bb4eb2bf7fddfb887c6e4b7ddc53c6dc 0xfffcbf73f9fefff37fff7ffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffc [] (by decide +kernel) (closed_nil _)
private def r63 : St := ⟨131071,[13,37,733,1279,8191,15607,131071],0,⟨727783199165884528083046430960120758272000,364476255063372541758053080763915058516669⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z63 : ¬Viable c23 r63 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r63 362 0xffd4bff32786bdc7cb543f37ab8589e654f386e5b0eef1638bb8fa8c95fe62cefeb6e98f8cf858b2fa2f03cbc7bfad8ccb725ad8b6329cc19d6795833a4f9adc2ec518efe71cd0447be995a5741acebbfc8d421e2485ad53d13378e1eb7fe279291f377ccdb7c63df7f72ae1e45960b809c92da7970afe95f64dc7b6ab76a2ce1842797085bd7df0eda70fd5df5b8bfdc8d7db863ef07deae4f34c2061b4cf4409b0d340012207e6eb2105827eae5c107ce638ef94af3fb0e51012b19b79eeed716576a1e61832f4ddd4f0e5e2ad367b0d91 0x9fffbffffffffffffffffffffffff65ffffffffdfffefffffcffbffe5fb3ffffdffffffffffffffffffffffffe [r62] (by decide +kernel) (closed_cons z62 (closed_nil _))
private def r64 : St := ⟨15607,[13,37,733,1279,8191,15607],0,⟨5552545159651828980125781486206976000,2780754362623101538540585490031471939⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z64 : ¬Viable c23 r64 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r64 96 0x7f6f12afca77dd32f7b69572aac5e881d4a95f90cfb8e9cf3dc160163419b945569a8bff4ddfc74bc7594baaa9d866fbabdd0fde3c6b2 0xe7fffff7ffffffffffffffbf [r63] (by decide +kernel) (closed_cons z63 (closed_nil _))
private def r65 : St := ⟨8191,[13,37,733,1279,1951,8191],0,⟨355749946159138197086480105472000,178173535120337126836713365158677⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z65 : ¬Viable c23 r65 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r65 175 0x2d4fcfe8b4bcecf95ffede3ea0d988b6e3bcd7c0d3e3aff8138b5abdd1a1fab41dbdabcd790033575fbd4b5f85449bcd7644e0b54ad33db12d0fe496e8375b5d9bddaf743e232e3f917d2023c5ab2229e0437f034f9291ad69f6febc4a600f35f9755a58c31 0x7ffff77bfdfffbffffffffffffffffffffffffffffff [r64] (by decide +kernel) (closed_cons z64 (closed_nil _))
private def r66 : St := ⟨1951,[13,37,733,1279,1951],0,⟨43426507099504174449033216000,21752354428071923676805440747⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z66 : ¬Viable c23 r66 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r66 31 0x1fc5c4a61aa761c1b5d54dd0a59f9c2ad5431 0x7ffffffd [r65] (by decide +kernel) (closed_cons z65 (closed_nil _))
private def r67 : St := ⟨1279,[13,37,61,733,1279],0,⟨22247186014090253303808000,11149335944680637456076597⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z67 : ¬Viable c23 r67 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r67 381 0x7afe5cffc1ff55fd7a2a87a1409d2553b82b20602688523615385a81430c9111df7786d7db374065577ab6dbfb4524c8a3e65aabe366caabda90f8d55e3d8c1d6bbfe9e62a5c20e67fb5ecd35b481c5ffaa662c08cfc545124b198791a71b492f5966f7ff4c495deffe037c76dc95be1f9e987fd714a5b6f6362702833cddb540757f44bb5863f67fdacf362025d95ff376f0fb68e6f4b0355bbaeeffeab445bdf461b2009adaff757b8fd469514a696ffcfb198879f1746fefe83a0e794fffd54d4c0653f2a1ccc2c3125aa2f3c23be80b50fdc31 0x1ffffffffffffffffffffffffffffffaf7dcecffffe3efe7ffffff89ce8fc7ff7fffbffffffffbdcd97ff5d6ffb9f9ef [r66] (by decide +kernel) (closed_cons z66 (closed_nil _))
private def r68 : St := ⟨733,[13,37,61,733],1,⟨17380614073508010393600,8717229041970787690443⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z68 : ¬Viable c23 r68 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r68 151 0x7fdf5550e7ae023257fcc988af68976fce61e7d96d6991a598d88e87ec6d67f9dc0ac8121febc2cebc4abf8714a1ed056ec960b196cd553ded025509b3b44ecd70ed17b342e55956ba316ff9697fafb41bb3844c836 0x7ffffffdf1fdfffffbfffffffffffff7ffffff [r67] (by decide +kernel) (closed_cons z67 (closed_nil _))
private def r69 : St := ⟨367,[13,37,61,367],1,⟨23679310726850150400,11892536210055644871⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z69 : ¬Viable c23 r69 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r69 28 0x7f7f5ecb215009ae98dfaa24c73ba1430 0xffffff9 [r61,r68] (by decide +kernel) (closed_cons z61 (closed_cons z68 (closed_nil _)))
private def r70 : St := ⟨61,[23,13,37,61],1,⟨64345953062092800,32404730817590313⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z70 : ¬Viable c23 r70 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r70 32 0x1edcff9b50f5ffebd4d87cc8b94ad9c781d1 0xfefff7ff [r69] (by decide +kernel) (closed_cons z69 (closed_nil _))
private def r71 : St := ⟨524287,[23,13,73,127,7933,131071,524287],1,⟨21267426532812408088767255751006617600,10650758100707094968903420176597911921⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z71 : ¬Viable c23 r71 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r71 368 0x15337edb49d81b94e66fff34df6e9b1ea15796b5a9a52ab4271dc7057495aac3e2ff3db64bd0f3b7cd558d6b69786a6ff51b46f7df8b78d5e365f4093b1af9c4f1872f2019f1a52f30557e1b0b3104dc5951a783ff6739367b5cb5ffec8119963c0812c16f39137bf76cbfd7fe55ff973dcabdff2fee9dd55efdcd9dfdcbddef770a50bdef22f15927473dd3525fbe0d8f6e7f5c7a21263f5228ff9797aaaaaaa30a3b24f7f3dfdffdbb98feb80381cbc58797e51ad1e15e9d1e4beab5ab8ec8afba9c2f9b71a9e6c6cb369b0645f20eb18756 0x77ec7fdfffff9fd9ebfdbfffffffffff7fff2feff7b7fc3fff075fffdde67feffffffffffffffffefcde3fff4eee [] (by decide +kernel) (closed_nil _)
private def r72 : St := ⟨131071,[23,13,73,127,7933,131071],1,⟨40564396920800033738646041395200,20314747649106491232671075530383⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z72 : ¬Viable c23 r72 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r72 104 0x7f5fffee150cfe8b3d8f1efe3edeeb5bb6fcfba8303ff937ad36b0f9275e71d7098ac31f3389d9bb7e7fedb4d37e3db7a3a336a3f8cd4a10f5b632 0xcfdffbfefffe7ffffdffffcfec [r71] (by decide +kernel) (closed_cons z71 (closed_nil _))
private def r73 : St := ⟨7933,[23,13,73,127,7933],1,⟨309481788031006116780441600,154990407100781189070588273⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z73 : ¬Viable c23 r73 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r73 74 0xf4ff8d4e7ffdffedbdb70fbf95bd54548022d06a343dbed79fdec85cf581cea2e89ba47ff7ef18f18b2 0x3f2dbcff4e5ffffd9e0 [r72] (by decide +kernel) (closed_cons z72 (closed_nil _))
private def r74 : St := ⟨81919,[23,13,73,127,3967,8191,81919],0,⟨26177175729076906067792756736000,13109584668314046718421228834949⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z74 : ¬Viable c23 r74 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r74 356 0xfffa7ede554f3e1a9160ae68d6da0d5be5708f3cf0e64380e9fe797f33dee49113e4403d2fbc6d990e7ffb4dcd479b9bf3f1ae2bf65c785714b97b6fafcffd2a9cb07d948f987cae19ffbd5ee42eb63ffbde1e1b7dbd4e5681e6f539b1fc711e7294da061e4206bc38f621b59c1af1c8f17d642d2caba28b00f5b736e6a9477f3e8adffa162c4d5da7489def14712f52b3a9d432dbb0e8ec87c666ec20ee7eacb753674b43056e8d9fff9a8f3046268f18fb6ffde7f63509f629feb3f7f17387bf284f8261af7b76f9e5a6468851 0x25ff9ffd128bffe3ef7fffffffffffffe7fefebfe6fffdffb7afbf89bffe89fe013fe67c0ffffffdffe3ffde0 [] (by decide +kernel) (closed_nil _)
private def r75 : St := ⟨94207,[13,73,127,3967,8191,94207],1,⟨30103752088438441977961670246400,15076046373220637449215794929797⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z75 : ¬Viable c23 r75 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r75 384 0x1f9cfe2e1ffd2e7dba1ef90920ed8dde1527c24e36fb9fb13693e4371ec5c5f1780aff288cffbb09b04be9fe2df9b841655c55002c8bcfdc3ed8c6ebd9c6035cdd7e0a0c7a916d505c62fe18eda6defbfab6bac0e03ef0efd815fad671f4f34ebf8d9c17cf588c37f205db1588c179cf370478952c9dde60e6b2b3bb61d1e955b63f1c9dab506f836bf928db63ff3f3b6f653fe3c07e8171e302da47ff89bfbb855fa03b9a82474ef1eb276b5beee4479a55132f8edcf353deabd47972ed07ff19db145cf8c41edec6fc23f045f1e2748e1946c5a3e3e5adec52b51 0xc3ff80ffffffffdfffffffffffffffffece6fbffff7fffffd9ffdfff5bfff1df77efffefefe3b69bf79bfdffffeef7f0 [] (by decide +kernel) (closed_nil _)
private def r76 : St := ⟨103141,[23,73,127,8191,103141],1,⟨32958572498150027412649908633600,16505763892071181198313992642311⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z76 : ¬Viable c23 r76 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r76 124 0x1fd7b557f6f665115296dd6f4ec81576bbff5fabb48c1e9666d7ff3e21b9c9ee55361d5688fe173fb3b54e49eda30a2d58feb726ba2f0d1d46c2f1fcffcf4f96a1b827232 0xd9fffffffc4fbfff37ff0b77b46befd [] (by decide +kernel) (closed_nil _)
private def r77 : St := ⟨262111,[23,13,73,127,126943,262111],1,⟨10632415205704738443303991202178662400,5324738639226211443360771765212506683⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z77 : ¬Viable c23 r77 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r77 117 0x7ffffd8b0d355051abdc262f50fffff7d7ae9e9e8c3b37442e95721afce71472bf90b623e2fa9febe8fede49607fffd7ff6ed7deb0586b7b64f2a3ff6c64c1ccd92 0x1fbf1fedffdaf1f7c77fe7fffffffc [] (by decide +kernel) (closed_nil _)
private def r78 : St := ⟨126943,[23,13,73,127,8191,126943],1,⟨40564396920800033738646041395200,20314823258948351817973193666853⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z78 : ¬Viable c23 r78 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r78 360 0xffff55fffffa575eafaefd2bf7c1be557ebd4868dc3c616b89a05ac7543fb207a97865bdbdf711f251fefb71bef5afffa2fd53aa7f3bb947cc1adc629df454b09ce8f3ba679357ff7b04f18ee5a521f857621d826e4e8d55554d2d2e53a65469accdc642b901931fe160b79e8322ee5ee8d63ebdbcbdf93979bb9135dee32d8f97fa8f15e477d57e73325c41fe436156527fa90a297f5dfe12c7f77bbe6471cb0deec647f6a558d6e4424177f6ffff70ba816250b8d4e42c1fea9677bfd5abf35e5f34b89972c08cb2 0xd8ffffffeff87f231fd97f7fffffdf872fefb6ffffffdbfba5ff1f07fc2021b2ff383cdc1efffff8cffffffff4 [r77] (by decide +kernel) (closed_cons z77 (closed_nil _))
private def r79 : St := ⟨851863,[23,127,3967,131071,149503,851863],1,⟨5334157671284830942884650193595206834585600,2671348606626882320332554994270465153310349⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z79 : ¬Viable c23 r79 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r79 42 0x3fbaf243dc6a2a7c88425f13374d1cb532d025d13679bd61d1 0x3fefffffff9 [] (by decide +kernel) (closed_nil _)
private def r80 : St := ⟨942079,[13,127,3967,8191,131071,149503,942079],0,⟨5899067525994775615207088519273231941632000,2954256052889310451864411385923940282845317⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z80 : ¬Viable c23 r80 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r80 41 0x52bece47cc8366de66099abe8cf32de498fd45dcd1158dac6b 0x1ffffcfbfe5 [] (by decide +kernel) (closed_nil _)
private def r81 : St := ⟨1048447,[23,13,127,3967,131071,149503,1048447],1,⟨6565117133889022698934954084424869950259200,3287814393361532180768159065574964963371781⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z81 : ¬Viable c23 r81 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r81 347 0x3ff708bd722f113fffd7fffe59956b1f2cab2042b28553464337bc3b0293bffebdabf8914b089517770fa1e631bb7e2fd13a8ed5f5fead205e26bc3fb6d520051a4fdb14487fff1f7a04635a002eca3fc72d0678b04647f47f88523191fffebfaffed037862ce37f7827a12ddc7ece6b8ec38026ff73300dab221fafcf42883dbd3f3cd350d20b076c1a720c747f35a80b1846e5ee89b8b5416ffe2ce7ff4a0a56d137b7921f221fa3bbe8fa3e056da0eded3a29c9c760dec1658335a8f4ad3464a757890 0x4feddbf67ffffffffffffef7fffdfeb3f7ffffff6c7dbfffff892ff3fddffffffff9a3ce9b0dfff8fbfefff [] (by decide +kernel) (closed_nil _)
private def r82 : St := ⟨1224703,[127,3967,8191,131071,149503,1224703],1,⟨7668787783793208299769215075055201524121600,3840533809523083709890253596115832574785669⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z82 : ¬Viable c23 r82 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r82 22 0x1ff69b4878d6e6cec9f8d990ec3 0x3fffff [] (by decide +kernel) (closed_nil _)
private def r83 : St := ⟨1310719,[23,13,127,3967,8191,131071,149503,1310719],0,⟨8207398297036209551592470983336670527488000,4110270518063797310158988181826408489724037⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z83 : ¬Viable c23 r83 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r83 16 0x7afa103c82118c4697b 0xbffc [] (by decide +kernel) (closed_nil _)
private def r84 : St := ⟨149503,[23,13,127,3967,8191,131071,149503],1,⟨6261747968319862023614861284894310400,3135889933741555062648049034023622523⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z84 : ¬Viable c23 r84 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r84 399 0x1fffea1a142850e9962f12764a09e0b9ffffffdfff7ff9ffa3b783cd2fff3fc2d6f313f9bffd4749bbf8fa409ebdc44f1c1798009337c8c8dd2219f2b7fdffb4396a53d158fa9980be53ffe9b6be00f8015456c0be5aabadd15238ebe12db85667ff44f3a9fefffe7ca247b8ffd3f1619947ff26961a9e3d4a7fc7cb01463feefe0b05fb3dc619fc1b9fd551edbdbb2594f5f14dadf30d30444cc53e67f88d81b6d3f6ff3fb5386e51d1a365e437c39c68b5df7f15908c5d1218cd6a923d99b67679ef06c62bc87f147449e2676d86eaf97ddb46318135a5dbf89fe3e61c7b4c2bc65f2594b2 0x690fedf7f47fc99b9fdffffffb93fd7fbfffffffffdbebffffbffbff9abfeff7bff60594fffe7fff791f7ac9f7fffff9cefd [r79,r80,r81,r82,r83] (by decide +kernel) (closed_cons z79 (closed_cons z80 (closed_cons z81 (closed_cons z82 (closed_cons z83 (closed_nil _))))))
private def r85 : St := ⟨1048573,[23,13,73,127,3967,131071,524221,1048573],1,⟨3163835690478584477398137561144616486789588940803276800,1584449221376119365520704373356078161152140945565419021⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z85 : ¬Viable c23 r85 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r85 252 0x7fffffde1cffff377a88cd55b61740008fbf97fe1bbf1dfa17daf16d80bd3e683a7d3f6bc2401772bb095b0e5e3fed40f03f47bcecbeeb4ae58f6fef221bf9380907913bc8beef353b1d467faecbe57a8ef8d5c095febc405efcc54f77b914344760e715c58a1fc15125134050aaa353c1e7de4e0a5945f2767c8643f5a6a4c879de35ac8f7cb518263b40b8a68a8b2 0xaf9ffffe3fffffffffff9fffa67fffbffffffefffffefe7b3d8fbf8fffdfffe [] (by decide +kernel) (closed_nil _)
private def r86 : St := ⟨1310719,[23,13,73,127,3967,131071,524221,524287,1310719],0,⟨3954802156284716430328509827769400844923534263189504000,1980565682115490098119951701541910206830781479239462063⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z86 : ¬Viable c23 r86 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r86 289 0x1ff3c5c5f893bdc817215e40a896a5bdbfb9eafebfbc6efe2335bd13e6882ab14511b004689defb9066f30b018fdca7b4ef81b557a1bff53cdcdff3cdf93cee089ddbe4ddd32f68bb4b2b07a2123fee59229607ff10766ca7ffd34d5035718a57be280681d1f452a395e48d2c2f42b8edad5f53b4edf1d693e4a1f3ba11debf39a289c95bf9c7b38f7fdbb8b2f9c6d471b100efa9610eded5f82b02b32b7e2eb46c3c438b2ff72094b2 0xeb7e79ccab77ffb5cf3befbb3fffffff9ffcdaf7ffffffd67e5fe27ff7fa98be7fffffec [] (by decide +kernel) (closed_nil _)
private def r87 : St := ⟨2031103,[23,13,73,127,131071,524221,524287,2031103],1,⟨6128398497649011749653593158891098887426429852372172800,3069103979298246446997204023789140499851318821828102831⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z87 : ¬Viable c23 r87 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r87 132 0xfff894dfb9fdec8fb80fd7ff2b8ed6b4d79cae38c46d18c3728e99df4da61364a75c4bdd3de777de7578e62393607fb73cc7ab72de14e46a383efad3be81e63e6ee8d11fda5fe7d96d9962890 0xf7ffbfffffff77fffffffdffffffffffe [] (by decide +kernel) (closed_nil _)
private def r88 : St := ⟨524287,[23,13,73,127,3967,131071,524221,524287],1,⟨3017274594333432335150535452094574619234874163200,1511052851233170571358126113638323856471739159377⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z88 : ¬Viable c23 r88 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r88 351 0xffff2045fd7e4d0a1fb7b9deccac1effee6b3ff0ec44723ea907eb88969fcff9cfa4de762f956a57a9366c78c366f7727f4a26a5652e61abee2d83201126f277d7cb7be47fc880d63ef77dc612291f91cd7b4f0d909aca681795b6ae23418840d6561ef3b568a9ec58610fea4685dc0529fa0bf444211665444b114222759192a0ba908e2c284f59308f3c47f963ff5c363ee1e6dfafebd17f23fcfffb62795bf7dc2b5e81febd98ff07ac7fe7adcf5e4f6871b4ab76a20e63ecca7bbd79564961faad6c0096acb4b2 0x2bf87fffdffe7ffffffff73ba78feffcfffffbffcfbeffffdffd5e69e827e3ffddfef7fd9efeb7f5f9de9ffe [r85,r86,r87] (by decide +kernel) (closed_cons z85 (closed_cons z86 (closed_cons z87 (closed_nil _))))
private def r89 : St := ⟨524221,[23,13,73,127,3967,131071,524221],1,⟨5754994572321762724209853080929898489446400,2882110087095752081127562029267030951505071⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z89 : ¬Viable c23 r89 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r89 25 0x7f33783ffd5cf28b0b3718acaa16 0xf9ff78 [r88] (by decide +kernel) (closed_cons z88 (closed_nil _))
private def r90 : St := ⟨262111,[23,13,73,127,3967,131071,262111],1,⟨10978163015519689605186072085738291200,5497891322735548711569284765904133851⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z90 : ¬Viable c23 r90 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r90 342 0x3ffffade337a83f0fe362fa109ac35ec1e8c92a581a5bfc8ad353e560cb06539c503922e9996d3b4f40fcaa89bddd44975c5d5b302ceb1e3cc0f756a0bffeb43fffa1732dfbbd37540a6cc19b7f31983a2e89766f03978ffc884e432d288d2d64e63e999c7c7dcc4e891ffbfe4d7579a1e8ba9f067486b4107a9deedbea3223ffa5a8abf5bbf1ad1c41dbcd355283122987fedded1c7d33c9175afd9b038e9915fc56f95bbd6bb3083e5dd586dd2b8e8d02162ca9d135e259a71e9faf67ba60afa9617851 0x3f7f97f9ffdbe03ffe6ffdffb81dbfecfffffffdfffffebffffffffd7ffe3ffffeffffff3ffeffd416fff8 [r89] (by decide +kernel) (closed_cons z89 (closed_nil _))
private def r91 : St := ⟨412567,[23,73,127,8191,131071,412567],1,⟨17279784057910081572123395297692876800,8653770842685110984605778116961023347⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z91 : ¬Viable c23 r91 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r91 119 0x1fd7f27fa5a5aeaf0ab7a0913bcaddd6e912b29dd6347be83fd7ac4e42e884090fada1404dbc66be1634c3b741d07dab5ee3be410516f63bfab7b1702e55905b331d5b88 0x69fcfffffffffffffffffffffffffe [] (by decide +kernel) (closed_nil _)
private def r92 : St := ⟨524287,[23,13,73,127,3967,8191,131071,524287],1,⟨21959006573834036685553486149766348800,10997146048517813549765273498867199867⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z92 : ¬Viable c23 r92 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r92 18 0x7feabfffffecaf4a 0x185ef [] (by decide +kernel) (closed_nil _)
private def r93 : St := ⟨131071,[23,13,73,127,3967,8191,131071],1,⟨41883481166523049708468410777600,20975431487940409641599493214341⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z93 : ¬Viable c23 r93 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r93 390 0x7d0fedcc5375726ef57506fecc68c6817b0211af1ff2161764432506cde59794cfe9d6948b79c934e3755d6a2febfda89efa262385a3f7072636665992c7091030ed26c70bc029ab02c5c5027f0f57b55c87c050041cb243aa1d0a15af43c590f721cefb8e6ee78835c9ed4f78f5bfbbd8f2a9ac5b4278974e372293e5cbb9a80e478a60fc9bc6bd3e9f269af75da48b3b4b6f873cec8d34f0fc7dbf892b39e09924133c5dd1796a23240ac516f3c75cff9aebf9ac79583e69764faa2c5c3e9d632e89c3e79296af69fd9ee4f63fabfd7d2bc02265c8863f39e789c31307017ffee09a542b2 0x2fffeffefffff33d65e93ff9ffffd81fffffff28bffc73fffffc61fc7fff7fef8d7dc1007d835bf96ffff716bff03f79e0 [r84,r90,r91,r92] (by decide +kernel) (closed_cons z84 (closed_cons z90 (closed_cons z91 (closed_cons z92 (closed_nil _)))))
private def r94 : St := ⟨149503,[23,13,127,3967,8191,149503],1,⟨47773345705565353573721781043200,23925124045300295737791342356613⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z94 : ¬Viable c23 r94 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r94 144 0x7f4f477b16abfcb7bfb6bffffe14c29fc23487fb7afe27001c8f4d3ea1ed472e9ec4874424a9205fcd5b955dda8b38c9ac90cdf7910e7db5daaf3e0e32eab974a06cc9fca8173d59f747dc4ef99fdb69f030 0xdff6efd9ffbfe6effedfdf7fff7bcbffffc5 [] (by decide +kernel) (closed_nil _)
private def r95 : St := ⟨8191,[23,13,73,127,3967,8191],1,⟨319545602161583326022860800,160031063224820209211797371⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z95 : ¬Viable c23 r95 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r95 365 0xffffe8bff45fd7bbfe579d0bc95fe05ea51dab6a142850a1439bbda9caf682bf7f5ed7b8dfbcb888ad3df6d703f523d9ae74c086c9a99b5eb9a85f8dbdf6e7b728fca6efffaaa95e76da349322bffeecd01792b87e66bf5feaeeaf994726976ed457945d4bb7ae61efdbddec97f37b96186429e1fb51443530baa9e01540d367a6e9cdd505faaff1a8f1d4db3d83ffd0b5dfa152c3b976c32fffea3fe7d39bdc9fca84f841874655a0ee5ecca15f07a7f0f55cc14a98f961f92d6a42e98adbbf45af15e4c80b6b490c7a7bca0b2 0x14d6fffdf9807ffffedffffffffff7ffffffffffffffdffffff7fedf7fffda43fbffffedb7ffffcedff3ffda6f9e [r74,r75,r76,r78,r93,r94] (by decide +kernel) (closed_cons z74 (closed_cons z75 (closed_cons z76 (closed_cons z78 (closed_cons z93 (closed_cons z94 (closed_nil _)))))))
private def r96 : St := ⟨81919,[23,13,127,3967,9343,81919],0,⟨29858341065978345983576113152000,14953345080705425282652855695877⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z96 : ¬Viable c23 r96 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r96 387 0x7e3f312f093bffd54cb9bc3af0a0f1da49cd3e17ff0333e7fd4477fed911b3f75eacfdee9b2f3e225820cbc1d968bfba84963ac6eca91d96962fa57356a6aa00fc50ddad3c48087c66c4b607bfe29430e17d0a70d1245bee4a012dc65cdd1947575eec337e8944ee24b7124b027d1dca25925f22224febfa553f97d71b8d65502e50d1e4cbb152917362333bcb2dbdccda4be6c64301fdf0d3c8ded7f26e6e91afe2c86ac1155849ce1efbb3423bbe4a33a99783a3d94d5af78d1a3b1a044acdf73722c60fb67a11f5cf62ca7a56d65b12be1ef59c6c5da4c94c6976b3d22b5f609 0x57fff1c0ffdcb8ece3961701fffe7f1e03bffffffcc7dbed781fffffff0fffff8ffdfdff3ffffe7fa07ffff5ffc7bc3de [] (by decide +kernel) (closed_nil _)
private def r97 : St := ⟨9343,[23,13,127,3967,9343],1,⟨364481702465555981244825600,182538178941459554958591483⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z97 : ¬Viable c23 r97 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r97 234 0x1e9ffa407a1bfbf9ddd6775945d251ebfef1ba9b5f4afdaec27fed996edaba9f7b02311f28a922d985e75543fdac1fa2270b2f846ca62613af71945e8c5c25f5ea6a34d7f2a5b87fbcd4fadbb27055cfc57e2de653ecfa969646388fe78bbe77f54f7579dec8483350b4f47bef55c73fdd140bc9c9bc936c6a9e30e9cca91c26608bb11b7a9d1 0x47fffffffffffffffff7fffffffffffffffffffffffffffffffffffffe [r96] (by decide +kernel) (closed_cons z96 (closed_nil _))
private def r98 : St := ⟨3967,[23,13,73,127,3967],1,⟨39007031513865152102400,19537426837360543182981⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z98 : ¬Viable c23 r98 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r98 109 0x3f817e4d4b0faeead7ef284189766aa16d5845b5f1f15faefbd33d6ed998c4be917b5d9848516d95673ae7ea8d0a1438bfed6b2b9f2b9a9b9111aa8385851 0x1ff7ffffffffffffffffc3fffffe [r73,r95,r97] (by decide +kernel) (closed_cons z73 (closed_cons z95 (closed_cons z97 (closed_nil _))))
private def r99 : St := ⟨74167,[23,31,4159,8191,74167],0,⟨24846835231819682065969840128000,12443476243888582066812884089389⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z99 : ¬Viable c23 r99 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r99 248 0x3fad2f0d2f0d2e5506955acb539179d542e2ee5cbaeaf2c8ffff4affaabc056d798f8b9835d695ffecd50c3c211f81fec16634cf1fb54d8b7fb7801550503fbde1b342e0b33164ef348c7d4730fd7bd4f3ffd6ba529be7842e2795ff9e977b5e7aedf5507bdfe7a5d88681ef18724e8fea96217dea79f05ae8a4ac484c11b31222f49bdd2a8169bc5fc630 0xffffffffffffffffdffed6feffffffffffffff4ffffffffffe7fffffffffff [] (by decide +kernel) (closed_nil _)
private def r100 : St := ⟨253951,[73,127,4159,8191,94207,131071,253951],0,⟨1050518874492220315036878777404822126592000,526102935124733390073935894576867940170949⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z100 : ¬Viable c23 r100 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r100 292 0x1ff295128959dfaa7fe97b57083442528d882de11179fd13565fc2ced6a3bc72c6b94ce6f3c3dca207b94edb3026623698d927cdcbe77da76ae10b3264f4f74479e32e97bd6b4263cebbf4eefde5a2c60e556238febf29e14aaaf6137725160b1a135093e43c9b13c2161bab162a7e82e9b4a0d8f21850a1333834bba771d223d2dfc9121faaa7ea5576bef5bc45753a20653a63e2df9715f3810fd5473bd62d5fbd67e88dba28b 0xffffffffffffffffffffffffffffffffffffffffffffffffff4dffdbdfffffff6fdffffff [] (by decide +kernel) (closed_nil _)
private def r101 : St := ⟨131071,[31,73,127,4159,8191,94207,131071],0,⟨4136682816013342344367749722013696000,2071671051205679009233812407026819899⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z101 : ¬Viable c23 r101 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r101 185 0x1edecfc2483766d77fa1f1e15d1a5def418e2b3bfe95125f2e87cd2fea8a16eab1e889ead03c1ee27e8fe05e7ed81688f2dd1e9d0288bc117144b42fa9ba1a33df50b074eb03c7a777d5a723a45614268c5b7471c52e523a2d7ecee7bde89329fe6ce10f3ec614f9cdd14c7b2 0x17ff77ffc7fdffeffffffe57fffffffffffeb9ff7e0fb81 [r100] (by decide +kernel) (closed_cons z100 (closed_nil _))
private def r102 : St := ⟨94207,[31,73,127,4159,8191,94207],0,⟨31560385254008044009153363968000,15805716376663632758076251856069⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z102 : ¬Viable c23 r102 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r102 117 0xfebfa655697ff4abf9f2a56bf74b4bd7f45c75a9c9c407295c9cd539bddbd9203d4ad1fab69a1503579e719d2f45fbbc06f34b9bbbec34e8fee5a6bdf2d3c41f2a18 0x1ffffffffffff7ffffb3fffffffffd [r101] (by decide +kernel) (closed_cons z101 (closed_nil _))
private def r103 : St := ⟨131071,[23,31,73,127,4159,8191,131071],0,⟨43910101222967713404039462912000,21990627567013905646436171484357⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z103 : ¬Viable c23 r103 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r103 344 0xe7af62f5fd435d14ab5e54e7a4ed84c6aea593e056748b613517519784dbfaada9b48dbd0ad09a1835b210386d2c5355d23fededcdabfabdc4a15e55bd793f094f34bc2c87fee57e7e7d3767f5cf983ffd2acecda2aa810aa1e4f963ce89d5c85da5d35cf77fde158b9f6d45cb5871ffbcf5af1179063eef7f5e1ba9725baf768996086c8874aa41df2533de382a63adbc6d5b5d8e7d8b53e5d7fdaba54a5a73da429ff51b4a76397e145372e75035495b3288096e5078e78e57fd4642c15a6cde634b1a 0x31f7fffffffffffffbff7bb9ff3ffe997cdffefbd604176eb01f62fa0c0fff181ff87fffeff77ff3f1f398 [] (by decide +kernel) (closed_nil _)
private def r104 : St := ⟨8191,[23,31,73,127,4159,8191],0,⟨335007486137143809540096000,167776453731289954653860667⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z104 : ¬Viable c23 r104 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r104 201 0x7fe7eae5386945466aad88aa14287cafe2f57ea08839a6e13e845ad74cc68b7e64541ef45dc7667b03d64f0acebf40966d61ca27ec6afe1c28d1e1bb561e3b1e156cfd0ad6c2c1ccafd6b80c61e3fb541d5daf7c0902236a5294b4e0f1c7feccb77dc71b32aad23975189a8bceeb5d0526504698d1 0x18dffd13dffd0f3e7fffdff33cfd97efffffffffcffffbffffe [r99,r102,r103] (by decide +kernel) (closed_cons z99 (closed_cons z102 (closed_cons z103 (closed_nil _))))
private def r105 : St := ⟨4159,[23,31,73,127,4159],0,⟨40894468522600562688000,20483024506322787773637⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z105 : ¬Viable c23 r105 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r105 96 0x43c4a9daa9dc45fc2e28fe67b8d5ac8c4bcb525502abc3897a68cfb6b925eacfaffea468dca82b42bdc723edab76d55192ac9ff948e38 0xffffa7fffffeffff9fffffff [r104] (by decide +kernel) (closed_cons z104 (closed_nil _))
private def r106 : St := ⟨63487,[73,127,4783,8191,63487],1,⟨24459298571856234107093857075200,12249751441062200719970537703573⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z106 : ¬Viable c23 r106 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r106 28 0x7a329fcddf6c06e4cdeed0616072bd971bd 0xfffffff [] (by decide +kernel) (closed_nil _)
private def r107 : St := ⟨8191,[31,73,127,4783,8191],1,⟨385258609057715380971110400,192948972877316627340566379⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z107 : ¬Viable c23 r107 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r107 390 0x3d6d0fd799eb48ef32b41e1cc0a9c4d053a1e2d467a3b89799e08c065e140ec5c251b9caf10ccb107d4020aa7b2beaba3b4bb7b55799b7f1a1412a7357fa97990fc21562e4d2bbb987bc5f73bdcddcc0ee6e935fbb1f6ff9e06e69c61db3e49f391aa9f90abea519ffbaa8df4690ef361e38fee85eafbf0477988cfe4a7660a0d8eea1993fdfe1fa18295e3059978ff6a38a58d65ff79ffe1cfca7adebcde79eb77540a137dd608d87f6e51fd7daaeba33b1b6beff617fb7e77d21900278846cc61f204beb6ea43e49f6fee9bee91d4b97173adb46eeb4430e115bef1087c235951 0x37ffffffffffffffffffff7ee73ffffffffefabffe7eefffd4bef7fefefebdb07fffffffffffffffffffffffffffffffff [r106] (by decide +kernel) (closed_cons z106 (closed_nil _))
private def r108 : St := ⟨4783,[31,73,127,4783],1,⟨47028638800990647091200,23556216930450082693269⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z108 : ¬Viable c23 r108 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r108 58 0x1edff8ab09ffd970b269166927433dfda0ea69351abae4f5ca34aa72fd802e9d592 0x3fffff7ffffffff [r107] (by decide +kernel) (closed_cons z107 (closed_nil _))
private def r109 : St := ⟨4194271,[23,13,73,127,5119,16381,253951,4194271],0,⟨943009827787362294983126977314687264931971072000,472259450955834504445053582494450347876854968337⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z109 : ¬Viable c23 r109 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r109 281 0x7a7ffe55e57ebfaaf5ee1044a6e962398044317f6f51dbf9a86b5a94b5113bba95d76aa22f6a9d4ad332de78e42a84c87bda5a33f1ab58e31067faaa7f288a9f34adb70769371980b2158ac68fed1e557f72bc9cdc3db9b792e8cbe0b66473d3fb686ada20e2fbec5787f8f392fbc79da59bf3cff14fca82365ae6ff5eabd147919910a3dee6b84bc5d689b84879c94c911e46d1e46dcd263b79ef7a8dce799832 0x1ef6c9fa62f3fa7f3ff684fbd7f7fa7ff1c23eff9f9ffbf3cfcfdf78ff5fffffc0527fc [] (by decide +kernel) (closed_nil _)
private def r110 : St := ⟨253951,[23,13,73,127,5119,16381,131071,253951],0,⟨224832778557843243114210756315920203776000,112596313150922890877831590399011019525647⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z110 : ¬Viable c23 r110 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r110 344 0x7ffdff392c0f67fd7f2d1d7dbc45efa9bfae85fff932fa6563fc1b6d6303a1f872b9cf27ee553216f24241f6aa6eb9365ca2157f2729c0786318e3fd7bf028b1c07eeab306db27894f36302fa519851ff79f334d1e4db2279d4d9493fff4fe83cd1d8a41c50f10245a44972b24448755ea3284f55bfa1339e53085956f70ca644312d437732155ada8b1b3a8cf7f398fdb1f9674fb7bedeee1874b1e5371cd47ffee83626d052f0af542b7afef2dcb2a3f3f09d98292e7f3c8bf456882a9d7ae1be49da890 0x7fd567fcfeeefc14ffffffd9fffff7ffffdfefbffbffffff8031f3ffffd4e476fef37e3f05ffc803ecd7e0 [r109] (by decide +kernel) (closed_cons z109 (closed_nil _))
private def r111 : St := ⟨524287,[23,13,31,73,127,5119,16381,131071,524287],0,⟨464170897667805405139015754974803001344000,232457376552791324663677997076311140314639⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z111 : ¬Viable c23 r111 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r111 200 0x7bfeffd0dfbffdaaadcaccb1c70fff6fe56f39bbe5fb438b5b8a397eadcb40ba38c74cb6be37fafeabbe8b6d90ea53d548a3a77f6bcabddb24b6d7cebb78c62df9e9cfcd546ac685e84581e25f289ffca75b33f54305642a49f5d9947faaf2c28edbcf92c65f8189e0658f0ffe92da58 0x6a53fc7fffffffbded9f7fffffed17ffffff7fffffffffe270 [] (by decide +kernel) (closed_nil _)
private def r112 : St := ⟨131071,[23,13,31,73,127,5119,16381,131071],0,⟨885335727058039484289199361753088000,443378105031769478670419058790912497⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z112 : ¬Viable c23 r112 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r112 230 0x3c0daa1c5ce95afffee557fee557fcf6f177bf7a4685e7c0e7f78c410f60822cb68ec394673b8b9e3dd72981c548d3ce459eee793deee7a1cf6bf73f3e87e3f6fca3f037a5ad583afa8e135cb2fdbfaf2f90ada209567b951281271ff8bb7febf9804af67eaf6dadbaeaeff1317f54a8ed19d3d83ec578f198be961fc6ed2c909431 0x15e07ff2e4f8fdfff3ffb8bf7efffdfff17ffe7ffd7f1bfb3fcef1ff84 [r110,r111] (by decide +kernel) (closed_cons z110 (closed_cons z111 (closed_nil _)))
private def r113 : St := ⟨16381,[23,13,31,73,127,5119,16381],0,⟨6754575554336849092782587904000,3382732298004665247617085845007⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z113 : ¬Viable c23 r113 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r113 63 0x7f6b7f6af6d2b7a7474bd5f3c7dcd299e86990813e7ad6bc48e3e28708b3f9175985f28b2 0x2a07fae9cf7ccffc [r112] (by decide +kernel) (closed_cons z112 (closed_nil _))
private def r114 : St := ⟨262111,[23,13,31,5119,18541,131071,262111],0,⟨262654320817762689883045353050012123136000,131538302755978064163527620664394637156287⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z114 : ¬Viable c23 r114 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r114 35 0x3d03956efbd2dda52e7d4fe1667cdad2c3996c15ab 0x57fcffff7 [] (by decide +kernel) (closed_nil _)
private def r115 : St := ⟨131071,[23,13,31,5119,8191,18541,131071],0,⟨1002069042309252113154091964694528000,501841978230513271718957314513296417⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z115 : ¬Viable c23 r115 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r115 368 0xfa1ffa664394b73c6b7ffde4af915ca936788862128bdef9d2ddf567f17328ced5bbeaffab18a8a34e02f96e358a3b67855ece057b667cb203bced76ef2af7616fb8db1d3217d00125b7a7bdcd24dc3dbba58d38a0e2b0ef75ecb4866cc60eeb7ff47ee7a4bc2563dad6b1bc49c9131a246f6af2af87723d805bed7daed3cf9544f2572c5651776ee5beda9bb5d71afb3ce3093b7e2f449eedcb4b30c0ad8d24ce7fd7d95381909682ca22601866f3dbae564402df495ecf82436fbd4dd6c87687b90f237452a598594b73d22cf20d49cb1d57372a8b5b0 0xbefe27dfff3fffffffffffffffffffffbfffffffffb497ff7fffc7ffffe87fecd8f23fffffff97fffd7f7ffffffe [r114] (by decide +kernel) (closed_cons z114 (closed_nil _))
private def r116 : St := ⟨18541,[23,13,31,5119,8191,18541],0,⟨7645180071329132943375335424000,3828779655534124800443708482527⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z116 : ¬Viable c23 r116 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r116 229 0x1fff556a17a287323bd45a96bdbc50d2bff7f861f7815f079ce738ff9ea56f2616cfadda5eb7bec6f7d689295843bc5721b9af81a0f69a5b71fc0ed4ac6cef1da5c4d3c6f5a06b4e5a30262e6eeb69d1f95af86682933fe4735c970953c435b94f8bb486e3b7902a6add7bc550dcf33fb57c880e1cd6987fd3367ffb6fe3ca2acee08f78b7810 0x1ffd7f33ffffffffffffffffffffcbfb9c7ffffffffffffe9f938f4fbe [r115] (by decide +kernel) (closed_cons z115 (closed_nil _))
private def r117 : St := ⟨8191,[23,13,31,73,127,5119,8191],0,⟨412316906014946227126272000,206503406263638681864177147⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z117 : ¬Viable c23 r117 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r117 244 0x1fd7f5e6ff49ebff4dc84dc84959cf3df20781f4d594a1ec38e17ff7afe3a55eb4ab48dc73556d329bd7f57a2a72d856a5fc3358f102fc2d08abafd3d4b4bee7d777003b257e9cd7b42bb75222b63289c44b04af857665c297b2c2131f5e67989bfad561308e364f096f1d2ab5b4b0a6cd4a6dde6d5f14060d82cb11a3d5aa546f4e34eb601e2d5aa591a142b2 0xdcffffffffffbfffffbffffffffffffffffffffffffffffffffff7ffffdf0 [r113,r116] (by decide +kernel) (closed_cons z113 (closed_cons z116 (closed_nil _)))
private def r118 : St := ⟨5119,[23,13,31,73,127,5119],0,⟨50331653566277615616000,25211012851134010726917⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z118 : ¬Viable c23 r118 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r118 35 0x3feca83588be1202b5cdb5a755c9a1b37a6323685cb0 0x27fffdffe [r117] (by decide +kernel) (closed_cons z117 (closed_nil _))
private def r119 : St := ⟨16381,[23,13,31,127,5839,16381],0,⟨7704437741665468496455139328000,3858521955078968622941231539167⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z119 : ¬Viable c23 r119 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r119 95 0x1ff3ff5a652735cf88442671767f657fe9fa13f127455ac2b207ca7e99a3e50a81ed96fd2dc628d14a7f96c5d113f3202a34ef0d90 0x2fcfbfffffffefbfffbdfffe [] (by decide +kernel) (closed_nil _)
private def r120 : St := ⟨8191,[23,13,31,127,5839,8191],0,⟨470298970923298040315904000,235548620662900227271914507⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z120 : ¬Viable c23 r120 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r120 377 0x1f43fe8bd7215c8697e6baa2857f3ff3fa55399cfa5e6ed183317c4581fcfe237e8688fb76b5f32d7b7f9edefe7402667b048265287b8ff4036db5a5ede56e5fa7fcc3cfc53e22cfb05699f9ff3dfd12784cea2f993e7b625c8b631fe0ad6956a9810e89e247972d69bd2edb7fab4d407a7963fff9ffa1bc1f5de1db9e16043d9e7faec929a705c0da3ebb7f5ff02979f8bffdf71bc63c486cbe5300a0c68fc9b03ba6607cdde9faffff01f99fea7746959b0fec8fd3567d53a2f13a3fffd45f48bed5ec6147e3dab5d17973f9a647a8d1 0x163e1feb7e6ffe6fccff1ffdd612f05dffff9deffffffdc7fbfe3cfdbdfff7f7fffff0deff3f9fdff7fff9fffe7fde0 [r119] (by decide +kernel) (closed_cons z119 (closed_nil _))
private def r121 : St := ⟨5839,[23,13,31,127,5839],0,⟨57409542349035405312000,28757004109742427941877⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z121 : ¬Viable c23 r121 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r121 4 0xd049a9 0x6 [r120] (by decide +kernel) (closed_cons z120 (closed_nil _))
private def r122 : St := ⟨7129,[13,73,127,7129],0,⟨70090759751476445184000,35110238448082508785347⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z122 : ¬Viable c23 r122 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r122 31 0xffbe6e939e7eca309f33cfea27c55a2b1bf9 0x7fffffff [] (by decide +kernel) (closed_nil _)
private def r123 : St := ⟨16381,[23,31,127,7591,16381],1,⟨10015769064165109045391681126400,5016276787293106836229986061623⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z123 : ¬Viable c23 r123 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r123 250 0x5adee7f7f7f7ae529405f3121f2a8416335b902116da1109a16b59d5d8acc3156b4a70903627ab99aebd946c11b891c60fa9d36a4ca2441e63626c118d466ffd29311089574d5e2df2e68bcfca637268abeaedcd535d2d779eb62b157d88056d7d73cd59b55ad7fffea2a7454ad3ab6f76376f4ba4165bfe9e507553bcc64363ec216badfcb782d7f7e2b514a5d6d811 0x3bffffffffffffffffffffffffffffffffffffffff9fffffffbffffffee4f1d [] (by decide +kernel) (closed_nil _)
private def r124 : St := ⟨8191,[23,31,127,7591,8191],1,⟨611388662200287452410675200,306225309034436654430742083⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z124 : ¬Viable c23 r124 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r124 214 0xf6ff5d53a1faffc0ab4ada4eb569b42025569512566acafb785ffd68ca9e2c2ad0abad669735f3450ab49fffdaeb153f433a36b2babce71cbe752dbb2d34a4f4604d6b4fa5d22c03177e382366d61d91da72d7fe978c55cd694ce9f6872b0ed69aecc8df0f22fb78ef560ec68f6fe455fc85605a0ed7cb032 0x3fdffffffffffffffffffffffff99ecfffcbffffffffffffffffff [r123] (by decide +kernel) (closed_cons z123 (closed_nil _))
private def r125 : St := ⟨7591,[23,31,127,7591],1,⟨74632405053746026905600,37385582839022909831613⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z125 : ¬Viable c23 r125 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r125 102 0x1f43bf374c8eb6eb79bb5897fed13d5ed32b6978f7fd7e9becfd864595040e6e8b79ae54deca0ba9e2363f1fffbdc2cbc6b12d4223698e0cac2 0x2fffffffffffffffffffffffff [r124] (by decide +kernel) (closed_cons z124 (closed_nil _))
private def r126 : St := ⟨16381,[23,13,73,7873,16381],1,⟨10387798420868818311830097100800,5202627736313875658231943125169⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z126 : ¬Viable c23 r126 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r126 99 0xfefc69d16d210a228ec9fd1c4ad89ce5fb7fe8f8db8e878be0606c2b7b92507fab8091b5b4e6ffeba5edb365f1136c8834c49c75bccdd2cb72 0x5ffffffffffffffffbfff9ffe [] (by decide +kernel) (closed_nil _)
private def r127 : St := ⟨8191,[23,13,73,7873,8191],1,⟨634098304289391912576614400,317601351340814093048772549⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z127 : ¬Viable c23 r127 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r127 399 0x1ebdb32af6942d743e93b9954150b48ff9bb4eb66b6652946cb3d0345e9d3897a3573cb50d91f2636a9559aa0d2a796ba69296657f3c1fc7a3a472a2e4d5d9f8e1ac0056d3faf186c0bd6aa53658603c57e0fe391a584f44fffa4e62aae934c4f72557dbf7d063d813a96ba29b4e03ffb7f42a257e1f5f3fd7fd5bd3e37b96884309962625b4a17d3be077f81ccafa667f0fa2afd5c5454a3487ffe9f4d3b663985de3e6adb2e9fd34aaf5c61fff018d7ff617f4fe2aed46ffedeafb83dc1191c6d851ed5edce7ce8375b92cf35b935d52cafad847f7cd2acef57fbf8a2412 0x7ffdfdfffffffffffffffffffffffffffffffffffffffffffffffffcffffffffffdfcff8ffffffffffffffffff69ffafffff [r126] (by decide +kernel) (closed_cons z126 (closed_nil _))
private def r128 : St := ⟨7873,[23,13,73,7873],1,⟨77404578160326161203200,38774429415311206574139⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z128 : ¬Viable c23 r128 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r128 8 0x7a6ab9da06 0xfd [r127] (by decide +kernel) (closed_cons z127 (closed_nil _))
private def r129 : St := ⟨8191,[23,13,31,73,127,8191],1,⟨80530645706044184985600,40340575554529924177413⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z129 : ¬Viable c23 r129 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r129 123 0x7fffbffe1f9f73cd0d3bee45cdc15ff47edfd6d7e304c471da5e17fe95151319569adb3fdfa57fb77ffda8eb4d8d0b60c79e362258fada8916c9b32b36579b3ef1b21f2a36 0x6fd1ffc6cfd3ffffffe76fee1fcffc2 [] (by decide +kernel) (closed_nil _)
private def r130 : St := ⟨127,[23,13,31,73,127],1,⟨9830401087163596800,4924987859178357243⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z130 : ¬Viable c23 r130 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r130 404 0x1fffed0fc586770dad0a142850a14287fff7d994355ae65326ca7c33d61ba31ae3f251db2c37cda521fd1bc4fc00b9f3cde44486c3c795b1a4b796b9d3d8a797f770a56be34aad8362ff548c61003147b794fbcb6b54264d809ff10aefd15bd7f574594d253ceac81a5453c5bf4c966310fab5ea04638d8b7ce9c80899f9531ac7967b436f0919fb4c38d76b21f35e3c606c7cb6cda2ecc193747be221a9f2bec5e544c5feb3b842c82ceccf802753b42efa3983dd7a478fe1aeaabca46caacd3d950676eb57c78ec77dfcb66daed9e638af329f8bcf4fb64ad7024df523cbd653f0ce42124b5959a03bdfece0910 0xe3fe01fffeffffffff7fffffffffffffffffffffffff7effffbfffffbffd9effffffffffffffffffffffffffdffffe7ffffff [r98,r105,r108,r118,r121,r122,r125,r128,r129] (by decide +kernel) (closed_cons z98 (closed_cons z105 (closed_cons z108 (closed_cons z118 (closed_cons z121 (closed_cons z122 (closed_cons z125 (closed_cons z128 (closed_cons z129 (closed_nil _))))))))))
private def r131 : St := ⟨73,[23,13,31,73],1,⟨76800008493465600,38779431962034309⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z131 : ¬Viable c23 r131 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r131 24 0x7febfffde3799c7fd7d65645032 0xfffffd [r130] (by decide +kernel) (closed_cons z130 (closed_nil _))
private def r132 : St := ⟨253951,[103,733,8191,9397,131071,253951],1,⟨9563209808829667317100367760949483300454400,4789302412309240250519238424479205570974501⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z132 : ¬Viable c23 r132 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r132 128 0x1e8202f7b944affbb0fadfef5a90925ec235d6d30afa8ac646db3eb6b823358bd6d51be4edc9778cd29d1e638d91b6552bbcaf254ad97dc9269914fcc14deeb6cde78a5e4c144783c96353c076b 0xfffffffff737e3fe53ffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r133 : St := ⟨131071,[31,103,733,8191,9397,131071],1,⟨37657548705383959634499306014323507200,18859159492615663063028845818599673051⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z133 : ¬Viable c23 r133 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r133 381 0x1ede8bd12888bd5d0e9d53d5b66de44b962efa29babfd0a53116ff0631ddb76b10fce2f8a781cfa658f559974ae1160d15ddb06638bbfbccad29fb4dae56ff7f615b462f7b5f62d86d964f7c87da4d90c39b2d9ea842804a762dae92c46899562a52816ad690520f0b0d9bdf03819b35e014ab4f7a9b4ee21969db378c791cc1fb917f5ca553899289b73f5795165b0f94df126da7229b31862bee9837c1aace97034d696e5b4c7fbff33fab6b61874aba07ba261ff40ae713b79df2c1ffc7c663c121fee620cceda782b382ca787df99fcc8c195d256b7bdf103b377bb5247c3c71 0x1fffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfff7fffffffffffff [r132] (by decide +kernel) (closed_cons z132 (closed_nil _))
private def r134 : St := ⟨9397,[31,103,733,8191,9397],1,⟨287304296153136899066919754137600,143885066052869536839032629785381⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z134 : ¬Viable c23 r134 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r134 354 0xfebff45e9dc806aad3b2b5c16f0af6eccb4bfe7e702c550babf7589c2a5acd2b6bb88abd70dc2640bb7cd97b9aed50fd2953ddfda11904c3d3ff85dc7e9e4e6bdd15da17a1e6f785542ae8a7d6984a95f4f1b408ffbd88ef19bf81ddc4696a3fba66f65ac60d1d6c33f45cf7b8e52ec61cc06d8d93623347777bdda8a759fda1ee9944453ff15a6c00b2fe2dd3f2a89882dcaf0584778aea987834fffdc5ef19900c31ff54fea94fd52c3f5efa1aa68febdd38114c87cf7879b6864e7dca093912bf0570ecf3b746b2 0x3fffffffffffffffffffffbfeebe8fdbc7dffffffffffffffffffffffffffffffffffdca5ffc18ff7ffffffff [r133] (by decide +kernel) (closed_cons z133 (closed_nil _))
private def r135 : St := ⟨1048573,[31,733,8191,13183,75181,131071,1048573],1,⟨82080899931318036696324284668851235507287873560366599372800,41106177733633158922691502246072602022875140448757370749969⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z135 : ¬Viable c23 r135 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r135 82 0xf17acfe7ace7ca054eb5d7039e9884ee0851d42ff793773bee2d9cfa98053ae7e8bcc711a72cbef91a954e51ec61a23 0x3fffffffffff7fffffff7 [] (by decide +kernel) (closed_nil _)
private def r136 : St := ⟨524287,[31,733,8191,13183,75181,131071,524287],1,⟨78278595436581525668502446817154760186012502274867200,39202018108069880611737573107520985208349957941657253⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z136 : ¬Viable c23 r136 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r136 373 0x3faffccff3b3ceae7a67137e7eae5e39631b66bb7413d646c5065b5f3672cca92f7c0e7e0eda6250795baff9bf62f0a2b799affe20d5dd4c0709cd7d07b947c8d12cde7cbce4cbf98a5c8833fc250e576ca6a807222135f3783d113863f4c4d36c3d8ad01cd8d63c6dfab124a88f75990487bcdb78ed7cd5da6210215a6b87b26c116809b117fbed4e528c4af6fbd8a2434ad9440673e4c0284e868ce290f8edf96c71222e6e52478b1152c45c2764a476f000db1965feff63a46d82cbed4bbd6cd03d90ff3fb4c3eed98fdcf9c087f9e96813d1f463e49cb262eb2190 0x1ffffffefeffffffffffffffffffffffff8ffffef3eb773effffffffffffffffffffffffffffffffffffffffffffff [r135] (by decide +kernel) (closed_cons z135 (closed_nil _))
private def r137 : St := ⟨131071,[31,733,8191,13183,75181,131071],1,⟨149304571984446574532513517031011124012017254400,74772058258301046205108219558220946177093763419⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z137 : ¬Viable c23 r137 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r137 166 0x7fe6cad76875167fffef06ed9bfd38f015565f9b3ffe8ffa3bdea68fea8ea4f5fd8abd58bdbe9720e2f7e22aa66973ec6653c54fa3056933ece55f271ac8c32f1230438992fa0d925c3f941d77cf98a67f0d59a6ad8b44bbf964b14a890 0x3fdfffffffffffffffffffffffffffffffffffffff [r136] (by decide +kernel) (closed_cons z136 (closed_nil _))
private def r138 : St := ⟨75181,[31,733,8191,13183,75181],1,⟨1139103484988758655796154152153100006195200,570469884706007020661383674178277011521189⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z138 : ¬Viable c23 r138 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r138 130 0x28fdbd5aaffeab5d17f5af5594faacfaa5e6baab0f5cff0a7859f0d766655677d5f394f8216332f91188eec9c0e7959aff95a637eeabcdc990a4a8db3eab35cc4791b6c97c40ca63431 0x3fffffffffffffffffffffffffffffffd [r137] (by decide +kernel) (closed_cons z137 (closed_nil _))
private def r139 : St := ⟨37591,[31,733,8191,13183,37591],1,⟨15151279361931827509193080154200473600,7587952869820925774615709742864247769⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z139 : ¬Viable c23 r139 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r139 261 0xfebfad2ad2f5a3575affa797b4827bf30c672ecddd5adbdb9a5edcaa2bb3d92f6e7ae7af0906915db174dec9441f2b9fb553c02e27e65598c028c2d2de38e53e56efd1854a30a634acce105d083bfcffb6b219d67866466e7478f1986343feab54528b31a02c65b1998ab355d73f93fc3201f03c06a2fcde7a76dbee9d430d2c5634d300d53d9355782ccd61666b4add07363ae84f0b19291 0x1fffffffffffffffffffffffdffefffffffffffffbffffffffffffffffffffffff [r138] (by decide +kernel) (closed_cons z138 (closed_nil _))
private def r140 : St := ⟨13183,[31,37,127,733,8191,13183],1,⟨403045311819850699861488618700800,201855573669786006613703007178959⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z140 : ¬Viable c23 r140 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r140 287 0x3d89fc394e9e64f2afaacbffabfafe34aad2f5096bf75583fdf91ff2ac4d8114c40d160238d71a49997cf7fc672b38341ea21d2afbb57f12f7b3a2d891af7e65cb504c62c794ab7325d3bbcda9f7f469634a3e726ae326288e8e87bc252fed88be5ed39389841be9f53128feb12c2536c7a373687bb1151d79a2179b15b11b45dd5ab38bd601d24956543a78d6aeef708a150ffd5693a3ce7bfb6c8df397e8931218d1 0x7fffffffffffffffffffffffffffffffff7fffaffeffffffffb7ffbf7ffff5fdfef0fef5 [r139] (by decide +kernel) (closed_cons z139 (closed_nil _))
private def r141 : St := ⟨63487,[37,733,16381,26161,63487],1,⟨831833082564560340099852130991294801510400,416587323293621377563618116398910029008291⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z141 : ¬Viable c23 r141 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r141 91 0x7ffd230f3b9e230ec0fcc640f2236357ff65d579656337a30bb62193018918907d0fd8d3b90be18fb583e6d1ffe6eaad4e8db1d051 0x7fffffffffffffffae7ffff [] (by decide +kernel) (closed_nil _)
private def r142 : St := ⟨81919,[31,37,733,16381,26161,81919],0,⟨1073333009760723019483680169021025550336000,537533935087343387286122079753056699266467⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z142 : ¬Viable c23 r142 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r142 364 0x1e9cb596fe6f7ff855ef99a32ee6ee55899d1c245b702923b9efa570bb676b16ff736b33db71ba2b4fae9a1ac1bfcc7fe9fe5ea52d5e59fd54410af3ea52844a0d6896ecdbbcf29406f649f1134c7ff66a91145febc4a9c4a6c86b296364131e1fafc556d647ec2f0913de164c49bc2cb82ef01b08ed8bc33295c6d106b5e3a2d685d4a26c29fbb393cc036e91819a442bfe9ea744dc9f2c1fd7a15f5f97d306bfe9b9789699fab4236d267dd98fffd55e25ef3824f4db672b124c8871c52957eb9e96a26daa5726c1d7f5d6ff23da12351decb1 0xffffffffffffffffdffffffffeebffffeffeffffffffff7ff7fffffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r143 : St := ⟨131071,[31,37,733,16381,26161,131071],1,⟨1717332815617156831173888270433640880537600,860058233203935413212799315364114486621603⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z143 : ¬Viable c23 r143 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r143 7 0x1ffb9e2a 0x7f [] (by decide +kernel) (closed_nil _)
private def r144 : St := ⟨26161,[31,37,733,16381,26161],1,⟨13102209591805700921431642688244940800,6561773643322591673312932039612992093⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z144 : ¬Viable c23 r144 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r144 401 0x1fe850a1ff589ebef5acfdcfe3773df953209357eb4036983b3000dd053f5c3fb6f7d2b777dcabeb8de1347ebf8582a4ec9db9ffb377441dadb651854f7b87ec16fcca41f44bb678c34fd1d6c8d20a4f1a3d614939f0695ad3d36dade0ffb1765f5555ea683357ef18a6da081edb5d34cb110df17fff75c2e334858802ffee9483a7f556b7b6690c07bd03d8e4b17bda25b1fabd4f524337a7ca9c5b65b2c7e7ff9a09bffffed93fda9fd8ab7e38cfaf33b001b78b72fda26d5b8d6c1ed1c21ffefea4cd6ff858eafcb6f5a63dd1e2d857f92104036503b951209edbda1ba940a81e7edbe4b2 0x18ffffffffff7ffffffffffffffffffffffffffffffffffffffffff9fffffbfc9ffff9fffffffffffffffffffffffffdfffff [r141,r142,r143] (by decide +kernel) (closed_cons z141 (closed_cons z142 (closed_cons z143 (closed_nil _))))
private def r145 : St := ⟨253951,[103,733,16381,75181,81919,131071,253951],0,⟨3859529947932469432868312582186165798289802056337195008000,1932858508341383142127149444567490563408544629804772773777⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z145 : ¬Viable c23 r145 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r145 347 0x1137fea9e27b321578b739b7344573cffafca5793df6c6a12963695a493b47f99b6dafeaf0588d78d257edc6d7b715c9c4a013187800ed780f08e9c4f81e603c0d794cd73664fcc6f933701e35ed31a46f9c33f3249bb7d59826d8e427323617ce3fe67746c12468ed3819743753303c7b00d20f39d48253dbb6109cc76cf3ae166c12468ed3867824ad3326f13f4765855577929dd1ac63663d6bdc7f3d496228ebee49c1fc56cced47b57747aa798125219a931ec878fcbdc355e4de35e3e6d90d52def15f5cec972b26bccb8566acb 0x7fffffffffffffffffffdfe03ffffffffffffffbffffffffffffffffe9c1fffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r146 : St := ⟨131071,[31,103,733,16381,75181,81919,131071],0,⟨15197871833781460405384925427585393295937035567104000,7611147458924686818036351282599755714324986433622127⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z146 : ¬Viable c23 r146 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r146 195 0x7bdceb79b28c63ca6ff49af9dad507ac494a61125385d75660aaa35da1db93737ff82c795dcc3d0fc26f1c25f6deae501fdf9e678ede3fb545cabf819a44cf7bc3bb7e3aae393a38651bca5adcbfe016ab75baf5c1c4cbb742ff8aa8b3fdde44d86977bfbbc20e761a49f4d98ec56452591 0x3fffffffffffbfffffffe7e1ffec7ff7fffffffffffffffef [r145] (by decide +kernel) (closed_cons z145 (closed_nil _))
private def r147 : St := ⟨81919,[31,103,733,16381,75181,81919],0,⟨115950560255290683024482158108409067504402432000,58068889830127845351270313666636828240609947537⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z147 : ¬Viable c23 r147 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r147 25 0xf55b5b4f7cf7e92dcdb5bc5757d431 0x1fffffd [r146] (by decide +kernel) (closed_cons z146 (closed_nil _))
private def r148 : St := ⟨75181,[31,103,733,16381,75181],1,⟨1415412112491341345513698219096790374809600,708857405853682849537595840606413997248623⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z148 : ¬Viable c23 r148 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r148 141 0x7a83f54ddefe9573ebe678d6eda2fc4bb9f9f9d8e37befdd8fe0a7b5b45faf3f54ee2f1fd79d5529c5e2bd25a4a6fa49ed3cfebcc7f5e62aa92a2347c4de169e08d5615a925b8662dda89073aaaaaa08 0x1ffffffffffffffffffffffffffffffffffd [r147] (by decide +kernel) (closed_cons z147 (closed_nil _))
private def r149 : St := ⟨37591,[31,103,733,16381,37591],1,⟨18826475918322754722057117649128652800,9428677536261593348553435583543900683⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z149 : ¬Viable c23 r149 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r149 272 0x1ed56f25341a9f79b316a93c7db9b1000edfb336fe4b6219349230febcf954e0d27872b1096b67d6b3cfbfde4d0539133c6af2ac97ea68bde460de3d99b44608af3dca700089a22d1e5e49be14a61f98a76c31fa78c4f3b3dde2c5ae458d37824ac1bcd36f009669a747963d3ffff6c4c429b0ad321faf67dcb2ac88b3694ec000332a0f6ddbdb8d661a8aba36115915f61bbfb3b0ce298c5c0b3c3b11581d3cd7ccc70 0xfefffffffffffffffffffffffff7ffffffffffff073dffffffffffffbfffffffffff [r148] (by decide +kernel) (closed_cons z148 (closed_nil _))
private def r150 : St := ⟨16381,[31,37,103,127,733,16381],1,⟨500810702232463149661021431398400,250822737789938904220516495532013⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z150 : ¬Viable c23 r150 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r150 234 0x7fc87aa44d58faa559ba143b3fa2d222af29ff45d3af7faa94a53e253c860b0282b5fff6d5344c6e847fa538294d1a2b1efff542576cf49b35cfe72f1ccc730623616add6f5a7b5d2e8e1d00d5e345a355d33690d2d9744ea55fc7ffd7fedfd7b52dcd5153aade250270689022ccb4eac11c0484dec16ae1dbbfbc87591969dfbfead2a39d132 0x3ff7e7ff9ebfffdbfffbfdfffffffffffffffbfffffeffffffffefff9f1 [r144,r149] (by decide +kernel) (closed_cons z144 (closed_cons z149 (closed_nil _)))
private def r151 : St := ⟨20479,[31,37,103,127,733,8191,20479],0,⟨626089804768700116289691058176000,313570529711260534737315018130767⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z151 : ¬Viable c23 r151 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r151 224 0xa742d7573342eee27ffeab4b9ed5a45ecedae1a5fe4c8d5e6a8f65197f4ad16631cff55ce76a0635bc3ccf34e189b187fbd9ed89b10d294199566c99eca914cdc5823b5b6bdcbb732df013717becb03a553ac3293257bb590abafc5c3486abe1a5f52b4135ba9f9da7035860dafb5c3d4affca9e5604eaeb0f45a1290eb34e240cb3 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r152 : St := ⟨8191,[31,37,103,127,733,8191],1,⟨30570791248471685365707571200,15311808667965258788872260273⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z152 : ¬Viable c23 r152 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r152 195 0xfead46185542850fc95fef03b5d55cd294086f7edace9de6d1d9416396f9fc7ced1e29c7f95fd7ffd5697bf5fde62ad2aad7287a4ab62aebbab87af5d2a2b95754befc8abeef313bdde57f9b4bbdfeaf4b07b5ea0575634e23e8134cfbc4fcd0f5a6c7841618ff4b8c22ca810 0x7fc7ffffffffef63effffffffffffffffffffffde47ffbffd [r134,r140,r150,r151] (by decide +kernel) (closed_cons z134 (closed_cons z140 (closed_cons z150 (closed_cons z151 (closed_nil _)))))
private def r153 : St := ⟨9397,[31,103,733,9397],1,⟨35071325214005969124379852800,17566239293476930391775440091⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z153 : ¬Viable c23 r153 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r153 147 0x1ff8d32bb2faad5775235eb5fb59dcb98de52282105bf8b85d8aeaa23c91492b16e6a6fb4450188f9a8bb290b7d5a36ff9ef65875a5e067ed2cde376d8bb7859987ab1fb92588ec34bac4ff1640bc2785749384846db 0x7ffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r154 : St := ⟨11839,[31,103,127,733,11839],0,⟨44184346726306732755124224000,22131180908318971896161480817⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z154 : ¬Viable c23 r154 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r154 18 0x7b50df5c41ea74b4b148a 0x3ffff [] (by decide +kernel) (closed_nil _)
private def r155 : St := ⟨733,[31,37,103,127,733],1,⟨3731786041073203779993600,1869345460623276619322703⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z155 : ¬Viable c23 r155 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r155 390 0x1fed405da143f1b334a4d58ff6d82ff91c816b7fff7d999d995b5aa17b5bda5fbb790b9a1e6d5d52f19021df93fb71df183ba55f2a5bbaefcd27e79fe559ff33c4514047f8e7a1b12df08d05b81d227bf99c105efbccf7c00634bb579d1569d5a647a552d9ae029a7dc57549f7cc02f2f5723e1d141a7fcd31c714e4229f40f3b3c1fada668df07d35440d0be8c71dd85be090fe57f15176c05a96b19647146ca79169e7e29f21a660d22b296f470cbc3bc4cf09fddcef33f22520000dcd706b1e292d34bada1db04cf40b999607ac4eb6365d5d7bb1cfb64a7c5e475b133f0b166f65cc0c3032 0x3b3fff38ffffffffffffffffffffffffffffbfffffe0ffffffffffffffffffffffffffffffffffffdc5fffffffffffffff [r152,r153,r154] (by decide +kernel) (closed_cons z152 (closed_cons z153 (closed_cons z154 (closed_nil _))))
private def r156 : St := ⟨524287,[37,127,367,823,8191,81919,126943,524287],0,⟨742474486722414206174069111915913903995879424000,371832240713285608091784748826258868992187818259⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z156 : ¬Viable c23 r156 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r156 388 0x3d2ade0e2946f7598569a51d9c7fffaf5551565faa9976ad1fdc0ee44437263d540bddde32f71eaa608f64161df4ef16e074063a7da71da79396c26ffa4d4c22cd2f6dcad096166fff687bac2e5b9047817272bfed632e9d148feffe7f91bae0db7d4da7a2f69f799c6c72b52be1f7e07600c27f0c05f9157bfcb6eb74fa7623fab7939c9d391b47538cd5a14231ad5116bde9aae4572d260adbf3ff4fddb7ee38d6413851c7eb951565d45c8874fbf6731056a8063fca06a8e2d6ff3ebca2caf4545545a2589406edc23554dac9cbba4b5a122daff0939e17c93454d3a 0x471fe6bffc7ffdffef87cf9e23fffc1bfffffbefffebfffff7b7fffbdff5ffbf87b0e46c23fffffbf0ff7fffff6ff3f5d [] (by decide +kernel) (closed_nil _)
private def r157 : St := ⟨126943,[37,127,367,823,8191,81919,126943],0,⟨1416157697148159420345438217002704437248000,709215068680485322145665921196327334059757⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z157 : ¬Viable c23 r157 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r157 44 0xfede9037a26675918eb934173ea58ccccffe2a35da4da57c3590 0xe7ffdfffff9 [r156] (by decide +kernel) (closed_cons z156 (closed_nil _))
private def r158 : St := ⟨1685503,[37,127,367,3967,8191,131071,524287,655351,1685503],0,⟨846805556270613906053255119048240949754275986208295223296000,424080589860589036417306889792344206348145373900350574905419⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z158 : ¬Viable c23 r158 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r158 109 0xfae0f7f53e49efe14ad124bfc8438fbeef6332e9d963c30ffb693f98d584dac94b58266e694b0d4cfe9a588fbf6284ef142d747649e3f15f191f3858d1ed2165ef63 0xe7fdcfd93f7ffa4ffff40dfec0 [] (by decide +kernel) (closed_nil _)
private def r159 : St := ⟨2031103,[37,127,367,823,8191,131071,524287,655351,2031103],0,⟨1020436707693051447543518547164146976815070728216375197696000,511035197390697004772048033007297936904495045909217458374219⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z159 : ¬Viable c23 r159 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r159 25 0x1fdfe294d5c25a5d6d7945785b36b 0x7fd186 [] (by decide +kernel) (closed_nil _)
private def r160 : St := ⟨655351,[37,127,367,823,3967,8191,131071,524287,655351],0,⟨502404952032516034404697419316857717189799600717824000,251604767158877223248672289395120748137585856507137973⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z160 : ¬Viable c23 r160 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r160 395 0x1ebca1415509e31d8da63c7987872963ea76ab6c3624bea9013dd93eee08fea9fc5ffb6eddd1c3f5b732587e20f72529165e243bb7008e2deec60c4c31ff6cb4f8d00e6450f0a983de0a521ffd52da3ccd34b76aa7951c7aac0a6f5f8f3d28a182bb51b0fabed98c8a76fbe9e0730c3a92fa2dc2f04fc476e5e87fa24dccb5f56c40a1bf21e396cb64bf8bf48db94b4ddc309b9b4f1b73213ff37ac9d11fea9ddadb4ffffffc36896be268cdfa5a3e6fb2126da3e3ac4b3c075871af1e528302c8808f8971a276c6547f4279b776cb59cde782097fe82bc98e938f31280ea4d62a5f47a744c9f4d78eeb2 0x52afc03fffc70efc7cb72ff3dbf2ffff7fd982271e8780ff738ddfdf27fffff7ffbfccfcfdffffe7fffff3bfe1fffffe9f6 [r158,r159] (by decide +kernel) (closed_cons z158 (closed_cons z159 (closed_nil _)))
private def r161 : St := ⟨524287,[37,127,367,823,3967,8191,81919,131071,524287],0,⟨766618476837662865764806423596567519729549312000,383923679309068305760840052727653956639397599923⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z161 : ¬Viable c23 r161 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r161 358 0xf7eee6b46b07cf5e07b82a46bb9bf0e279dd2c6c35f6f3999df7681a736b5b3a7b4e2c2c9d78fdbdabbefeb9e98c5646c4b2c17f9357f205d74bb45a2b31d938983aafed5edfdadf96b73bffb557ab5b9f59a73ce81adfbee7890a1338670dd62dfe8b4252b2fab05207be66fe6b568c6af91dae44ef2de663a59ed2e2f26ff611322417c265b513b4d2846389c1f56d58396d846b39b40ac591e94fcedb63335234ff039a73b805ed3c315d1158d630f4fa98d79502f26af5fb1f7e9278afd8f9834d0616f69e047945f694b2d65fc31aaa03 0x39eba03fff4fffcff7cffc33ffff97ffe3fe27f7beefdf86effff53f83fffff97fffffdfeffffff47ffdffdcec [r160] (by decide +kernel) (closed_cons z160 (closed_nil _))
private def r162 : St := ⟨131071,[37,127,367,823,3967,8191,81919,131071],0,⟨1462208703685117465524304244225630797824000,732277701543369005450907714148269853418829⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z162 : ¬Viable c23 r162 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r162 318 0x7f5bf395ff96bdcee67a258acb403f340bf979eb350f6bfdfa94c20f5ae6ecf0eb8544b0230daf819e749e62ffb36a2380f8f53c71666b56cd6f6bcfee7fc8b4ff15d92e1f4d5f5ba58e34cde38fcd636ad75baa450fd456e7cde933b56330d3481075de577f5f20f1d8980ae5f5eeb7d0244027549e94eddfede9dd264b2271c17c6ade87b83edf7277b2e89c031f09904ff9144d69a5e8460873e4f0bf55e5422066031f637f3c688ffcef160be0f3b0bfc969f0b5132 0x3e03ffdfffffffffffdffffffdfffffffffffdffffffffffbfff33f6d7fff7fffffff7ff1ff7fdb9 [r161] (by decide +kernel) (closed_cons z161 (closed_nil _))
private def r163 : St := ⟨81919,[37,127,367,823,3967,8191,81919],0,⟨11155767087441386913484987214856192000,5586878116008644211541132013551966899⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z163 : ¬Viable c23 r163 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r163 270 0x3fbff6af37fd48838dcbe891540cdb9ab50289c3dffe44b573f8a610440a5e7b45d502919af56bb9337e7913e80bd072693d456e1f503894cbdcd5f774156aea35ab94d4207ef09a2ee9e245f23141c63dea697f02ec2c55c9b233cd68dff55a55cead54a2066dbcd2d73647757de07aff054ebab8458a700b08b4f3a6b68a85f973ede3636030a1742829bbf6f0b03ecd1cb4ec8ec74c7810 0x3fffffffffb7fffffffffffffffffffffffffff7ffffffffffffffffffdff9ffffff [r157,r162] (by decide +kernel) (closed_cons z157 (closed_cons z162 (closed_nil _)))
private def r164 : St := ⟨108631,[127,823,3967,8191,108631],1,⟨14793375125035800087716078260794163200,7408637271208572240187559806200804651⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z164 : ¬Viable c23 r164 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r164 178 0x3dbfd7e06f5384a6630690cdf94013316bf80186dbf5374ad7edb33628e1d14fa784346eef0e5cb1e8dee7f0d24337ff8157958940e132f14574337f9468e2bee4f65d5d6fe486daec6e8f84d507756d8d968de777f5a3cc9c9aafd3d6b5328570aa950f2c3643 0x3ffffffffffffffffffffffffffffffffffffffff77f7 [] (by decide +kernel) (closed_nil _)
private def r165 : St := ⟨3897727,[127,367,126943,131071,524221,1048573,3897727],1,⟨667135849284659602240123649342435629992340613528408768216012315374387200,334101760896578296681682354902638856624346193462548798036010139305008331⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z165 : ¬Viable c23 r165 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r165 25 0x7f7fec47abf8f2dbe3e0185b6b20c 0x1ffffff [] (by decide +kernel) (closed_nil _)
private def r166 : St := ⟨1048573,[37,127,367,823,126943,131071,524221,1048573],1,⟨171160185955679719631570917555672337831767792295513891224839782400,85717075848713441624229289250539829142560829289108446547439094453⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z166 : ¬Viable c23 r166 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r166 385 0x1ff8874157bcf36ecc9fff8b3fffca059409b8908cc63cfbedeb629f7a3a2ed65f0ffd439b00b9a2877cba3089bb81d514eb7ff0fe7ccbf0f87249e0bfdd2b8cd644dfbfeb877f6d534f6d46bea7f777798883cd1690c6470c5bde2d53bed0c1ecdd215f66b32faf3db2d85e616aa39b5137054edfff8a36fc3cc427793b6324c94839369c94b4fa790e043b3af0a941e7980c9fffe469d9e29e1c5f7bada6cabd472a8b826e9b80b5586db089f97b93b68403a9fdf678da7c5f7da30f187f962204c14627bdd3e9fc63b210462170613e8d768b5f04bdef98dbb7961488615972 0x1e7ffef79ffffffffffff73ffffffffbffefff71f7efdfe6efdfbfffffffb9ff79c35bffffcbffc63fc6e8c23fffffffc [r165] (by decide +kernel) (closed_cons z165 (closed_nil _))
private def r167 : St := ⟨524287,[37,127,367,823,126943,131071,524221,524287],1,⟨163231384676407883117043639796211176160926927708977994137600,81746407592712611925187172710473976673594331810096623265561⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z167 : ¬Viable c23 r167 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r167 134 0x7fde79acde9e6d6fff97f863147a57a85d0bffaaf5e3034cd46076c0f7b51a17a58ed03e5cbaa11c26b4f2c68047d49c5ffe1b3736e7f2e9af6bc2bf7d874d1fcae3f106d9f876be58763b6121d1 0x33ffff8beffffffede03fffffffffffffe [r166] (by decide +kernel) (closed_cons z166 (closed_nil _))
private def r168 : St := ⟨524221,[37,127,367,823,126943,131071,524221],1,⟨311339158394637838586890487282202102968076568048435200,155919196151559378594523939579798806137848796193872103⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z168 : ¬Viable c23 r168 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r168 7 0x2d6d045433 0x7c [r167] (by decide +kernel) (closed_cons z167 (closed_nil _))
private def r169 : St := ⟨262111,[37,127,367,823,126943,131071,262111],1,⟨593907082103837379176933603096020584729516441600,297430274925192578310529222560330101498888438643⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z169 : ¬Viable c23 r169 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r169 201 0x1c853e6da0f166d10502e679a2d64cb37eb5970a7b923cc2835808e2bbc93b639897401942713b1917935e6d18361a0fb7e02d3d9f0d8bc7ef7da5c5dbc9bc7187adeaedc0f6f3dafb1324b0b7eea1e2ae45b0a0d5b236c5db4bb4dbffff8bece34e076beef3f7586f097cf102682180d25437e69f061c578a63 0x3fffffffffe7f3ffffffffffffffffffffffffffffffffffff [r168] (by decide +kernel) (closed_cons z168 (closed_nil _))
private def r170 : St := ⟨1048447,[37,823,126943,131071,524287,745741,1048447],1,⟨346335323434027736507886317926025850781914237528844181854538956800,173445135527125423802933571985313334163264710947237950503857220927⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z170 : ¬Viable c23 r170 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r170 318 0x16656912916dc42c29e58853f3fcdc3df6ff8bd137bda3a62888946c09f9303fd788bb939d269c4e5e03b7fdb830a97d335e4c68342f8bd9b825ef68fff5fd57f599a8ce68807257226edfbf088b7e37802ca8f37daa86c487517a51914c88f9edc3b5fe581703daf8abf4796f15db1f010a0ec95879b4c7d29df787fd53b57f741bba9bc343dd48ab631ef3e87616a479a261fc8e00043de00ade33c2f96d3666f02805f6d384d67bcd8be4042106610f234a465c14a6f0c2d42 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r171 : St := ⟨745741,[37,823,8191,126943,131071,524287,745741],1,⟨330331426483743339209847620412291168261958854925417552281600,165430522980298883780423399547438577403783606560215204491841⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z171 : ¬Viable c23 r171 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r171 312 0x43ded00a22a8459b683ff7ffb9fbff42fd799556976c85fffbfe6ed919ea2e654e45e09bffaad1b62d47317cd029a77e56812c4c03bb26bb6c9bf54c7382bea6f34e38a1ef36fefbe87959cd3e0cbcc3fbf7b8d4ad976e46ccddb34ffc61b3515757d55ecd8b26b48c1b4b3d3fd12b7c3e58668c446761f07cf274373bc40514bf5fca9dc8ef13b9cbe3dd9f5842d54644535925892df329e98f9b77070ebdd86b6276a1effeffa3e7eb491d6d1b2040d494 0xefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [r170] (by decide +kernel) (closed_cons z170 (closed_nil _))
private def r172 : St := ⟨524287,[37,823,8191,126943,131071,372871,524287],1,⟨442956714901056047815259996637297038737202484137164800,221833750565275187740010807435072736249962931581092101⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z172 : ¬Viable c23 r172 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r172 93 0x3c3ddeab43dff95439d29801cda6ab566d0afe25a5fc5d367daf859923cf0ef374baeacc31b44b37134d0c5fdebba46cbcd878e67d6d0a 0x1ffffffffffffffffffffffd [r171] (by decide +kernel) (closed_cons z171 (closed_nil _))
private def r173 : St := ⟨372871,[37,823,8191,126943,131071,372871],1,⟨844872884561645599012870782160371854280858009600,423115107880369316309599145954549199674916470523⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z173 : ¬Viable c23 r173 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r173 5 0x1eded0a 0x1d [r172] (by decide +kernel) (closed_cons z172 (closed_nil _))
private def r174 : St := ⟨131071,[37,127,367,823,8191,126943,131071],1,⟨2265852315437055072552701147204327099596800,1134749304398489869980768539131627827519213⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z174 : ¬Viable c23 r174 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r174 102 0x7e7428745af61ef6d2e2b4b3c3daa20e60307962b46d7bc522d8b615af937f0dabf85cceafea9dcc33e656b2410fc5d145b4e28b8f8623b6d2a69e699a7b2 0x33fffffff7fde1ffffcfffe3df [r169,r173] (by decide +kernel) (closed_cons z169 (closed_cons z173 (closed_nil _)))
private def r175 : St := ⟨126943,[37,127,367,823,8191,126943],1,⟨17287081264015617924138650109896294400,8657516188924246171775362506821706003⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z175 : ¬Viable c23 r175 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r175 25 0xffd45446f540a209794aae9ba0b 0x1fffffd [r174] (by decide +kernel) (closed_cons z174 (closed_nil _))
private def r176 : St := ⟨131071,[37,127,367,823,3967,8191,131071],1,⟨17849227339906219061575979543769907200,8939045905630793899472743980618291891⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z176 : ¬Viable c23 r176 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r176 51 0x3ff51513a354193047b02cc9652a68ec9b9953a1e5128c6112abf5136b 0x7ffffffffffff [] (by decide +kernel) (closed_nil _)
private def r177 : St := ⟨8191,[37,127,367,823,3967,8191],1,⟨136178797454118492596252285337600,68200028271935011554598225241421⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z177 : ¬Viable c23 r177 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r177 365 0xf4f42850fdb95fd11780b5d6b6267b6b5730425ec6d1e15aced0840e276e8a5fa56b896dd6f429fc14a58a1ff6fe15555401a948062539765627e7f761543b45fba5b118d63d744d39dd3de2bce98be99eabcfd95afb41dbfb03850af5cd2b912c0399a8fea54baf4677d19fdccfd0784abf7278fbfdc1c57f18a3804c1e770ffac1f449eafeb545af0c2c45901ca2ded7d0cab1f330f1664a309e8604527e46eafff82e73b0573781b666a0d8c9e0969bd0c6bde7b4d5cad1af9fd9b65eead6428b421a344a31160cf014f0cf268f10 0x1c7ffffffffffffffffbffff93ffffe2cf84ffe2c3fff7fcefe957f80fffffffffffffffffffffffffbffffffffd [r163,r164,r175,r176] (by decide +kernel) (closed_cons z163 (closed_cons z164 (closed_cons z175 (closed_cons z176 (closed_nil _)))))
private def r178 : St := ⟨11743,[37,127,823,3967,11743],1,⟨195225072912740182745408549683200,97774744475318378792045776951533⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z178 : ¬Viable c23 r178 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r178 131 0xfefb2ac3f929bb5a849533f9b0770caaae4fc3dccc845fcb783c8264c8b5b9f360c0f9193fe5c62b82adaac1bfc896ae7d7c27a230979b115983f53277aa88fab4502978cf7f097559b73b67b2 0x7ffffffffffff87ffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r179 : St := ⟨3967,[37,127,367,823,3967],1,⟨16623388361098448803253452800,8326215147348920956488612531⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z179 : ¬Viable c23 r179 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r179 318 0xf37d34b1a0d760d054daa6ea812a1fa252a04a428b0e611ed2804ac047d371feb4455d2bc56107ef331e853cd8f578ec9601cfb4bee4e5b43f8b2508c8eac345998fd7ac6bbcccb78c77e5e0911030a7e2846662220f9dda60443b0ba87ba878ce99bc3d1602f42bc6cc19aaf37bc9ba3e2a18f822ca53ba65cecce11528dab9056e8360a766ac62d39a15abced818514ec895149fffe334faa0b422aeb5bcc566f3f26ad7fb4a3f508db3fda7b4194da76e74c6cfb5fb37cb0 0x3ffdff7ffffffffffffffffffde7ffffffffffffffffffffffffffffffffe2feefffffffffffffff [r177,r178] (by decide +kernel) (closed_cons z177 (closed_cons z178 (closed_nil _)))
private def r180 : St := ⟨5119,[31,37,127,367,823,5119],0,⟨21449533369159288778391552000,10744112765132121597243561267⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z180 : ¬Viable c23 r180 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r180 389 0x107319e7879c48b318e97f1ed787f8d26dde3b4f3fc5ccf17b53ff9af66d6993ffe89fa7e1305283fa7e9e9a52bf699a8109b8b32d6a822effb15169d27fffaffc59aaa740bfaa8928f5544c3764f6bcd3ac9aa2fcb8144085a95070d6c51ad386b61b844c84d243a4cfe6d08aba2fd523c00ffec0a42008584475ccbdc4cc59998e5c0349341080d48aa32e989e954d7298de29a1921347c7782f0b25178ead74d7e132d2356a10ab316fd72bd5f45b2f20ed11229663eaf2112213834eaa9a117b36cccd3e0b027daed6bc647410a745ce3fabadc0c795a7b8b54de135991925b 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfeffbfee3c7fff79ffdfffab8f6fcf337 [] (by decide +kernel) (closed_nil _)
private def r181 : St := ⟨150343,[31,823,8191,11743,81919,150343],0,⟨876767779448235979135829745175805177013215428608000,439091075248347083232870428750089551117762473814513⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z181 : ¬Viable c23 r181 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r181 107 0x2de5a6f6f277b9b9d91b98f89ca50ab9e64b53b44a110be073a20e87f5524d27f3dd812c674bc6e3239dcf0998be189b236def6160fbcdcc699acc60afbb3ead7c 0x7ffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r182 : St := ⟨81919,[31,823,8191,11743,18793,81919],0,⟨5831744395840445771935226847601534993170432000,2920595406825373201498376570575880161482493191⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z182 : ¬Viable c23 r182 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r182 392 0x1ed5a0d4a796bf4f7fc9ef2fbf7ce80446b666f9c929a5e27bd3767ef16e92c7662807b1e38e51ae6eeb42eb79e78d1f9fce67975b5a5dfc34ae72b6c3b12d7d7c9948b39f2f903cbefee2e5a2f98edc409e3fb293bfd569f432829e694a4b664563b609cfe1699bd366801ae0f62c70e86e9bb65f7085eea1379f6cdfc97f2c1789d4d7cff3be954a72e40c72ff2a6e9bfcf55825d6c8f5bb9a258ce89bb74691988da7fb2b5caa6049dd4a137f664b855315998b19016b1a95e30de1d12d90e95a260baec9c403787e4b026e6ba0d34f8d6623dde09c7959f4b4497f8d524f2c746bb71e0356c2b1 0xefffffffffffffffffffffffffffffffffffffffffffffffffff833affffffffffffffffffff3fffffffffffffffffffff [r181] (by decide +kernel) (closed_cons z181 (closed_nil _))
private def r183 : St := ⟨18793,[31,823,8191,11743,18793],1,⟨71188286082036691551943687104510925209600,35652234607665782071294529603338421629689⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z183 : ¬Viable c23 r183 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r183 367 0xfeaad4eb7204cb6956952b46e3287ffaad2f02734abe65e656bbb9e5e0f07bd54bdb54af17c5fca9025acabf9080143cad6b8783e59635fa5ea2ebcc1b37b54e1f8e26bde35ff5ad6df2fd3adca265b5f9d5c7f94b7922efe76fd7a0bd0fb8114f7bc6b217dcef7033c13b18ba16267d5d1f994554b487f3d209b3e4ded518b149a71b217c9c4d61247d5fd681a214e3a1bcc9da21b72daf169ed791dfcc36fd7b05bed70382359f446fd43dd8f7b5e576548c8d14f64b6e4a5129026f9c1c6b3b2b08f5ab52ce120ccea25ec73aae3cc39a6d851 0x7fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [r182] (by decide +kernel) (closed_cons z182 (closed_nil _))
private def r184 : St := ⟨11743,[31,823,8191,9397,11743],1,⟨3787819840482956877298270038550118400,1897101825555567608752968105323174673⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z184 : ¬Viable c23 r184 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r184 251 0x3d297850ecaea53cb48b91a55b969ba96f357f9f95fff2af3f31b95de043d8239ecf2b97f940df81d93b6ff46a72c51e5d56bd471668f14f5e4988fe9e80e5b20d04428a7f7593fd6587a679744a08811ecc7bc4857eaeace61f42262c3fd176943216c7aed91c3ffd7fe9daaf3a8b1dd04bfdddb4bec6646588d355cd06abf58df4e9ffffcc6cbbfa201ad6951c52 0x7dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [r183] (by decide +kernel) (closed_cons z183 (closed_nil _))
private def r185 : St := ⟨9397,[31,367,823,8191,9397],1,⟨322532343365374393502918089113600,161551718092103177105762420618511⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z185 : ¬Viable c23 r185 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r185 76 0x1fde74ff94e735d5cfffab59ed8bd9d4063a05a635e065540ff5711ef15898977128f03e3433f4d266b603a1b 0xfffffffffffffffff7d [r184] (by decide +kernel) (closed_cons z184 (closed_nil _))
private def r186 : St := ⟨8191,[31,37,127,367,823,8191],1,⟨34319253390654862045426483200,17191839745887323305923424563⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z186 : ¬Viable c23 r186 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r186 49 0x3faa14fffeb9cf2c312c55c4d2f158f497da356fb5bcf36af1c71b4d0a 0x1fffffffffffd [r185] (by decide +kernel) (closed_cons z185 (closed_nil _))
private def r187 : St := ⟨823,[31,37,127,367,823],1,⟨4189361986163923589529600,2098869459881250556210893⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z187 : ¬Viable c23 r187 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r187 265 0x1fd7f6a7a8710aa957dbb8b358883f5ef47c6822cca2b2a35a7d7ac694e366fff556a93d5cfe1e0b5519a225156b36d00149b52b4ebe6daa13793f9f95d97e4812cc1bcc7b2a2d12fd8fabd98c3c5b4fa54a55fb7b6926a1ade10e78cdaff367e66e92975641577cb1c35c159f2157fbc06336f5238de7ac4b4d8f26c79e0f5d65e146c6a143fe9bb5c6d66dff879b329403f023e7f95d9f0990 0x1feffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffeff53d [r179,r180,r186] (by decide +kernel) (closed_cons z179 (closed_cons z180 (closed_cons z186 (closed_nil _))))
private def r188 : St := ⟨5119,[37,103,127,367,991,5119],0,⟨25822739201706328238063616000,12937321689241716285380764539⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z188 : ¬Viable c23 r188 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r188 173 0x1cffdd3dad99339431135f5aab27942e4406d694fd6b7c29f638cd0b556dafff9ab3351927f5ac3e7b32134d6453c6b0c4f47db565f789c43ecde2e919766effa6fdb57bcd88b61a6b883f6f4e1373d938acb9587ff7defb4b5fb8c06bf47dd1b9f20b73 0x1fffffffffffffbfeffff7bdfffffffff7ff7fffffff [] (by decide +kernel) (closed_nil _)
private def r189 : St := ⟨7927,[37,103,127,367,7927],1,⟨39984897732642142631126630400,20034020127098864034814088787⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z189 : ¬Viable c23 r189 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r189 117 0x3fffdde1e4ffa9ffe7b376f469bb65d352655cf60f4711a5149fbe7c9d6f6e4d9adfd8f88cd1d4cb538a8f57db94f6ef87faa688d3cf9ccec3dd57578566439253327942 0x1fffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r190 : St := ⟨991,[37,103,127,367,991],1,⟨5043503750333267233996800,2527314258496135238402181⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z190 : ¬Viable c23 r190 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r190 352 0x3ffffbfe44ebdd73d7a44de4440d0edfff729c2d4ecff4f5bfe23e897ff2b9651b09f662d68473a36e671d026bada026b53c6d0fcf9c1d0c6823d3d9b385f83601533ba2c0716df253b72adcd541beb273d83fdb5adeb6696a7fdaa56688407238148199339faa7967f3f35edc111c80e28812d41aea00e6dcc59b697965ae12df7e6dc158868d7b0253c8bce3690ec7fa95b009558d18edf95063d5fdf33c52b7072c9e3b9dd4017b547b5ab0fe5db44b4713e9a2cbfaa3ead5acc44394f26d8cac0bcecbeedae669594631cb2 0xfffffff7fffffffffffffbffffffffffffffffffffffffffffffff7effffffdffff5ffffffffd47bcfffffff [r188,r189] (by decide +kernel) (closed_cons z188 (closed_cons z189 (closed_nil _)))
private def r191 : St := ⟨262111,[31,103,367,5113,9397,131071,262111],0,⟨225171864680194360749758045241420116571671494656000,112766648033628841320978140330154996567133562909763⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z191 : ¬Viable c23 r191 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r191 110 0x7ae75db49dab6becca66f74f4e7414b06cb705d516fab61cd713b143103ce57ecf06980c3e5ff45e9ab835f6c9ecb7762831acde4ed0f0dafa911c429ce2b9c7ab 0x3fffffffffffffffdffffb8691ff [] (by decide +kernel) (closed_nil _)
private def r192 : St := ⟨408703,[367,5113,8191,9397,131071,408703],0,⟨351104267573610349834685600515616863490829975552000,175834159387771624748323148922995744405908903334499⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z192 : ¬Viable c23 r192 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r192 2 0x3dd 0x3 [] (by decide +kernel) (closed_nil _)
private def r193 : St := ⟨524287,[31,103,367,5113,8191,9397,131071,524287],0,⟨450398709671627933893790234798611548029577068544000,225561260678136989022405264408117067521747482163171⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z193 : ¬Viable c23 r193 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r193 1 0xf 0x1 [] (by decide +kernel) (closed_nil _)
private def r194 : St := ⟨131071,[31,103,367,5113,8191,9397,131071],0,⟨859067363112693660533504933926795097407488000,430224782758559699215134581647298268928559133⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z194 : ¬Viable c23 r194 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r194 403 0x1a14287ecfa789ada6ef8b5852a132f76ba6261f3abadf3fef39994082bca3feaaa65c377f526ab325f556fac2aac85b15da86da1996bdb466127dd6770ceafb8dfd56db622d685a4c90b18f61025faf1e557f175a4c543d911ffad26241e29f22940c825b9bcfe55b430fe3e5cecdbe5b2c79675fb5795f33eedbc9a5b94ef7d3dfc79aa18d3ecfcde4e1874529427d9f36166ce7793861afa694d98b3314f15fadaccdb7353b86779dce0e21e2f748cc7ee57bcba93b4f17d4e71c53c2f9db9dfe1bb6407c26956cb6e755c38951c6abf0dd676630200214618acdcfcbd850596dbe7a6792c07bc7863f9831f1e37b2 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb3bffffffffffffffff5fffffcf3fffffffff [r191,r192,r193] (by decide +kernel) (closed_cons z191 (closed_cons z192 (closed_cons z193 (closed_nil _))))
private def r195 : St := ⟨9397,[31,103,367,5113,8191,9397],0,⟨6554163842107342991130866500295983104000,3282379647355705680243033025209987479523⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z195 : ¬Viable c23 r195 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r195 53 0x1fffcd2ad2a3fa5ed672c623143c5ee7698c28c2afef2c97b2dabaea02451 0x1ffffffffffff7 [r194] (by decide +kernel) (closed_cons z194 (closed_nil _))
private def r196 : St := ⟨262111,[31,37,103,127,11743,40903,131071,262111],0,⟨11509607295872217709244260757770428705705513002729472000,5764022501188967669576436148397723223380558178629992191⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z196 : ¬Viable c23 r196 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r196 243 0xfa1fffaf55e9ccf4ee9d3890b8d4077f8ce60bfcd8d78ac2b4a0eff7131e771303ff9998f751d8fccf55bdae1cb33038697e9798ed44cb91e31d1ff8f3fc60b516da93e31e0be0b6940d2ff81523cfab038f221ffffafe89245faf1b9aeea2db1febceee07293d85625f773b8f3f5cd179c96bc9bb51fcebdc82be5942834a49fb7e577bfd7f30cd220b 0x73fb9419f30ffef43ffcddfebc77ffdf9d3e0746ffc7f8ffbfdc5dff753f8 [] (by decide +kernel) (closed_nil _)
private def r197 : St := ⟨131071,[31,37,103,127,8191,11743,40903,131071],0,⟨43911027712856403786336607090749102313917382656000,21990769182479818357781383262807448841828683949281⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z197 : ¬Viable c23 r197 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r197 232 0x578b34a1d985f928815e2bf43da2b879298d367fbe675ac9171a0c764f0239ed799a10913b0e87afd4f7e57ef8c69cf508c7f57709ed2ffaf5bb40fca8eaafe7e3c964ffc5368989af3d8bdbcbcf15e79f6ba96ee8288b9fd23cd0d68b7302de75976f1ed5abf8f90d6d7ee45f8a263c854d2c48e1479603fff2757a095b42cd6f3ceac1b420452 0x83ffff7fffffffff3fffffffdbfff731efdde6c87df3b9fff8271bfbfc [r196] (by decide +kernel) (closed_cons z196 (closed_nil _))
private def r198 : St := ⟨40903,[31,37,103,127,8191,11743,40903],0,⟨335014554694033842364018303609841173659648000,167777534179794297424917664951113891263732511⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z198 : ¬Viable c23 r198 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r198 90 0x3d7aaf7ad2a2baaf752b52e0004aae97b56909840f2899faf555a3dc38d55fcf59dc06daf9ae963a1c2b5dc40dec430f53ee30 0x1ff97109fefff8bfffbfffe [r197] (by decide +kernel) (closed_cons z197 (closed_nil _))
private def r199 : St := ⟨11743,[31,37,103,127,5113,8191,11743],0,⟨8190263903139884665656618022927859712000,4101839331584340938926672003303275829737⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z199 : ¬Viable c23 r199 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r199 367 0x7fe4ff4dfdfaa0551474bc165e68322d15f3ed4f5db89cc78e6cf0896d2a0abf2beaf6bfee69697f78882591a087358460ea13f7798aec3fdbddefcff8ca95591cf964992a9544b1b7cd9826ea0fa578982680d5be5ade86faaca7689ba53fea4fd52884a27012769f15be2471e5fbf9ff5e901a8c9101066d8f0304294621daf10364cdcae547316fd45d29dbff7caed214f9283d3b4a2728c92778f125be2a889dcf789132fd729e20a771d92b30d7df9880b06f1450e91fb50dda11cc8305b0fc6b513448c7d508a0cdb492a3872cac245232 0x7ffefffffffffdffffffffffffffffffe7ffffffffffffffffdffffffffffffffffffffffeffffffffffd7fff5ff [r198] (by decide +kernel) (closed_cons z198 (closed_nil _))
private def r200 : St := ⟨40903,[31,37,127,367,8191,13183,40903],0,⟨376092633607471234479497387158731780784128000,188351463262558819973830331010008892832307391⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z200 : ¬Viable c23 r200 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r200 233 0x3fa2ffd69de54e22fffe6dcf6a94a8654fc8a9a3568f82addb89c4c9545c2a2ece36b80f6bc2b35b2ddfd798a8944248ed6951a4bbd434b593675baa492c94bcda9a66d4c2946c7ebc74b9d72aebe56bf52d5e3edd18b69675623cb06ac9a277f454107c389de601ec3cb0c2f11f7a743c9cae0133c0eabf6e63f9f07f7237d81b936d91154e308cb2 0xfffbfff5f7feffffffffffffffffffffffffffffffffffeffffffffebf [] (by decide +kernel) (closed_nil _)
private def r201 : St := ⟨13183,[31,37,127,367,5113,8191,13183],0,⟨9194519695078017662807974456256888832000,4604832488144117056788752194460281466697⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z201 : ¬Viable c23 r201 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r201 204 0x7faf5cba1d51abdde1ba7948a7bf3e58d57bcaed7142a574a2ad295476cae8a96d23360ba3c4ecef2cfb51d2a5b3651a628f2c2cb9687f2e6d82d9c5075b15f15754bc12524068e368ff95fab54266d8ddc4b7bbf35ee56b7182e8fe804b57a30a7bdea749073189ef77452fd5ab863811fcd5ee968563232 0xfefffffffffffffffffffffffffffffffffffffffffffffffff [r200] (by decide +kernel) (closed_cons z200 (closed_nil _))
private def r202 : St := ⟨8191,[31,37,103,127,367,5113,8191],0,⟨697399855512592359132886412034048000,349300803166511192959777910525698359⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z202 : ¬Viable c23 r202 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r202 315 0x7fee440869350157832d7da5637f2795103e44c64e204448c5bb5ab78f7655a89f76f02deffe9071b2a2b0f1a60cc74962abeadd25bb496da5aff99f83dae2ff2b10988d9c2e1f2b51fffc6f735cbeee4d6bffd369780c8079ef7bc3edb92e52034194ed7439f05946fbb186e3f3ca4f188602f78c68fe5ff1d33b4e7bc6c2c1e3ffffaaaf7ebfb84f2fb91bdd6447118f1b4af9b07998d84d81f4fd2bd58803ac704d522de6044e3aca1281399fdd412af7447891a142810 0x7ffffbfeffff7fff7faffffffffffffffffffffffffffffffffffdfa7ffffe7ffffecddf7b7c7f1 [r195,r199,r201] (by decide +kernel) (closed_cons z195 (closed_cons z199 (closed_cons z201 (closed_nil _))))
private def r203 : St := ⟨5113,[31,37,103,127,367,5113],0,⟨85131818299876996964463673344000,42644463822062164932215591567049⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z203 : ¬Viable c23 r203 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r203 149 0xfeb55c4a774b5e7dc6da937ecd56d4ed2a96a38b0f1b3d4e3fd4d985db8764c813b63f29a44f75405dcb642d1dbf4ccdbef1469b7abff9420dfc72bd1d91b869513af7c6679a78efae79e98c59fd7560b7f867ae276479b 0x1fffffffdfffeffffbffffffffffffffffffff [r202] (by decide +kernel) (closed_cons z202 (closed_nil _))
private def r204 : St := ⟨8191,[31,37,103,127,367,2557,8191],0,⟨136370718715798271242253893632000,68316214192550595141751987194543⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z204 : ¬Viable c23 r204 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r204 180 0x1ffba7ef93afe347faa15a5835a53f1c7925b0eeb149a424efd56baba94c72b174cd2b797d6aa000ffaf5303f2815bc3983869d8ddfbb85deed939586dab3e6b3c7f206b0dbdc8763c087c2c24e3fbf2bff55a631c96388befe633fdbbe0da9e067c93b63c4d3ca 0xffffffffffffffffffffffffffffcefffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r205 : St := ⟨2557,[31,37,103,127,367,2557],0,⟨16646816249487093657501696000,8340399730503063745788302673⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z205 : ¬Viable c23 r205 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r205 335 0xfa1d2ee0c717da52cdf36a983f5fd454d2d9311cbf2611e58252fa6a5764a5a49485d75816d067afd5e5603ecae7b697dbb8f65ce8f7827246c6ebc9fdf979b3fed76234abed5aff9b5b72a56fb4ec81e19c48d4bd6abad6f9cbedc3673bdc07cdafb8ab87f7661470982e66577f08df3155e42d5ea434668ea6f964a7a862af13b7cdbb339e1b84f9bc061d346c78f437a3ded3c3ffff77f6a8e5c420df0ae17a3ff956f339b964315a85dd3dc37818b889eaa9c858b05d0fbb7f247425418b0fa911 0x5ffffffffffffffefffffffffffffffffffffffffffffff7bffffde99ffecfffff20ff4fff43ffffffff [r203,r204] (by decide +kernel) (closed_cons z203 (closed_cons z204 (closed_nil _)))
private def r206 : St := ⟨3967,[37,103,127,367,1279,3967],0,⟨25822739201706328238063616000,12939525119634592835174891163⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z206 : ¬Viable c23 r206 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r206 387 0xab7f7cd6f3c889ffee9025b9337694167eff4de7764db7808001335c808f6b8ec26d6958f6018d3f2653d36c3d3672a01a6507dbdbd4dff61ccb35b89e18c3f6c431c6bb93f92bdfa9fea63e9edbcb2586035fc509486d480003527795a2aa8d5b4d75f8d40abedee654c94d79e4f9dba365fede1e4b7a0ce8ad771d6dc4aee16dee8e7b7ed2371635e64f55c1281b2f1ff1674ba691af045ef8d8335f4ca96f1492c7e202e8b36b84a3e36c703b27959cb7a9d69e986d65929a1bba1b7fedcc8a016c897258c6529eda5ea6c7c847834274b401f704af833631e9c55a2f96c71ce95ab 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r207 : St := ⟨1279,[31,37,103,127,367,1279],0,⟨6507746774623570624512000,3261791056121651836444389⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z207 : ¬Viable c23 r207 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r207 34 0x7fa143fefd4a534ad614affef3f3aff81078cb2 0x33fffffff [r205,r206] (by decide +kernel) (closed_cons z205 (closed_cons z206 (closed_nil _)))
private def r208 : St := ⟨367,[31,37,103,127,367],1,⟨5084177167674664550400,2550266658421932632091⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z208 : ¬Viable c23 r208 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r208 173 0x79ba9eda1428744a41db8634f17377ffcc9e9fd20813d80db982a8aef3b1f26bff34ab4a0a4ef7a82c3575c515527297daa1e56d6aa12eb380af8c6bc39278f1bad7e45e0f3bde7bc566fabde63667411b2d8b3a06bfb376def6a2fe6396ea4553c962851 0x1f8fff67ae6c2cfffffffffffffffffffef7ffeffffd [r155,r187,r190,r207] (by decide +kernel) (closed_cons z155 (closed_cons z187 (closed_cons z190 (closed_cons z207 (closed_nil _)))))
private def r209 : St := ⟨1048573,[37,127,823,1471,2557,7927,8191,131071,1048573],0,⟨254719723636010475302293987420570271013649101559858987008000,127563703890813394115581124068842314145882640225873445573229⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z209 : ¬Viable c23 r209 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r209 210 0x1fffffff9fdbfc4b56e0a873cade1e0cad80e3f13091ffff7e971fe9c55d92bea0fc6c7795078737940aa34a5dd8e3b9c7065f9ab95590acb1d33c6e2bfff10bbb2c408af8fd0a28d3de1a78c38930f701c85b0ff0a1ed78f5febfbaca8c00806611222ef9839f2ab5f455f53fd65febd6ad1d218891b72 0x3ffdffff90fffbfb7ff7c7753effefffffffeffffffffc5ff5f28 [] (by decide +kernel) (closed_nil _)
private def r210 : St := ⟨524287,[37,127,823,1471,2557,7927,8191,131071,524287],0,⟨242920121647123117016342182259497442253621681979392000,121654576162855036431017319794465730231355032244653873⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z210 : ¬Viable c23 r210 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r210 388 0xffcdfd2f6fda2fa7541e296888923fc539b4519fe9444f0b5616c24f7d765e1d0511d0ffa227a37fff6309ed09fff9768d69dd0302c31c6be488302cf5da7dfff8b3fabb26a924a8e294e7db3bced83fcfe18d9cb8d318ee891cf51fead69b4bb6e9c4bde556efb829441e044cb963a6729967e84d10646925396ebe8f0bffa7796213052c8d99a762d8d0d630587b45e3784fe7261278bd97b5007bfffdffff7e308dadd8b0431e89f094592e3e1deeb0657c9cdaf0ccc9bf3f34ca753b8579c2c9ff97ff92583aa55a1b0c4e5a04698d7476d4d3ffc5c5be031deef8f3acb34eb2 0xfffffffffffff1fbfbfebebf2f11ffff043ffbeffe7bfff93ffffffffffffffffbfff6ff9a3fffc7fffffffffffff7ffe [r209] (by decide +kernel) (closed_cons z209 (closed_nil _))
private def r211 : St := ⟨131071,[37,127,823,1471,2557,7927,8191,131071],0,⟨463333361906286462814983715552325138575785984000,232038132097219722081641009207677722757487849679⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z211 : ¬Viable c23 r211 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r211 185 0x3ff0f0affc3d6813187f8b812617226b685edea7669370cd5a5ba94420f35e18bee66f8e95adbbcfb09a7ae7fabaa52faa8e8f7197d8a7655a5aead85d9bf090f97fcbd56a1a8ac7fe576b6fcdc028fe98b7e9d9e5479600a98a383ce7b0f1221e1894a2634fa28ce875430 0x1ffffffffffffffffffffdffdfffffffffffffffffffffd [r210] (by decide +kernel) (closed_cons z210 (closed_nil _))
private def r212 : St := ⟨8191,[37,127,823,1471,2557,7927,8191],0,⟨3534953017473499014396543239992714985472000,1770323962563951767222658018994878522003249⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z212 : ¬Viable c23 r212 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r212 40 0x7e7ff36fafe6fcdde6998c16a52f6f1e6733a5d52ae811 0xfffffffffd [r211] (by decide +kernel) (closed_cons z211 (closed_nil _))
private def r213 : St := ⟨7927,[37,127,823,1471,2557,7927],0,⟨431512819515807985155828032225673216000,216130382439745057651404958978742341839⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z213 : ¬Viable c23 r213 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r213 3 0x41433 0x5 [r212] (by decide +kernel) (closed_cons z212 (closed_nil _))
private def r214 : St := ⟨2557,[37,127,823,991,1471,2557],0,⟨54428963107442985009564585295872000,27265091767345156761877754381070057⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z214 : ¬Viable c23 r214 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r214 18 0x73c34d74121ce7935665603 0x3efff [r213] (by decide +kernel) (closed_cons z213 (closed_nil _))
private def r215 : St := ⟨1471,[37,127,823,991,1279,1471],0,⟨21277937102206014468164419584000,10662922083435728103980349777501⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z215 : ¬Viable c23 r215 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r215 6 0xf4cad032 0x3d [r214] (by decide +kernel) (closed_cons z214 (closed_nil _))
private def r216 : St := ⟨1279,[23,37,127,823,991,1279],0,⟨14455120313998651133263872000,7248757364674186338531848931⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z216 : ¬Viable c23 r216 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r216 5 0xf3550a 0x1d [r215] (by decide +kernel) (closed_cons z215 (closed_nil _))
private def r217 : St := ⟨991,[23,37,127,823,991],1,⟨11293062745311446197862400,5667519440714766488296989⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z217 : ¬Viable c23 r217 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r217 4 0x1fca01 0xd [r216] (by decide +kernel) (closed_cons z216 (closed_nil _))
private def r218 : St := ⟨823,[23,31,37,127,823],1,⟨11384135831967183667200,5718990353899865275779⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z218 : ¬Viable c23 r218 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r218 14 0x7b7a9bb79543c2c9a6 0x3fef [r217] (by decide +kernel) (closed_cons z217 (closed_nil _))
private def r219 : St := ⟨127,[23,31,37,103,127],1,⟨13815698825202892800,6948955472539325973⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z219 : ¬Viable c23 r219 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r219 98 0x7b9efa0cc8c79cb3bb172c4b999d32ceb773d77258bdceb35f99fb9aec61edb95432adac1a0034e6def74decf3daaa133678a5f6b0ce31a2a810 0x3dffffffffffffffffffffffd [r208,r218] (by decide +kernel) (closed_cons z208 (closed_cons z218 (closed_nil _)))
private def r220 : St := ⟨103,[23,31,37,103],1,⟨107935147071897600,54716184823144299⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z220 : ¬Viable c23 r220 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r220 4 0xff430 0xd [r219] (by decide +kernel) (closed_cons z219 (closed_nil _))
private def r221 : St := ⟨37,[23,13,31,37],1,⟨1037837952614400,531225095370333⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z221 : ¬Viable c23 r221 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r221 6 0x3ea850a18 0x31 [r70,r131,r220] (by decide +kernel) (closed_cons z70 (closed_cons z131 (closed_cons z220 (closed_nil _))))
private def r222 : St := ⟨367,[61,103,127,151,367],1,⟨1260875937583316808499200,634878545695254634437573⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z222 : ¬Viable c23 r222 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r222 346 0x3cdd3a6e73fea2eca54158ff9fd5ab96a7a306e90c68c3c7bb2c35c1c00615aeddc00380afff4ec5eebd6bc026bb176948542da7fd5a1a36cdae8635c0f7d3d88ad3bbab5f076fff42ad7106b0cdec7d0f1a878fd30b3a7de75fea453a38ecb336cdf0ec3c60451214c5f6de9c8687f87c5f2abb34f24ca7b6a1377d829bd95e1fdec39e3f9bfda34d5beb5b3f4c599e76df37b70893d2486c9731fdbfa9cda232ac49cc3f8f931bd08c719f0807453fe8f8c7ffd31edcf1a38ff9e3dae5d7658696065b2c2db 0x3ffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffb37ffffe1fec2b774bb8efe3f [] (by decide +kernel) (closed_nil _)
private def r223 : St := ⟨151,[23,61,103,127,151],1,⟨3426293308650317414400,1729914293447560311819⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z223 : ¬Viable c23 r223 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r223 196 0x3dbca1fe2856992ffaa05ac5b5ac4a5e2d63062abcd195aaad8f9b735b545af7fa1169bce832d37f4e6785954165426362cea0bafb3e62c0a414d2739acb5bd83ac8fe6beaff588d0280350f393e1508cccef3172ecd65fc8822e0279b4b17d9adf334af354f7f3c8c7648d563dd14a8cb9cc71cf1 0xefffffffffffffffffffffffffffffcfffffffffff7ffffff [r222] (by decide +kernel) (closed_cons z222 (closed_nil _))
private def r224 : St := ⟨127,[23,19,61,103,127],1,⟨22541403346383667200,11456386049321591469⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z224 : ¬Viable c23 r224 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r224 6 0x1fd73413 0x3d [r223] (by decide +kernel) (closed_cons z223 (closed_nil _))
private def r225 : St := ⟨103,[23,19,61,103],1,⟨176104713643622400,90207764167886547⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z225 : ¬Viable c23 r225 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r225 2 0xd0e 0x1 [r224] (by decide +kernel) (closed_cons z224 (closed_nil _))
private def r226 : St := ⟨61,[23,13,19,61],1,⟨1693314554265600,875803535610549⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z226 : ¬Viable c23 r226 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r226 2 0x1a1c 0x1 [r225] (by decide +kernel) (closed_cons z225 (closed_nil _))
private def r227 : St := ⟨31,[23,13,19,31],1,⟨27311525068800,14357435010009⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z227 : ¬Viable c23 r227 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r227 3 0x6850a 0x0 [r221,r226] (by decide +kernel) (closed_cons z221 (closed_cons z226 (closed_nil _)))
private def r228 : St := ⟨19,[23,13,19],1,⟨853485158400,463143064839⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z228 : ¬Viable c23 r228 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r228 3 0x7d0a 0x1 [r227] (by decide +kernel) (closed_cons z227 (closed_nil _))
private def r229 : St := ⟨13,[23,13],2,⟨42674257920,24375950781⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z229 : ¬Viable c23 r229 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r229 2 0x1a01 0x0 [r228] (by decide +kernel) (closed_cons z228 (closed_nil _))
private def r230 : St := ⟨7,[23,7],2,⟨3048161280,1875073137⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z230 : ¬Viable c23 r230 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r230 4 0x1eca18 0x5 [r229] (by decide +kernel) (closed_cons z229 (closed_nil _))
private def r231 : St := ⟨3,[23],2,⟨381020160,267867591⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z231 : ¬Viable c23 r231 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r231 2 0x1a03 0x1 [r230] (by decide +kernel) (closed_cons z230 (closed_nil _))
private def r232 : St := ⟨3,[29],1,⟨476275200,337746093⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z232 : ¬Viable c29 r232 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r232 79 0x1e9eaa62e3eaf5fee9676df03804c79b5346ff5efffbf49a8f3996c99b4dfaac8d7fdded3e9e001d008675cc0e63 0x7fffffffffffdb9deeff [] (by decide +kernel) (closed_nil _)
private def r233 : St := ⟨3,[41],2,⟨5334282240,3342521679⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z233 : ¬Viable c41 r233 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r233 2 0xf8b2 0x3 [] (by decide +kernel) (closed_nil _)
private def r234 : St := ⟨8191,[73,103,487,751,5119,8191],0,⟨15244523696850396344573497442304000,7635359299669768587586460425662759⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z234 : ¬Viable c47 r234 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r234 391 0x4cc1ffd5ca50e68e9add59d8d7ab3742258398d21422c4cc10ff7bba66a539da07ce6c07b90d582deb56c94b67635a0f3b732d26edbe9076d1af0e5c5c96c934bf3db4941c0baafc817101b94d1ecc806652957b232ff558796d3c669ab7a216766f7750e6dfaf724de26e9fe65487f2bcb1ce86ddf090685a448e9f4f964d6c3a62175cb647fedafcd137841175069cc3bda505078c662d99bddd7859fb2e4429a378ec18a70bf85b3ae9e691b57be748571420566fd4de0d12ab166d368d3e0f020024c5d724f85b9efa708bf3f3b7beb5ed979f6029eeb7be4408e32149bab3ccd4d89824edbb11a20 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fff7fdffffff [] (by decide +kernel) (closed_nil _)
private def r235 : St := ⟨5119,[73,103,487,751,5119],0,⟨1860903771588183147530944512000,932164485370500376948658335449⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z235 : ¬Viable c47 r235 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r235 62 0x1cf5943ec43eb5fac69df20eb0085533551522a832c548ff6f24d1cae95b6f846858f1c0 0x3bfffffffffdfdef [r234] (by decide +kernel) (closed_cons z234 (closed_nil _))
private def r236 : St := ⟨15583,[73,103,6007,8191,15583],1,⟨278774318165748670393763861702796902400,139621741830101836575397811206936581441⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z236 : ¬Viable c47 r236 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r236 365 0x7f2751fff357cf70159d7fda2e949995cafd73434af27a23078c1400034f32f2367fd13649d30e3ac7c656130e7d175421119799e0637160b0c8a05fb65660cd64b0fc8279f9dcaf3bdc9166f6b0d717fba7f752744e1ed3d8f61dd136614c7c3df1106c04f6f3d3a1e023e83362c898fdfa904c2b1e3652d9f904a33cf37b949b3cfb120599fdf28c36c47ff1bdcb7bde8736acb7fb7b53fe2ed053daefee43724862b7672df2b2c9a6459d0967dbe3149fc876e2e9f3a3b989aee8cc42d6e8b28d8b42469703ddbb7ffe470b25e1400ef509d64332201 0x1fffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffbffbfffffdffffff1f7ff7ffff9f [] (by decide +kernel) (closed_nil _)
private def r237 : St := ⟨8191,[73,103,487,6007,8191],1,⟨17888495775522886960585463404953600,8959875622800605568593840159592927⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z237 : ¬Viable c47 r237 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r237 197 0x7fb0e874feb9b78a9015e429def1caf0a4bf4a7389cf83bb6efde3cf52b1bade1e9bfffd6b72de65a2e67a84ef052667fca05ffbdaa0c78d076aaaab6aab910b197ebffeaa0e55f70299ff0fba961f1577c97892184febdffa93f34b5dfe56b60530dabaee4d59b592a4a32f022656 0x1effffffffffffffffffffffffffffffffffffffffffffffff [r236] (by decide +kernel) (closed_cons z236 (closed_nil _))
private def r238 : St := ⟨6007,[73,103,487,6007],1,⟨2183654269473008662180842700800,1093868346087242774825276542497⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z238 : ¬Viable c47 r238 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r238 47 0x3d1859822108ddb49ebbb1f1eb4ac04a028d750f3f5d8519472ca1b 0x7ffffffffffd [r237] (by decide +kernel) (closed_cons z237 (closed_nil _))
private def r239 : St := ⟨751,[73,103,487,751],1,⟨363457767888317021002137600,182098942248583781392588071⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z239 : ¬Viable c47 r239 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r239 170 0xfe897e7abdfbe329f059fbb12ff9c0ff014abde3ffff541d1993c4e1719adc41f20516e679779acb66fc94a913a42686739fda8d0fa6b6cbf18a4b26d6c4c3c258cff4aa36b55b65b5e8bc25260c65066bfbcb116cd9beed76bfe5197d18319aa851 0x3ffffffffffffffffffffbffffffffffffffffffffd [r235,r238] (by decide +kernel) (closed_cons z235 (closed_cons z238 (closed_nil _)))
private def r240 : St := ⟨487,[47,73,103,487],1,⟨483321499851485400268800,242475289279072944597321⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z240 : ¬Viable c47 r240 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r240 129 0x1ffe7f573f8a84b10bb377ddf847bb217ffb17df12d952f13582caf25739e44e5810cbaebcabc08a2199e35f91accf745444ebccbc2ef0b3947585dc0e40885004f4d294b6ab19621412 0x1fffffffef7fffffffffffffffffffffd [r239] (by decide +kernel) (closed_cons z239 (closed_nil _))
private def r241 : St := ⟨103,[47,61,73,103],1,⟨990412909531732377600,497895871209595368783⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z241 : ¬Viable c47 r241 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r241 249 0x7ffd323f5cf579eb2208fab7f3b66cb676b62922f43d38cd24b2fb8917574dd44825ec5420b29f01415b4624ad3fd1e1899d873de4d757aa883595f4082bb10762e95afd355a71c936202bc105402eff4b4b9f5e4e6b9394591fda9d5f51c397ca878890ad20c11faf2734477cbf287889c11d4a269b10d45a69a1ac9a08e101bebd33c8dae494f31fa8145604e84cd90ea810 0x1ffffffffffffffffffffffffffffffffffff76fff6757fefefffffffffdffd [r240] (by decide +kernel) (closed_cons z240 (closed_nil _))
private def r242 : St := ⟨73,[47,13,61,73],1,⟨9523201053189734400,4833940497180537561⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z242 : ¬Viable c47 r242 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r242 149 0xffff3fff9b88cf554f67a68358c7c4005d31bab32b95fc0ac701c9f5aac3285d6aea2ad9a0720acac2a3c3a6ba9fe416d46714a78e014c774ccd166d67cdaa02c0effe6fdcdce53b3c1a9b82d1cb15a379e26ae9270b2a1c 0x1ffffffffffffffffffffffffffffffffffffd [r241] (by decide +kernel) (closed_cons z241 (closed_nil _))
private def r243 : St := ⟨61,[47,13,37,61],1,⟨128691906124185600,66218362975075857⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z243 : ¬Viable c47 r243 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r243 4 0x26ea1c 0xd [r242] (by decide +kernel) (closed_cons z242 (closed_nil _))
private def r244 : St := ⟨37,[47,13,31,37],1,⟨2075675905228800,1085546934017637⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z244 : ¬Viable c47 r244 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r244 4 0xaa50a 0xc [r243] (by decide +kernel) (closed_cons z243 (closed_nil _))
private def r245 : St := ⟨31,[47,13,19,31],1,⟨54623050137600,29339106324801⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z245 : ¬Viable c47 r245 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r245 2 0xd0e 0x0 [r244] (by decide +kernel) (closed_cons z244 (closed_nil _))
private def r246 : St := ⟨19,[47,13,19],1,⟨1706970316800,946422784671⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z246 : ¬Viable c47 r246 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r246 2 0x1a0c 0x0 [r245] (by decide +kernel) (closed_cons z245 (closed_nil _))
private def r247 : St := ⟨13,[47,13],2,⟨85348515840,49811725509⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z247 : ¬Viable c47 r247 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r247 2 0x1a01 0x1 [r246] (by decide +kernel) (closed_cons z246 (closed_nil _))
private def r248 : St := ⟨7,[47,7],2,⟨6096322560,3831671193⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z248 : ¬Viable c47 r248 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r248 3 0xfa18 0x1 [r247] (by decide +kernel) (closed_cons z247 (closed_nil _))
private def r249 : St := ⟨3,[47],2,⟨762040320,547381599⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z249 : ¬Viable c47 r249 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r249 2 0x1a03 0x1 [r248] (by decide +kernel) (closed_cons z248 (closed_nil _))
private def r250 : St := ⟨18541,[59,61,103,8191,18541],0,⟨24070371630825317001408282624000,12054979589827611211004878698687⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z250 : ¬Viable c59 r250 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r250 114 0x7f6e76e5ae200ab17e66eb8d6e5f028c0ce803df30573d7b362564d9cf53901ea847b0a517c0eec3fae09af754b96f72141ddf2ed6ce3a62e155bb9db759afdc06951 0x3ffffffffffffffefffffffffffff [] (by decide +kernel) (closed_nil _)
private def r251 : St := ⟨26161,[59,61,73,8191,26161],0,⟨33962305177739830837603467264000,17009347988214235310452436850027⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z251 : ¬Viable c59 r251 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r251 58 0x3ffea55b506e1e6d6abebea5699b5e752ce6ec824873956f7a8dc73a9dc16076191a 0x3ffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r252 : St := ⟨8191,[59,61,73,103,127,8191],0,⟨1298154008781432261967872000,650179579840764317512802907⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z252 : ¬Viable c59 r252 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r252 395 0x3c7428345d5794ad2a624227effe8abf9404739a91ce74b8acbf0997b21c47334dd9adcd7abcc11ebfab4de4a7f53b066ab408547fea5503502edcf70d9cbdec124c037f5fd568ad8a15fcaf114f3d354e6a03806c0575cba4cf6b55f561d8d5566fe97f2bf33f07e670a83a8a6544e916cac48a6606d3cd7bef2369afd75fe95b56ae9527c83c0d896459cd0069d9931a7cf3ceceb31b3b3c53c836fc03596d47eceb38e3db3574bd5a0757f99c2a3ffd2ac88ff5fd44417bc6ab3d4d6fbb02f1486bcb3f547d765f162b463b4abf5e9d6362f519557d8b5c8e45dfae04fb58ecc21cb1 0x67ffffffffffffea7fffff7fbfbdfffffffffffffff9f7fffffffffffffcffffffffffffffffffffffffffffcffffffffff [r250,r251] (by decide +kernel) (closed_cons z250 (closed_cons z251 (closed_nil _)))
private def r253 : St := ⟨127,[59,61,73,103,127],0,⟨158466065525077180416000,79377314105819108474277⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z253 : ¬Viable c59 r253 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r253 14 0xff9433b3ea99b1412 0x3ffd [r252] (by decide +kernel) (closed_cons z252 (closed_nil _))
private def r254 : St := ⟨103,[59,61,73,103],0,⟨1238016136914665472000,625018221305662271451⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z254 : ¬Viable c59 r254 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r254 2 0xd05 0x1 [r253] (by decide +kernel) (closed_cons z253 (closed_nil _))
private def r255 : St := ⟨73,[59,13,61,73],0,⟨11904001316487168000,6068138070928759917⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z255 : ¬Viable c59 r255 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r255 2 0xd04 0x1 [r254] (by decide +kernel) (closed_cons z254 (closed_nil _))
private def r256 : St := ⟨61,[59,13,37,61],0,⟨160864882655232000,83125179053818629⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z256 : ¬Viable c59 r256 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r256 2 0xd0e 0x1 [r255] (by decide +kernel) (closed_cons z255 (closed_nil _))
private def r257 : St := ⟨37,[59,13,31,37],0,⟨2594594881536000,1362707853341289⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z257 : ¬Viable c59 r257 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r257 2 0x1a0c 0x1 [r256] (by decide +kernel) (closed_cons z256 (closed_nil _))
private def r258 : St := ⟨31,[59,13,19,31],0,⟨68278812672000,36829941982197⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z258 : ¬Viable c59 r258 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r258 2 0xd0e 0x1 [r257] (by decide +kernel) (closed_cons z257 (closed_nil _))
private def r259 : St := ⟨19,[59,13,19],0,⟨2133712896000,1188062644587⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z259 : ¬Viable c59 r259 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r259 2 0x1a0c 0x1 [r258] (by decide +kernel) (closed_cons z258 (closed_nil _))
private def r260 : St := ⟨13,[59,13],1,⟨106685644800,62529612873⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z260 : ¬Viable c59 r260 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r260 2 0x1a01 0x1 [r259] (by decide +kernel) (closed_cons z259 (closed_nil _))
private def r261 : St := ⟨7,[59,7],1,⟨7620403200,4809970221⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z261 : ¬Viable c59 r261 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r261 2 0x3433 0x1 [r260] (by decide +kernel) (closed_cons z260 (closed_nil _))
private def r262 : St := ⟨3,[59],1,⟨952550400,687138603⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z262 : ¬Viable c59 r262 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r262 2 0x1a03 0x1 [r261] (by decide +kernel) (closed_cons z261 (closed_nil _))
private def r263 : St := ⟨3,[83],2,⟨10668564480,6766568277⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z263 : ¬Viable c83 r263 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r263 2 0xf8b2 0x3 [] (by decide +kernel) (closed_nil _)
private def r264 : St := ⟨3,[113],1,⟨36196915200,25004857299⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z264 : ¬Viable c113 r264 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r264 3 0x1ce63 0x1 [] (by decide +kernel) (closed_nil _)
private def r265 : St := ⟨3,[149],0,⟨2381376000,1735316133⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z265 : ¬Viable c149 r265 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r265 2 0x1e3 0x3 [] (by decide +kernel) (closed_nil _)
private def r266 : St := ⟨3,[167],2,⟨21337128960,13614661473⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z266 : ¬Viable c167 r266 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r266 2 0xf8b2 0x3 [] (by decide +kernel) (closed_nil _)
private def r267 : St := ⟨3,[191],2,⟨3048161280,2224465647⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z267 : ¬Viable c191 r267 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r267 10 0xfe9cce60703 0x39f [] (by decide +kernel) (closed_nil _)
private def r268 : St := ⟨3,[227],1,⟨72393830400,50230996521⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z268 : ¬Viable c227 r268 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r268 3 0x16e63 0x1 [] (by decide +kernel) (closed_nil _)
private def r269 : St := ⟨3,[239],1,⟨3810201600,2783493663⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z269 : ¬Viable c239 r269 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r269 7 0x3d9cc0e63 0x7f [] (by decide +kernel) (closed_nil _)
private def r270 : St := ⟨3,[311],2,⟨554765352960,329605247517⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z270 : ¬Viable c311 r270 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r270 4 0xfe611 0x7 [] (by decide +kernel) (closed_nil _)
private def r271 : St := ⟨3,[383],2,⟨6096322560,4460577711⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z271 : ¬Viable c383 r271 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r271 8 0x3f2ce60703 0x9f [] (by decide +kernel) (closed_nil _)
private def r272 : St := ⟨3,[389],1,⟨693456691200,412271515383⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z272 : ¬Viable c389 r272 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r272 4 0xfe611 0xf [] (by decide +kernel) (closed_nil _)
private def r273 : St := ⟨3,[419],1,⟨53342822400,34158941061⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z273 : ¬Viable c419 r273 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r273 1 0x23 0x1 [] (by decide +kernel) (closed_nil _)
private def r274 : St := ⟨3,[443],1,⟨5357143449600,3627031999893⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z274 : ¬Viable c443 r274 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r274 4 0xf1e63 0x5 [] (by decide +kernel) (closed_nil _)
private def r275 : St := ⟨3,[479],1,⟨7620403200,5578633743⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z275 : ¬Viable c479 r275 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r275 6 0x5bcc0e63 0x3f [] (by decide +kernel) (closed_nil _)
private def r276 : St := ⟨3,[569],0,⟨180984576000,125909414187⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z276 : ¬Viable c569 r276 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r276 2 0x3c3 0x3 [] (by decide +kernel) (closed_nil _)
private def r277 : St := ⟨3,[599],0,⟨9525504000,6976203783⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z277 : ¬Viable c599 r277 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r277 2 0x1e3 0x3 [] (by decide +kernel) (closed_nil _)
private def r278 : St := ⟨3,[617],2,⟨114281662709760,67352871655797⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z278 : ¬Viable c617 r278 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r278 4 0x14e611 0x7 [] (by decide +kernel) (closed_nil _)
private def r279 : St := ⟨3,[743],2,⟨377971998720,268251922761⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z279 : ¬Viable c743 r279 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r279 5 0xf60703 0x3 [] (by decide +kernel) (closed_nil _)
theorem closed_11 : ¬Viable (fiveCfg [3,11,79,157,313]) (fiveRoot [3,11,79,157,313] [11] 2) := z56
theorem closed_23 : ¬Viable (fiveCfg [3,23,79,157,313]) (fiveRoot [3,23,79,157,313] [23] 2) := z231
theorem closed_29 : ¬Viable (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) := z232
theorem closed_41 : ¬Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) := z233
theorem closed_47 : ¬Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2) := z249
theorem closed_59 : ¬Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1) := z262
theorem closed_83 : ¬Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) := z263
theorem closed_113 : ¬Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) := z264
theorem closed_149 : ¬Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) := z265
theorem closed_167 : ¬Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) := z266
theorem closed_191 : ¬Viable (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) := z267
theorem closed_227 : ¬Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) := z268
theorem closed_239 : ¬Viable (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) := z269
theorem closed_311 : ¬Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) := z270
theorem closed_383 : ¬Viable (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) := z271
theorem closed_389 : ¬Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) := z272
theorem closed_419 : ¬Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) := z273
theorem closed_443 : ¬Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) := z274
theorem closed_479 : ¬Viable (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) := z275
theorem closed_569 : ¬Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) := z276
theorem closed_599 : ¬Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) := z277
theorem closed_617 : ¬Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) := z278
theorem closed_743 : ¬Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) := z279
end FiveLarge.Packed

/-
The path weights, edge estimates and 5-adic budget come from MatriX-'s PR #39114.
The argument below only needs that one supplier of 3 is large. This
proves the uniform supplier bound required by Aryan-Poonacha's PR #39239.
-/
namespace FiveFourSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
def beta (q : ℕ) : ℚ :=
  if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]

set_option maxHeartbeats 2000000 in
theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [beta]
  · rw [beta_default h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < beta p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds hp).1

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 759 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 759) (by norm_num) (hlarge hd) hB (by norm_num [beta])
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
  · have he : beta c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace FiveFourSupplier, after beta, beta_bounds, beta_pos.
-- Assumes the same opens as the core proof.
private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ beta q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds hq.two_le).1]

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 4 := by
  have hb := budget5 hP hP5 E hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    beta q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 199 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 499 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds hq.two_le).2
    calc beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, beta q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, beta q ≤ beta 79 * beta 19 * (251/250 : ℚ)^2 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, beta q ≤ ∏ q ∈ insert 79 U, beta q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 3 := by omega
  have hp79 : (0 : ℚ) ≤ beta 79 := (beta_pos (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ beta 19 := (beta_pos (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ beta 19 := by norm_num [beta]
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos hqP.1.two_le).le, beta_smooth625 hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (beta 79) (beta 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 2 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, beta q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^2 := by ring
      _ ≤ beta 19 * (251/250)^2 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

set_option maxHeartbeats 4000000 in
theorem supplier_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) {r : ℕ} (hrP : r ∈ P) (hr3 : 3 ∣ r + 1) : r ≤ 758 := by
  by_contra! hrlarge
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 759 ≤ p := by
    intro p hp hp3
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      beta c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
    intro p hp c hc hd hmin _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hmin 3 Nat.prime_three (by decide) (by decide)) (hlarge p hp)
      (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E beta
    (fun p hp => beta_bounds (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound beta M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by norm_num [beta])
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 hP h5 E hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, beta q ≤
      ((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047)) *
      (beta 79 * beta 19 * (251/250)^2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) beta]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by norm_num [beta])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, beta q := by
    norm_num at hmain ⊢
    exact hmain
  have hpower : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have htime : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hcoefficient := mul_le_mul_of_nonneg_right htime (by norm_num : (0 : ℚ) ≤ 626 / 625)
  have htotal := hmain'.trans
    (mul_le_mul hcoefficient hprod
      (Finset.prod_nonneg fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (by positivity))
  norm_num [beta] at htotal

theorem supplier_of_unitaryPerfect_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n)
    (hq : q.Prime) (hqd : q ∣ n) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1) :
    q ≤ 758 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, hq5⟩
  exact supplier_le hP h5 E ha hqP hq3

end FiveFourSupplier

namespace FixedSupplierHigh

theorem exists_prime_two_mod_three (x : ℕ) (hx : x % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p % 3 = 2 := by
  revert hx
  induction x using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    by_cases hp2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,hp2⟩
    · have ha : a % 3 = 2 := by
        rw [Nat.mul_mod] at h
        have hv := Nat.mod_lt p (by decide : 0 < 3)
        interval_cases hpr : p % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.trans (dvd_mul_left _ _),hm⟩

theorem large_prime_supplier {a : ℕ} (ha : 0 < a) (hhigh : 8192 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ 3 ∣ p + 1 ∧ 16384 < p := by
  obtain ⟨t, ht⟩ := hhigh
  have he : 2 ^ a = 4 ^ (4096*t) := by
    rw [ht, show 8192*t = 2 * (4096*t) by ring, pow_mul]
    rfl
  have hmod : (4:ℕ)^(4096*t) ≡ 1 [MOD 3] :=
    ((show (4:ℕ) ≡ 1 [MOD 3] by decide).pow (4096*t)).trans (by rw [one_pow])
  change (4:ℕ)^(4096*t) % 3 = 1 at hmod
  have hmod' : ((2:ℕ)^a+1) % 3 = 2 := by omega
  obtain ⟨p,hp,hd,hpmod⟩ := exists_prime_two_mod_three _ hmod'
  have hp2 : p ≠ 2 := by
    intro hp2
    exact (even_two.pow_of_ne_zero ha.ne').add_one.not_two_dvd_nat (hp2 ▸ hd)
  have hd' : p ∣ (2^t)^(2^13) + 1 := by
    rw [← pow_mul, Nat.mul_comm t (2^13)]
    change p ∣ 2 ^ (8192*t) + 1
    rwa [← ht]
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd'
  have hpos := hp.two_le
  norm_num at hk
  exact ⟨p,hp,hd,by omega,by omega⟩

private theorem twice_dvd {a d : ℕ} (hd : 0 < d) (h : d ∣ a) (hn : a % (2*d) ≠ d) :
    2*d ∣ a := by
  obtain ⟨k,rfl⟩ := h
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · use t
    ring
  · have he : d * (2*t+1) = (2*d)*t + d := by ring
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d < 2*d)] at hn
    contradiction

theorem classes {a : ℕ} (hEven : Even a)
    (hR : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) : a % 4 = 2 ∨ 8192 ∣ a := by
  have he := Nat.even_iff.mp hEven
  by_cases h : a % 4 = 2
  · exact Or.inl h
  right
  have h2 : 4 ∣ a := by omega
  have h3 : 8 ∣ a := twice_dvd (d := 4) (by decide) h2 (hR 2 (by simp))
  have h4 : 16 ∣ a := twice_dvd (d := 8) (by decide) h3 (hR 3 (by simp))
  have h5 : 32 ∣ a := twice_dvd (d := 16) (by decide) h4 (hR 4 (by simp))
  have h6 : 64 ∣ a := twice_dvd (d := 32) (by decide) h5 (hR 5 (by simp))
  have h7 : 128 ∣ a := twice_dvd (d := 64) (by decide) h6 (hR 6 (by simp))
  have h8 : 256 ∣ a := twice_dvd (d := 128) (by decide) h7 (hR 7 (by simp))
  have h9 : 512 ∣ a := twice_dvd (d := 256) (by decide) h8 (hR 8 (by simp))
  have h10 : 1024 ∣ a := twice_dvd (d := 512) (by decide) h9 (hR 9 (by simp))
  have h11 : 2048 ∣ a := twice_dvd (d := 1024) (by decide) h10 (hR 10 (by simp))
  have h12 : 4096 ∣ a := twice_dvd (d := 2048) (by decide) h11 (hR 11 (by simp))
  have h13 : 8192 ∣ a := twice_dvd (d := 4096) (by decide) h12 (hR 12 (by simp))
  exact h13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem high_impossible {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hi : 8192 ∣ a) : False := by
  obtain ⟨p,hp,hd,h3,hbig⟩ := large_prime_supplier (by omega : 0 < a) hi
  obtain ⟨_, hforce, _⟩ := facts hP hK54 E
  have hpf := hforce p hp (by omega) (by simpa using (show p ≠ 5 by omega)) hd
  have hbound := FiveFourSupplier.supplier_le hP h5 E ha hpf h3
  omega

end FixedSupplierHigh

namespace FiveBridge
open Finset FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev Balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 5 ^ 4) * (∏ p ∈ P, (p+1)) = 2 ^ (a+1) * 5 ^ 4 * ∏ p ∈ P, p

structure Family (P : Finset ℕ) (q : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  five_out : 5 ∉ P
  supplier : q ∈ P
  seed : 313 ∈ P
  child : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ P
  unique : ∀ {p r c : ℕ}, p ∈ P → r ∈ P → c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ r+1 → p=r
  square : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → ¬ c*c ∣ p+1
  seed_used : ∀ p ∈ P, ¬ 313 ∣ p+1
  supplier_only : ∀ p ∈ P, 3 ∣ p+1 → p=q
  budget : ¬ 5^4 ∣ ∏ p ∈ P, (p+1)
  weight : (fiveCfg []).lower.val ≤ ∏ p ∈ P, (1+1/(p:ℚ)) ∧
    (∏ p ∈ P, (1+1/(p:ℚ))) < (fiveCfg []).upper.val

set_option maxRecDepth 4096 in
theorem family {a q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P) (hq : q ∈ P) (hq3 : 3 ∣ q+1) (E : Balance a P)
    (ha : 128 ≤ a) (hmod : a % 4 = 2) : Family P q := by
  classical
  obtain ⟨ch, _, un, _, _, sq, seed, used⟩ := facts hP hK54 E
  refine ⟨hP, h5, hq, seed 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun hp hc h2 h5' hd => ch _ hc h2 (by simpa using h5') _ hp hd,
    fun hp hr hc h2 h5' hd he => un _ hc h2 (by simpa using h5') _ hp _ hr hd he,
    fun hp hc h2 h5' => sq _ hc h2 (by simpa using h5') _ hp,
    used 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun p hp hd => un 3 (by decide) (by decide) (by decide) p hp q hq hd hq3, ?_, ?_⟩
  · have d : 5 ∣ 2^a+1 := by
      have ht := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) hmod
      simpa only [Nat.add_comm 1, show (2:ℕ)^2+1=5 by decide] using ht
    intro hpow
    apply kill_v5 hP h5 E d (Finset.Subset.refl P)
    obtain ⟨t, ht⟩ := hpow
    exact ⟨(1+5^4)*t, by rw [ht]; ring⟩
  · have hprod : 0 < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    have hfac : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    have ht : 0 < (2:ℚ)^a + 1 := by positivity
    have hc := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hc
    rw [pow_succ] at hc
    have eq : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (625/313:ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
      rw [hfac]
      field_simp [hprod.ne', ht.ne']
      norm_num at hc ⊢
      nlinarith only [hc]
    rw [eq]
    have hl : (2:ℚ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    constructor
    · rw [le_div_iff₀ ht]
      norm_num [fiveCfg, Frac.val] at hl ⊢
      linarith
    · rw [div_lt_iff₀ ht]
      norm_num [fiveCfg, Frac.val]
      <;> linarith

def seedCheck (f s : List ℕ) (b : ℕ) : Bool :=
  decide f.Nodup && decide s.Nodup && f.contains 3 &&
  s.all (fun c => decide (7 ≤ c) && f.contains c) &&
  f.all (fun c => s.contains c || c == 313 || f.any (fun p => decide (c ∣ p+1))) &&
  decide (b ≤ 3 ∧ 5^(3-b) ∣ (f.map (·+1)).prod)

theorem weight_list (f : List ℕ) (good : f.Nodup) (pos : ∀ c ∈ f, 0<c) :
    (((f.map (fun p : ℕ => p+1)).prod : ℕ) : ℚ) / (f.prod:ℚ) = ∏ p ∈ f.toFinset, (1+1/(p:ℚ)) := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨hout, hn⟩ := List.nodup_cons.mp good
    have hp : 0 < p := pos p (by simp)
    have ht : ∀ c ∈ f, 0<c := fun c hc => pos c (by simp [hc])
    have hd : f.prod ≠ 0 := List.prod_ne_zero (fun h => by have := ht 0 h; omega)
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hout), ← ih hn ht]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd' : (f.prod:ℚ) ≠ 0 := by exact_mod_cast hd
    field_simp
    <;> ring

theorem start {P : Finset ℕ} {q b : ℕ} {f s : List ℕ} (fam : Family P q)
    (hcheck : seedCheck f s b = true) (hf : f.toFinset ⊆ P) :
    Viable (fiveCfg f) (fiveRoot f s b) := by
  classical
  simp only [seedCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, h3⟩, sub⟩, cover⟩, hb, hd⟩ := hcheck
  let T := P \ f.toFinset
  have memT {p : ℕ} (hp : p ∈ T) := Finset.mem_sdiff.mp hp
  have memF (p : ℕ) (hp : p ∈ f) : p ∈ P := hf (List.mem_toFinset.mpr hp)
  have pos (p : ℕ) (hp : p ∈ f) : 0 < p := (fam.prime p (memF p hp)).1.pos
  have hpw : 0 < f.prod := List.prod_pos pos
  have hmw : 0 < (f.map (·+1)).prod := List.prod_pos (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; omega)
  have hw : (fiveRoot f s b).w.val * ∏ p ∈ T, (1+1/(p:ℚ)) = ∏ p ∈ P, (1+1/(p:ℚ)) := by
    rw [show (fiveRoot f s b).w.val = _ from weight_list f hn pos, mul_comm]
    exact Finset.prod_sdiff hf
  refine ⟨T, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hmw,hpw⟩, ?_, ?_⟩
  · exact le_rfl
  · intro c hc
    obtain ⟨hge, hcf⟩ := sub c hc
    exact ⟨(fam.prime c (memF c hcf)).1,hge,Or.inr hcf⟩
  · intro p hp
    obtain ⟨hpp,h2⟩ := fam.prime p (memT hp).1
    have h3p : p ≠ 3 := fun e => (memT hp).2 (e ▸ List.mem_toFinset.mpr h3)
    have h5p : p ≠ 5 := fun e => fam.five_out (e ▸ (memT hp).1)
    have hp7 : 7 ≤ p := by
      by_contra! h
      have hp2 := hpp.two_le
      have : p=4 ∨ p=6 := by omega
      rcases this with rfl | rfl <;> norm_num at hpp
    exact ⟨hpp,hp7,by change 3<p; omega⟩
  · intro p hp c hc h2 h5 hdiv
    have hcP := fam.child (memT hp).1 hc h2 h5 hdiv
    by_cases hcf : c ∈ f
    · rcases cover c hcf with (hcs | hseed) | ⟨r,hr,hd'⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hcs)
      · subst c; exact (fam.seed_used p (memT hp).1 hdiv).elim
      · have he := fam.unique (memT hp).1 (memF r hr) hc h2 h5 hdiv hd'
        exact ((memT hp).2 (he ▸ List.mem_toFinset.mpr hr)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcP, by simpa using hcf⟩)
  · intro p hp r hr c hc h2 h5 d e
    exact fam.unique (memT hp).1 (memT hr).1 hc h2 h5 d e
  · intro p hp c hc h2 h5
    exact fam.square (memT hp).1 hc h2 h5
  · intro p hp
    exact fun h => (memT hp).2 (List.mem_toFinset.mpr h)
  · intro dv
    apply fam.budget
    change 5^(b+1) ∣ ∏ p ∈ P \ f.toFinset, (p+1) at dv
    have de : (f.map (·+1)).prod = ∏ p ∈ f.toFinset, (p+1) := by
      rw [List.prod_toFinset _ hn]
    rw [de] at hd
    have prod := Nat.mul_dvd_mul dv hd
    rw [← pow_add, show b+1+(3-b)=4 by omega, Finset.prod_sdiff hf] at prod
    exact prod
  · rw [hw]; exact fam.weight.1
  · rw [hw]; exact fam.weight.2

end FiveBridge

namespace FiveBridge
open Finset FiveLarge

private theorem case_11 {P : Finset ℕ} (fam : Family P 11) : Viable (fiveCfg [3,11,79,157,313]) (fiveRoot [3,11,79,157,313] [11] 2) := by
  have h11 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h11 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h11,h79,h157,h313⟩

private theorem case_17 {P : Finset ℕ} (fam : Family P 17) : False := by
  have h17 := fam.supplier
  exact fam.square h17 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_23 {P : Finset ℕ} (fam : Family P 23) : Viable (fiveCfg [3,23,79,157,313]) (fiveRoot [3,23,79,157,313] [23] 2) := by
  have h23 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h23 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h23,h79,h157,h313⟩

private theorem case_29 {P : Finset ℕ} (fam : Family P 29) : Viable (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) := by
  have h29 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h29 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h29,h79,h157,h313⟩

private theorem case_41 {P : Finset ℕ} (fam : Family P 41) : Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) := by
  have h41 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h41 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h41 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h41,h79,h157,h313⟩

private theorem case_47 {P : Finset ℕ} (fam : Family P 47) : Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2) := by
  have h47 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h47 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h47,h79,h157,h313⟩

private theorem case_53 {P : Finset ℕ} (fam : Family P 53) : False := by
  have h53 := fam.supplier
  exact fam.square h53 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_59 {P : Finset ℕ} (fam : Family P 59) : Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1) := by
  have h59 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h59 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h59,h79,h157,h313⟩

private theorem case_71 {P : Finset ℕ} (fam : Family P 71) : False := by
  have h71 := fam.supplier
  exact fam.square h71 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_83 {P : Finset ℕ} (fam : Family P 83) : Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) := by
  have h83 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h83 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h83 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h83,h157,h313⟩

private theorem case_89 {P : Finset ℕ} (fam : Family P 89) : False := by
  have h89 := fam.supplier
  exact fam.square h89 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_101 {P : Finset ℕ} (fam : Family P 101) : False := by
  have h101 := fam.supplier
  have h17 : 17 ∈ P := fam.child h101 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 101) (fam.supplier_only 17 h17 (by decide))

private theorem case_107 {P : Finset ℕ} (fam : Family P 107) : False := by
  have h107 := fam.supplier
  exact fam.square h107 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_113 {P : Finset ℕ} (fam : Family P 113) : Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) := by
  have h113 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h113 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h113 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h113,h157,h313⟩

private theorem case_131 {P : Finset ℕ} (fam : Family P 131) : False := by
  have h131 := fam.supplier
  have h11 : 11 ∈ P := fam.child h131 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 131) (fam.supplier_only 11 h11 (by decide))

private theorem case_137 {P : Finset ℕ} (fam : Family P 137) : False := by
  have h137 := fam.supplier
  have h23 : 23 ∈ P := fam.child h137 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 23 ≠ 137) (fam.supplier_only 23 h23 (by decide))

private theorem case_149 {P : Finset ℕ} (fam : Family P 149) : Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) := by
  have h149 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h149 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h149,h157,h313⟩

private theorem case_167 {P : Finset ℕ} (fam : Family P 167) : Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) := by
  have h167 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h167 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h167 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h167,h313⟩

private theorem case_173 {P : Finset ℕ} (fam : Family P 173) : False := by
  have h173 := fam.supplier
  have h29 : 29 ∈ P := fam.child h173 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 173) (fam.supplier_only 29 h29 (by decide))

private theorem case_179 {P : Finset ℕ} (fam : Family P 179) : False := by
  have h179 := fam.supplier
  exact fam.square h179 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_191 {P : Finset ℕ} (fam : Family P 191) : Viable (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) := by
  have h191 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h191 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h191,h313⟩

private theorem case_197 {P : Finset ℕ} (fam : Family P 197) : False := by
  have h197 := fam.supplier
  exact fam.square h197 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_227 {P : Finset ℕ} (fam : Family P 227) : Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) := by
  have h227 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h227 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h227 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h227,h313⟩

private theorem case_233 {P : Finset ℕ} (fam : Family P 233) : False := by
  have h233 := fam.supplier
  exact fam.square h233 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_239 {P : Finset ℕ} (fam : Family P 239) : Viable (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) := by
  have h239 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h239 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h239,h313⟩

private theorem case_251 {P : Finset ℕ} (fam : Family P 251) : False := by
  have h251 := fam.supplier
  exact fam.square h251 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_257 {P : Finset ℕ} (fam : Family P 257) : False := by
  have h257 := fam.supplier
  have h43 : 43 ∈ P := fam.child h257 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h43 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 257) (fam.supplier_only 11 h11 (by decide))

private theorem case_263 {P : Finset ℕ} (fam : Family P 263) : False := by
  have h263 := fam.supplier
  have h11 : 11 ∈ P := fam.child h263 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 263) (fam.supplier_only 11 h11 (by decide))

private theorem case_269 {P : Finset ℕ} (fam : Family P 269) : False := by
  have h269 := fam.supplier
  exact fam.square h269 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_281 {P : Finset ℕ} (fam : Family P 281) : False := by
  have h281 := fam.supplier
  have h47 : 47 ∈ P := fam.child h281 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 281) (fam.supplier_only 47 h47 (by decide))

private theorem case_293 {P : Finset ℕ} (fam : Family P 293) : False := by
  have h293 := fam.supplier
  exact fam.square h293 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_311 {P : Finset ℕ} (fam : Family P 311) : Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) := by
  have h311 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h311 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h311 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h311,h313⟩

private theorem case_317 {P : Finset ℕ} (fam : Family P 317) : False := by
  have h317 := fam.supplier
  have h53 : 53 ∈ P := fam.child h317 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 53 ≠ 317) (fam.supplier_only 53 h53 (by decide))

private theorem case_347 {P : Finset ℕ} (fam : Family P 347) : False := by
  have h347 := fam.supplier
  have h29 : 29 ∈ P := fam.child h347 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 347) (fam.supplier_only 29 h29 (by decide))

private theorem case_353 {P : Finset ℕ} (fam : Family P 353) : False := by
  have h353 := fam.supplier
  have h59 : 59 ∈ P := fam.child h353 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 59 ≠ 353) (fam.supplier_only 59 h59 (by decide))

private theorem case_359 {P : Finset ℕ} (fam : Family P 359) : False := by
  have h359 := fam.supplier
  exact fam.square h359 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_383 {P : Finset ℕ} (fam : Family P 383) : Viable (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) := by
  have h383 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h383 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h383⟩

private theorem case_389 {P : Finset ℕ} (fam : Family P 389) : Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) := by
  have h389 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h389 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h389 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h313,h389⟩

private theorem case_401 {P : Finset ℕ} (fam : Family P 401) : False := by
  have h401 := fam.supplier
  have h67 : 67 ∈ P := fam.child h401 (by norm_num) (by decide) (by decide) (by decide)
  have h17 : 17 ∈ P := fam.child h67 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 401) (fam.supplier_only 17 h17 (by decide))

private theorem case_419 {P : Finset ℕ} (fam : Family P 419) : Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) := by
  have h419 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h419 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h419 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h313,h419⟩

private theorem case_431 {P : Finset ℕ} (fam : Family P 431) : False := by
  have h431 := fam.supplier
  exact fam.square h431 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_443 {P : Finset ℕ} (fam : Family P 443) : Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) := by
  have h443 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h443 (by decide) (by decide) (by decide) (by decide)
  have h37 : 37 ∈ P := fam.child h443 (by norm_num) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h37 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h37,h79,h157,h313,h443⟩

private theorem case_449 {P : Finset ℕ} (fam : Family P 449) : False := by
  have h449 := fam.supplier
  exact fam.square h449 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_461 {P : Finset ℕ} (fam : Family P 461) : False := by
  have h461 := fam.supplier
  have h11 : 11 ∈ P := fam.child h461 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 461) (fam.supplier_only 11 h11 (by decide))

private theorem case_467 {P : Finset ℕ} (fam : Family P 467) : False := by
  have h467 := fam.supplier
  exact fam.square h467 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_479 {P : Finset ℕ} (fam : Family P 479) : Viable (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) := by
  have h479 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h479 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h479⟩

private theorem case_491 {P : Finset ℕ} (fam : Family P 491) : False := by
  have h491 := fam.supplier
  have h41 : 41 ∈ P := fam.child h491 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 41 ≠ 491) (fam.supplier_only 41 h41 (by decide))

private theorem case_503 {P : Finset ℕ} (fam : Family P 503) : False := by
  have h503 := fam.supplier
  exact fam.square h503 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_509 {P : Finset ℕ} (fam : Family P 509) : False := by
  have h509 := fam.supplier
  have h17 : 17 ∈ P := fam.child h509 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 509) (fam.supplier_only 17 h17 (by decide))

private theorem case_521 {P : Finset ℕ} (fam : Family P 521) : False := by
  have h521 := fam.supplier
  exact fam.square h521 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_557 {P : Finset ℕ} (fam : Family P 557) : False := by
  have h557 := fam.supplier
  exact fam.square h557 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_563 {P : Finset ℕ} (fam : Family P 563) : False := by
  have h563 := fam.supplier
  have h47 : 47 ∈ P := fam.child h563 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 563) (fam.supplier_only 47 h47 (by decide))

private theorem case_569 {P : Finset ℕ} (fam : Family P 569) : Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) := by
  have h569 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h569 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h569 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h313,h569⟩

private theorem case_587 {P : Finset ℕ} (fam : Family P 587) : False := by
  have h587 := fam.supplier
  exact fam.square h587 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_593 {P : Finset ℕ} (fam : Family P 593) : False := by
  have h593 := fam.supplier
  exact fam.square h593 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_599 {P : Finset ℕ} (fam : Family P 599) : Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) := by
  have h599 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h599 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h599⟩

private theorem case_617 {P : Finset ℕ} (fam : Family P 617) : Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) := by
  have h617 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h617 (by decide) (by decide) (by decide) (by decide)
  have h103 : 103 ∈ P := fam.child h617 (by norm_num) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h103 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h103,h157,h313,h617⟩

private theorem case_641 {P : Finset ℕ} (fam : Family P 641) : False := by
  have h641 := fam.supplier
  have h107 : 107 ∈ P := fam.child h641 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 107 ≠ 641) (fam.supplier_only 107 h107 (by decide))

private theorem case_647 {P : Finset ℕ} (fam : Family P 647) : False := by
  have h647 := fam.supplier
  exact fam.square h647 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_653 {P : Finset ℕ} (fam : Family P 653) : False := by
  have h653 := fam.supplier
  have h109 : 109 ∈ P := fam.child h653 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h109 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 653) (fam.supplier_only 11 h11 (by decide))

private theorem case_659 {P : Finset ℕ} (fam : Family P 659) : False := by
  have h659 := fam.supplier
  have h11 : 11 ∈ P := fam.child h659 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 659) (fam.supplier_only 11 h11 (by decide))

private theorem case_677 {P : Finset ℕ} (fam : Family P 677) : False := by
  have h677 := fam.supplier
  have h113 : 113 ∈ P := fam.child h677 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 113 ≠ 677) (fam.supplier_only 113 h113 (by decide))

private theorem case_683 {P : Finset ℕ} (fam : Family P 683) : False := by
  have h683 := fam.supplier
  exact fam.square h683 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_701 {P : Finset ℕ} (fam : Family P 701) : False := by
  have h701 := fam.supplier
  exact fam.square h701 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_719 {P : Finset ℕ} (fam : Family P 719) : False := by
  have h719 := fam.supplier
  exact fam.square h719 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_743 {P : Finset ℕ} (fam : Family P 743) : Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) := by
  have h743 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h743 (by decide) (by decide) (by decide) (by decide)
  have h31 : 31 ∈ P := fam.child h743 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h31,h79,h157,h313,h743⟩

set_option maxRecDepth 4096 in
private theorem suppliers : ∀ i : Fin 759, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 →
    3 ∣ i.val+1 → i.val ∈ ([11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743] : List ℕ) := by decide +kernel

theorem low_false {q : ℕ} {P : Finset ℕ} (fam : Family P q)
    (hc11 : ¬ Viable (fiveCfg [3,11,79,157,313]) (fiveRoot [3,11,79,157,313] [11] 2))
    (hc23 : ¬ Viable (fiveCfg [3,23,79,157,313]) (fiveRoot [3,23,79,157,313] [23] 2))
    (hc47 : ¬ Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2))
    (hc59 : ¬ Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1))
    (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h3 : 3 ∣ q+1) (h758 : q ≤ 758) : False := by
  have hs := suppliers ⟨q,by omega⟩ hq h2 h5 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc11 (case_11 fam)
  · exact case_17 fam
  · exact hc23 (case_23 fam)
  · exact FiveLarge.Packed.closed_29 (case_29 fam)
  · exact FiveLarge.Packed.closed_41 (case_41 fam)
  · exact hc47 (case_47 fam)
  · exact case_53 fam
  · exact hc59 (case_59 fam)
  · exact case_71 fam
  · exact FiveLarge.Packed.closed_83 (case_83 fam)
  · exact case_89 fam
  · exact case_101 fam
  · exact case_107 fam
  · exact FiveLarge.Packed.closed_113 (case_113 fam)
  · exact case_131 fam
  · exact case_137 fam
  · exact FiveLarge.Packed.closed_149 (case_149 fam)
  · exact FiveLarge.Packed.closed_167 (case_167 fam)
  · exact case_173 fam
  · exact case_179 fam
  · exact FiveLarge.Packed.closed_191 (case_191 fam)
  · exact case_197 fam
  · exact FiveLarge.Packed.closed_227 (case_227 fam)
  · exact case_233 fam
  · exact FiveLarge.Packed.closed_239 (case_239 fam)
  · exact case_251 fam
  · exact case_257 fam
  · exact case_263 fam
  · exact case_269 fam
  · exact case_281 fam
  · exact case_293 fam
  · exact FiveLarge.Packed.closed_311 (case_311 fam)
  · exact case_317 fam
  · exact case_347 fam
  · exact case_353 fam
  · exact case_359 fam
  · exact FiveLarge.Packed.closed_383 (case_383 fam)
  · exact FiveLarge.Packed.closed_389 (case_389 fam)
  · exact case_401 fam
  · exact FiveLarge.Packed.closed_419 (case_419 fam)
  · exact case_431 fam
  · exact FiveLarge.Packed.closed_443 (case_443 fam)
  · exact case_449 fam
  · exact case_461 fam
  · exact case_467 fam
  · exact FiveLarge.Packed.closed_479 (case_479 fam)
  · exact case_491 fam
  · exact case_503 fam
  · exact case_509 fam
  · exact case_521 fam
  · exact case_557 fam
  · exact case_563 fam
  · exact FiveLarge.Packed.closed_569 (case_569 fam)
  · exact case_587 fam
  · exact case_593 fam
  · exact FiveLarge.Packed.closed_599 (case_599 fam)
  · exact FiveLarge.Packed.closed_617 (case_617 fam)
  · exact case_641 fam
  · exact case_647 fam
  · exact case_653 fam
  · exact case_659 fam
  · exact case_677 fam
  · exact case_683 fam
  · exact case_701 fam
  · exact case_719 fam
  · exact FiveLarge.Packed.closed_743 (case_743 fam)

end FiveBridge

namespace FiveBridge
open FiveLarge Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem fixed_supplier_from_cases
    (c11 : ¬ Viable (fiveCfg [3,11,79,157,313]) (fiveRoot [3,11,79,157,313] [11] 2))
    (c23 : ¬ Viable (fiveCfg [3,23,79,157,313]) (fiveRoot [3,23,79,157,313] [23] 2))
    (c47 : ¬ Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2))
    (c59 : ¬ Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro q hq h2 h5 h3
  refine ⟨127, ?_⟩
  intro n hn hs he even ha sieve hqn
  exfalso
  obtain ⟨hP, no5, E⟩ := setup hn hs
  rw [he] at E
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) := by
    simpa only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton] using
      And.intro (And.intro h2 (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.2.ne'⟩)) h5
  rcases FixedSupplierHigh.classes even sieve with hmod | hhigh
  · have f := family hP no5 hqP h3 E ha hmod
    have bound := FiveFourSupplier.supplier_le hP no5 E (by omega) hqP h3
    exact low_false f c11 c23 c47 c59 hq h2 h5 h3 bound
  · exact FixedSupplierHigh.high_impossible hP no5 E (by omega) hhigh

end FiveBridge

/- The residue exclusions through 63 are taken from adammcarter's registered 5⁴ reduction, specialized to the finite small-exponent check. -/
namespace WallFiniteChecks
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
theorem prime_536903681 : Nat.Prime 536903681 := by
  refine lucas_primality 536903681 (7 : ZMod 536903681) ?_ (fun q hq hd => ?_)
  · rw [show 536903681 - 1 = 536903680 from by norm_num]
    reduce_mod_char
  · have e : 536903681 - 1 = [2 ^ 15, 5 ^ 1, 29 ^ 1, 113 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (536903681 - 1) / 2 = 268451840 from by norm_num]
      have h2 : (7 : ZMod 536903681) ^ 268451840 = ((536903680 : ℕ) : ZMod 536903681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (536903681 - 1) / 5 = 107380736 from by norm_num]
      have h2 : (7 : ZMod 536903681) ^ 107380736 = ((215678328 : ℕ) : ZMod 536903681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (536903681 - 1) / 29 = 18513920 from by norm_num]
      have h2 : (7 : ZMod 536903681) ^ 18513920 = ((524320 : ℕ) : ZMod 536903681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (536903681 - 1) / 113 = 4751360 from by norm_num]
      have h2 : (7 : ZMod 536903681) ^ 4751360 = ((318081945 : ℕ) : ZMod 536903681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem tpd {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have := one_add_pow_dvd_of_odd_mul (z := 2) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at this

theorem budget_kernel5 {m : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 5 ^ 5 ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False :=
  kill_v5 hP h5 E dvd_rfl hS (h.trans ⟨1 + 5 ^ 4, by ring⟩)

theorem bud5_cons {m j i q : ℕ} {P S : Finset ℕ}
    (h : S ⊆ P ∧ 5 ^ j ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) (hq : q ∈ P) (hqS : q ∉ S)
    (h3 : 5 ^ i ∣ q + 1) :
    insert q S ⊆ P ∧ 5 ^ (j + i) ∣ (2 ^ m + 1) * ∏ p ∈ insert q S, (p + 1) := by
  refine ⟨Finset.insert_subset hq h.1, ?_⟩
  rw [Finset.prod_insert hqS, pow_add]
  have e1 : (2 ^ m + 1) * ((q + 1) * ∏ p ∈ S, (p + 1)) =
      ((2 ^ m + 1) * ∏ p ∈ S, (p + 1)) * (q + 1) := by ring
  rw [e1]
  exact mul_dvd_mul h.2 h3

theorem k_q15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 30 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 13 ∣ 2 ^ 30 + 1).trans hd)
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 41 ∣ 2 ^ 30 + 1).trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q25 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 50 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 41 ∣ 2 ^ 50 + 1).trans hd)
  have g101 : 101 ∈ P := S2 101 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 101 ∣ 2 ^ 50 + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 101 g101 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q27 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 54 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 13 ∣ 2 ^ 54 + 1).trans hd)
  have g279073 : 279073 ∈ P := S2 279073 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 279073 ∣ 2 ^ 54 + 1).trans hd)
  have g139537 : 139537 ∈ P := S1 139537 (by norm_num) (by norm_num) (hnz (by norm_num)) 279073 g279073 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 139537 g139537 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 14 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g29 : 29 ∈ P := S2 29 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 29 ∣ 2 ^ 14 + 1).trans hd)
  have g113 : 113 ∈ P := S2 113 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 113 ∣ 2 ^ 14 + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 113 g113 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 22 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g397 : 397 ∈ P := S2 397 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 397 ∣ 2 ^ 22 + 1).trans hd)
  have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
  have g2113 : 2113 ∈ P := S2 2113 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2113 ∣ 2 ^ 22 + 1).trans hd)
  have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 2113 g2113 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 5 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by
      rw [Finset.prod_empty, mul_one]
      exact ((dvd_of_eq (by norm_num : 5 ^ 1 = 5)).trans (by norm_num : 5 ∣ 2 ^ 22 + 1)).trans hd⟩
  have b1 := bud5_cons b0 g199 (by simp) (by norm_num : 5 ^ 2 ∣ 199 + 1)
  have b2 := bud5_cons b1 g19 (by simp) (by norm_num : 5 ^ 1 ∣ 19 + 1)
  have b3 := bud5_cons b2 g79 (by simp) (by norm_num : 5 ^ 1 ∣ 79 + 1)
  exact budget_kernel5 hP h5 E b3.1 ((pow_dvd_pow 5 (by norm_num)).trans b3.2)

theorem k_q13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 26 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g53 : 53 ∈ P := S2 53 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 53 ∣ 2 ^ 26 + 1).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)

theorem k_q17 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 34 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g953 : 953 ∈ P := S2 953 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 953 ∣ 2 ^ 34 + 1).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 953 g953 (by norm_num)

theorem k_q19 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 38 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g457 : 457 ∈ P := S2 457 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 457 ∣ 2 ^ 38 + 1).trans hd)
  exact S4 229 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 229 ∣ 2 ^ 38 + 1).trans hd) 457 g457 (by norm_num)

theorem k_q23 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 46 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g1013 : 1013 ∈ P := S2 1013 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1013 ∣ 2 ^ 46 + 1).trans hd)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)

theorem k_q29 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 58 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g536903681 : 536903681 ∈ P := S2 536903681 prime_536903681 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 536903681 ∣ 2 ^ 58 + 1).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 536903681 g536903681 (by norm_num)

theorem k_q31 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 62 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g8681 : 8681 ∈ P := S2 8681 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 8681 ∣ 2 ^ 62 + 1).trans hd)
  have g384773 : 384773 ∈ P := S2 384773 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 384773 ∣ 2 ^ 62 + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8681 g8681 384773 g384773 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q37 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 74 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g593 : 593 ∈ P := S2 593 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 593 ∣ 2 ^ 74 + 1).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)

theorem k_q41 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 82 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g10169 : 10169 ∈ P := S2 10169 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 10169 ∣ 2 ^ 82 + 1).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10169 g10169 (by norm_num)

theorem k_q43 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 86 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g173 : 173 ∈ P := S2 173 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 173 ∣ 2 ^ 86 + 1).trans hd)
  have g500177 : 500177 ∈ P := S2 500177 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 500177 ∣ 2 ^ 86 + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 500177 g500177 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q47 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 94 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g3761 : 3761 ∈ P := S2 3761 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 3761 ∣ 2 ^ 94 + 1).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3761 g3761 (by norm_num)

theorem k_q53 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 106 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g15358129 : 15358129 ∈ P := S2 15358129 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 15358129 ∣ 2 ^ 106 + 1).trans hd)
  have g1535813 : 1535813 ∈ P := S1 1535813 (by norm_num) (by norm_num) (hnz (by norm_num)) 15358129 g15358129 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1535813 g1535813 (by norm_num)

theorem k_q59 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 118 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g1181 : 1181 ∈ P := S2 1181 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1181 ∣ 2 ^ 118 + 1).trans hd)
  have g157649 : 157649 ∈ P := S2 157649 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 157649 ∣ 2 ^ 118 + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1181 g1181 157649 g157649 (by norm_num) (by norm_num)) (by norm_num)

theorem k_q61 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 122 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  have g1709 : 1709 ∈ P := S2 1709 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1709 ∣ 2 ^ 122 + 1).trans hd)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)

theorem sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    (∀ q, q.Prime → 7 ≤ q → q ≤ 63 → ¬ q ∣ m) ∧
    ¬ 15 ∣ m ∧ ¬ 25 ∣ m ∧ ¬ 27 ∣ m := by
  have D : ∀ q : ℕ, q % 2 = 1 → q ∣ m → 2 ^ (2 * q) + 1 ∣ 2 ^ m + 1 :=
    fun q hq hd => tpd (mod_of_dvd_two_mod_four hd hq h4)
  refine ⟨?_, fun hd => k_q15 hP E (D 15 (by norm_num) hd), fun hd => k_q25 hP E (D 25 (by norm_num) hd),
    fun hd => k_q27 hP E (D 27 (by norm_num) hd)⟩
  intro q hq lo hi hd
  interval_cases q
  · exact k_q7 hP E (D 7 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q11 hP h5 E (D 11 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact k_q13 hP E (D 13 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q17 hP E (D 17 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact k_q19 hP E (D 19 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q23 hP E (D 23 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q29 hP E (D 29 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact k_q31 hP E (D 31 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q37 hP E (D 37 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q41 hP E (D 41 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact k_q43 hP E (D 43 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q47 hP E (D 47 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q53 hP E (D 53 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)
  · exact k_q59 hP E (D 59 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact k_q61 hP E (D 61 (by norm_num) hd)
  · exact absurd hq (by norm_num)
  · exact absurd hq (by norm_num)

end WallFiniteChecks

/-
The small exponents in the 625 kernel. The residue and prime divisor
exclusions are due to @adammcarter. The forced factors exhaust the
available factors of 2 at Wall's solution.
-/
namespace WallSmall


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open WallFiniteChecks (sieve)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def Balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def wall : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem two_budget {a : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a P)
    (hS : S ⊆ P) (hD : 2^(a+1) ∣ ∏ p ∈ S, (p+1)) : False := by
  have hprod := hD.trans (Finset.prod_dvd_prod_of_subset S P (fun p => p + 1) hS)
  have hleft : 2 ∣ (2^a+1)*(1+5^4) := dvd_mul_of_dvd_right (by decide) _
  have hd := mul_dvd_mul hleft hprod
  change 2 * 2^(a+1) ∣ (2^a+1)*(1+5^4)*∏ p ∈ P, (p+1) at hd
  rw [show (2:ℕ)*2^(a+1)=2^(a+1)*2 by ac_rfl, E, mul_assoc] at hd
  have htwo := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hd
  rcases Nat.prime_two.dvd_mul.mp htwo with h | h
  · norm_num at h
  obtain ⟨p,hp,hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
  exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hpd).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem small_options {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P) (E : Balance a P) (ha : a < 128) :
    a = 0 ∨ a = 2 ∨ a = 6 ∨ a = 10 ∨ a = 18 := by
  have h5p : Nat.Prime 5 := by decide
  have D : ∀ d : ℕ, a % (2*d) = d → 1+2^d ∣ 2^a+1 := fun d hd => by
    simpa [add_comm] using one_add_pow_dvd_of_odd_mul (z := 2) hd
  have he : a%2=0 := by
    by_contra hn
    have hodd : a%2=1 := by omega
    by_cases hbig : 13 ≤ a
    · exact odd_core hP h5 E hbig hodd
    have hs : a=1 ∨ a=3 ∨ a=5 ∨ a=7 ∨ a=9 ∨ a=11 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · exact m_one hP E
    · exact okill3 hP h5p E (by decide) (D 3 (by decide))
    · exact okill5 hP h5p E (by decide) (by decide) (D 5 (by decide))
    · exact okill7 hP h5p E (by decide) (by decide) (by decide) (D 7 (by decide))
    · exact okill3 hP h5p E (by decide) (D 3 (by decide))
    · exact okill_mod3 hP h5p E (by decide) (Or.inr (by decide)) (by decide)
  by_cases hz : a=0
  · exact Or.inl hz
  right
  have h4 : a%4=2 := by
    have n2 : a%8≠4 := fun hh => fkill_2 hP h5p E (by decide) (by decide) (D 4 hh)
    have n3 : a%16≠8 := fun hh => fkill_3 hP h5p E (by decide) (by decide) (by decide) (by decide) (D 8 hh)
    have n4 : a%32≠16 := fun hh => fkill_4 hP h5p E (by decide) (by decide) (D 16 hh)
    have n5 : a%64≠32 := fun hh => fkill_5 hP h5p E (by decide) (by decide) (by decide) (D 32 hh)
    have n6 : a%128≠64 := fun hh => fkill_6 hP h5p E (by decide) (by decide) (D 64 hh)
    have chk : ∀ j : Fin 128, j.val ≠ 0 ∧ j.val%2=0 ∧ j.val%8≠4 ∧ j.val%16≠8 ∧
        j.val%32≠16 ∧ j.val%64≠32 ∧ j.val%128≠64 → j.val%4=2 := by decide
    exact chk ⟨a,ha⟩ ⟨hz,he,n2,n3,n4,n5,n6⟩
  obtain ⟨hs,h15,h25,h27⟩ := sieve hP h5 E h4
  have chk : ∀ j : Fin 128, (j.val%4=2 ∧ (¬ 15∣j.val) ∧ (¬ 25∣j.val) ∧ (¬ 27∣j.val)) →
      j.val=2 ∨ j.val=6 ∨ j.val=10 ∨ j.val=18 ∨
      ∃ k : Fin 64, k.val.Prime ∧ 7 ≤ k.val ∧ k.val ∣ j.val := by decide
  rcases chk ⟨a,ha⟩ ⟨h4,h15,h25,h27⟩ with h|h|h|h|⟨k,hk,h7,hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact False.elim (hs k.val hk h7 (by have := k.isLt; omega) hd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem classify_balance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P) (E : Balance a P) (ha : a < 128) :
    a=18 ∧ P=wall := by
  obtain ⟨S1,S2,_,_,_,_,S7,_⟩ := facts hP hK54 E
  have h313 := S7 313 (by decide) (by decide) (by decide) (by decide)
  have h157 := S1 157 (by decide) (by decide) (by decide) 313 h313 (by decide)
  have h79 := S1 79 (by decide) (by decide) (by decide) 157 h157 (by decide)
  rcases small_options hP h5 E ha with rfl|rfl|rfl|rfl|rfl
  · exact (two_budget hP E (S := {79}) (by simpa using h79) (by decide)).elim
  · exact (two_budget hP E (S := {79}) (by simpa using h79) (by decide)).elim
  · have h13 := S2 13 (by decide) (by decide) (by decide) (by decide)
    apply (two_budget hP E (S := {13,79,157,313}) ?_ (by decide)).elim
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h13,h79,h157,h313⟩
  · have h41 := S2 41 (by decide) (by decide) (by decide) (by decide)
    have h7 := S1 7 (by decide) (by decide) (by decide) 41 h41 (by decide)
    have h3 := S1 3 (by decide) (by decide) (by decide) 41 h41 (by decide)
    apply (two_budget hP E (S := {3,7,41,79,157,313}) ?_ (by decide)).elim
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h3,h7,h41,h79,h157,h313⟩
  · refine ⟨rfl,?_⟩
    have h13 := S2 13 (by decide) (by decide) (by decide) (by decide)
    have h37 := S2 37 (by decide) (by decide) (by decide) (by decide)
    have h109 := S2 109 (by decide) (by decide) (by decide) (by decide)
    have h7 := S1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
    have h19 := S1 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
    have h11 := S1 11 (by decide) (by decide) (by decide) 109 h109 (by decide)
    have h3 := S1 3 (by decide) (by decide) (by decide) 11 h11 (by decide)
    have hW : wall ⊆ P := by
      simp only [wall, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h3,h7,h11,h13,h19,h37,h79,h109,h157,h313⟩
    apply Finset.Subset.antisymm _ hW
    intro p hp
    by_contra hn
    have h2p := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
    have he : 2 ∣ p+1 := by omega
    have hbudget : 2^(18+1) ∣ ∏ r ∈ insert p wall, (r+1) := by
      rw [Finset.prod_insert hn]
      exact (show 2*2^18 ∣ (p+1)*∏ r ∈ wall, (r+1) from
        mul_dvd_mul he (by decide : 2^18 ∣ ∏ r ∈ wall, (r+1)))
    exact two_budget hP E (Finset.insert_subset hp hW) hbudget

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem wall_balance : Balance 18 wall := by unfold Balance; decide
end WallSmall

/- Translate the balance classification back to the unitary perfect number. -/
namespace WallSmall
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem small_unitary_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : padicValNat 2 n < 128) :
    n = 146361946186458562560000 := by
  obtain ⟨hP,h5,E⟩ := setup h hS
  rw [he] at E
  obtain ⟨h18,hW⟩ := classify_balance hP h5 E ha
  obtain ⟨h5n, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have h5pf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5n, h.2.ne'⟩
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have hself := prod_primeFactors_pow_self h.2.ne'
  rw [← Finset.mul_prod_erase _ _ h2m,
      ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
          (fun r => r ∈ ({5} : Finset ℕ)),
      filter_mem_singleton h5pf (by decide : (5:ℕ) ≠ 2), Finset.prod_singleton, he,
      Nat.factorization_def n Nat.prime_two, h18] at hself
  have hlin : (∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)),
      p ^ n.factorization p) = ∏ p ∈ wall, p := by
    rw [← hW]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp,hp5⟩ := Finset.mem_filter.mp hp
    rw [hs p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
        (by simpa using hp5), pow_one]
  rw [hlin] at hself
  exact hself.symm.trans (by decide)

theorem wall_unitary_perfect : Erdos1052.IsUnitaryPerfect 146361946186458562560000 := by
  let N : ℕ := 146361946186458562560000
  change Erdos1052.IsUnitaryPerfect N
  have hn : N ≠ 0 := by decide
  have hsum := sum_udiv_eq_sum_proper_add hn
  rw [sum_udiv_eq_prod hn] at hsum
  let W : Finset ℕ := {2,3,5,7,11,13,19,37,79,109,157,313}
  let e (p : ℕ) : ℕ := if p=2 then 18 else if p=5 then 4 else 1
  have hpr : ∀ p ∈ W, p.Prime := by
    intro p hp
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hval : ∀ p ∈ W, p^(e p) ∣ N ∧ ¬ p^(e p+1) ∣ N := by
    intro p hp
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hnprod : N = ∏ p ∈ W, p^(e p) := by decide
  have hsupp : N.primeFactors = W := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp,hd,_⟩
      rw [hnprod] at hd
      obtain ⟨r,hr,hrd⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
      have hp := (Nat.prime_dvd_prime_iff_eq hpp (hpr r hr)).mp (hpp.dvd_of_dvd_pow hrd)
      exact hp ▸ hr
    · intro hp
      obtain ⟨hd,_⟩ := hval p hp
      have hep : e p ≠ 0 := by simp [e]; split_ifs <;> decide
      exact ⟨hpr p hp,(dvd_pow_self p hep).trans hd,hn⟩
  have hprod : (∏ p ∈ N.primeFactors, (1+p^N.factorization p)) = 2*N := by
    rw [hsupp]
    calc
      _ = ∏ p ∈ W, (1+p^(e p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨hd,hnd⟩ := hval p hp
        have hlo := ((hpr p hp).pow_dvd_iff_le_factorization hn).mp hd
        have hhi : ¬ e p+1 ≤ N.factorization p :=
          fun hle => hnd (((hpr p hp).pow_dvd_iff_le_factorization hn).mpr hle)
        rw [show N.factorization p = e p by omega]
      _ = _ := by decide
  rw [hprod] at hsum
  exact ⟨by omega, Nat.pos_of_ne_zero hn⟩

end WallSmall

/-
Combines @adammcarter's exponent restrictions, the registered supply
argument and @CataP97's supplier bound with the small-completion proof.
-/
namespace WallSmall

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2 (source_exists)

theorem wall_or_large_low_class {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) :
    n = 146361946186458562560000 ∨
      (128 ≤ padicValNat 2 n ∧ padicValNat 2 n % 4 = 2 ∧
       ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q ≠ 5 ∧ 3 ∣ q+1 ∧ q ≤ 758) := by
  by_cases ha : padicValNat 2 n < 128
  · exact Or.inl (small_unitary_perfect h hS he ha)
  right
  obtain ⟨hP,h5,E⟩ := setup h hS
  rw [he] at E
  have hEven := five_four_two_adic_even h hS he
  obtain ⟨_,_,_,_,_,_,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,_⟩ :=
    H2_two_adic_classes h (by decide : Nat.Prime 5) le_rfl (by decide) hS
  have k6 := c6 (by decide)
  have k7 := c7 (by decide) (by decide) (by decide)
  have k15 := c15 (by decide)
  have h4 : padicValNat 2 n % 4 = 2 := by
    by_contra hn
    apply FixedSupplierHigh.high_impossible hP h5 E (by omega)
    have ev := Nat.even_iff.mp hEven
    have c : 4 ∣ padicValNat 2 n := by omega
    have split_div {m d : ℕ} (hd : 0 < d) (h : d ∣ m) (hn : m % (2*d) ≠ d) : 2*d ∣ m := by
      obtain ⟨k,rfl⟩ := h
      rcases Nat.even_or_odd' k with ⟨t,rfl|rfl⟩
      · exact ⟨t,by ring⟩
      · have hmul : d*(2*t+1)=(2*d)*t+d := by ring
        rw [hmul,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : d<2*d)] at hn
        contradiction
    have d3 := split_div (d := 4) (by decide) c k6
    have d4 := split_div (d := 8) (by decide) d3 k7
    have d5 := split_div (d := 16) (by decide) d4 c8
    have d6 := split_div (d := 32) (by decide) d5 c9
    have d7 := split_div (d := 64) (by decide) d6 c10
    have d8 := split_div (d := 128) (by decide) d7 c11
    have d9 := split_div (d := 256) (by decide) d8 c12
    have d10 := split_div (d := 512) (by decide) d9 c13
    have d11 := split_div (d := 1024) (by decide) d10 c14
    have d12 := split_div (d := 2048) (by decide) d11 k15
    exact split_div (d := 4096) (by decide) d12 c16
  refine ⟨by omega,h4,?_⟩
  obtain ⟨q,hq,h3⟩ := source_exists hP h5 E (by omega) hEven
  have hle := FiveFourSupplier.supplier_le hP h5 E (by omega) hq h3
  obtain ⟨he,hq5⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq2,hqf⟩ := Finset.mem_erase.mp he
  exact ⟨q, Nat.prime_of_mem_primeFactors hqf, Nat.dvd_of_mem_primeFactors hqf, hq2,
    by simpa using hq5,h3,hle⟩

end WallSmall

/- The final consequence of the four finite supplier exclusions. -/
namespace FiveBridge

open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem classify_from_cases
    (c11 : ¬Viable (fiveCfg [3,11,79,157,313]) (fiveRoot [3,11,79,157,313] [11] 2))
    (c23 : ¬Viable (fiveCfg [3,23,79,157,313]) (fiveRoot [3,23,79,157,313] [23] 2))
    (c47 : ¬Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2))
    (c59 : ¬Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1))
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4) :
    n=146361946186458562560000 := by
  rcases WallSmall.wall_or_large_low_class hn hs he with hw | ⟨ha, hm, q, hq, hd, h2, h5, h3, hle⟩
  · exact hw
  obtain ⟨hP,hno,E⟩ := setup hn hs
  rw [he] at E
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) := by
    simpa only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton] using
      And.intro (And.intro h2 (Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩)) h5
  exact (low_false (family hP hno hqP h3 E ha hm) c11 c23 c47 c59 hq h2 h5 h3 hle).elim

end FiveBridge

theorem WallSmall.five_four_classification {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : n.factorization 5 = 4) : n = 146361946186458562560000 :=
  FiveBridge.classify_from_cases FiveLarge.Packed.closed_11 FiveLarge.Packed.closed_23 FiveLarge.Packed.closed_47 FiveLarge.Packed.closed_59 h hs he

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 :=
  FiveBridge.fixed_supplier_from_cases FiveLarge.Packed.closed_11 FiveLarge.Packed.closed_23 FiveLarge.Packed.closed_47 FiveLarge.Packed.closed_59
