import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1

/-! Finite searches in this proof are evaluated by the Lean kernel. A factor
tree prefix is reused only after its entire row has been certified. -/
/- DivisorChain -/
section
namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230
end

/- PrimePowerChain -/
section
namespace A340230.PrimePower

/-- The successive distinct prime powers of an integer with 2^k divisors. -/
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)

private theorem eq_one_of_card_one {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound

/-- Every integer in the specified divisor-count class is represented. -/
theorem chain_of_tau (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := eq_one_of_card_one hn (by simpa using ht)
      subst n
      exact .one lo
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have htau : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans htau⟩
    obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have hchild : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div hvk (by decide : 0 < 2), ← ht, htau, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hrough (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqu.trans (Nat.ordCompl_dvd n p))
      have hne : q ≠ p := by rintro rfl; exact hnot hqu
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' hchild hrough
    have chain := Chain.step hp (rough p hp hpn) hvpos tail
    have hk' : v + (k-v) = k := by omega
    have he' : 2^v-1 = e := by omega
    rwa [hk', he', hm] at chain

/-- The exponent sum gives a cheap safe stop in every prime loop. -/
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega

private theorem odd_power_unit {p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have tab : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := tab ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hpos : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)

/-- With an odd-prime terminal power, the target residue determines its prime residue. -/
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

/-- Walk an arithmetic progression, stopping as soon as its power exceeds the cap. -/
def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true

theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu

/-- Check one possible contribution v to the binary logarithm of the divisor count. -/
def inspect (bound : ℕ) (primeOK reject : ℕ → Bool) (recur : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let strt := (lo/24)*24 + (19*(base%24))%24
    scan (fun p => decide (p < lo) || !primeOK p || reject (base*p^ex)) cap ex 24 (bound+1) strt
  else
    scan (fun p => !primeOK p || recur remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo

/-- The initial depth is k. Each recursive factor consumes at least one unit. -/
def verify (bound : ℕ) (primeOK reject : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => reject base
  | depth+1, k, lo, base =>
    if k = 0 then reject base
    else (List.range k).all fun j => inspect bound primeOK reject
      (verify bound primeOK reject depth) k lo base (j+1)

theorem verify_sound (bound : ℕ) (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (hlo : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (hmod : (base*n)%24 = 19)
    (checked : verify bound primeOK reject depth k lo base = true) : reject (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have jlt : v-1 < v+k := by omega
      have hi := checked (v-1) jlt
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have hlower : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have hcap : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ hlower)).trans hbound
      have pbound : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (hcap.trans (Nat.div_le_self _ _))
      have hrem : v+k-v = k := by omega
      by_cases hk : k = 0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at hmod hbound ⊢
        have hr := terminal_residue hp (hlo.trans hlp) hv hmod
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have hidx : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [inspect,hrem,ite_true] at hi
        have hh := scan_mem _ _ _ _ _ start j hi hj
          (by simpa only [hidx,Nat.add_zero] using hcap)
        rw [hidx] at hh
        simpa [not_lt.mpr hlp,prime_ok p hp,e] using hh
      · simp only [inspect,hrem,if_neg hk] at hi
        have hidx : lo+(p-lo)*1 = p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [hidx] using hcap)
        rw [hidx] at hh
        simp only [prime_ok p hp,Bool.not_true,Bool.false_or] at hh
        have hnext :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using hmod) hh
        simpa only [Nat.mul_assoc] using hnext

/-- Reduce the prime-start branch to one reflected enumeration and a rejection rule. -/
theorem prime_start_bound (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true)
    (checked : verify 213536830506 primeOK reject 7 7 7 1 = true)
    (reject_sound : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → reject (m+6) = false)
    (m : ℕ) (hp : m.Prime) (hres : m%24 = 13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (hrun : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have htq : (m+6).divisors.card = 2^7 := by
    simpa [ht] using hrun 6 (by decide)
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have hh30 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hh30⟩) hc
  have rep := chain_of_tau 7 (m+6) 7 (by omega) htq rough
  have yes := verify_sound 213536830506 primeOK reject prime_ok 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [reject_sound m small hp hres hh hc hrun] at yes

end A340230.PrimePower
end

/- ExactEnumeration -/
section
namespace A340230.ExactEnumeration

open PrimePower (scan scan_mem)

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t = 0 ∨ 2^(needed t-1) < t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t = 1) : n = 1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest = 1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p < lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo

def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t = 1) && reject base
  | depth+1, t, lo, base =>
    if t = 1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d

theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2 ≤ d → 0 < u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime ≤ p → p.Prime → 0 < e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0 < base) (hlo : minPrime ≤ lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p = true)
    (c : DivisorChain lo t n) (hbound : base*n ≤ bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base = true) :
    reject (base*n) = true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q = true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1) = t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p ≤ p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t = 1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus = p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1 = p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next

end A340230.ExactEnumeration
end

/- SquareFilter -/
section
namespace A340230

/-- A run of seven divisor counts, starting at `m`. -/
def Run (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card

theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask

instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))

theorem rough_tau {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have hmin (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have hprod := q.primeFactorsList.pow_card_le_prod b hmin
  rw [Nat.prod_primeFactorsList hq] at hprod
  have hlength : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans hprod)) hu
  exact (tau_le_two_pow_length hq).trans (Nat.pow_le_pow_right (by decide) hlength)

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]

/-- A rule selects one offset and bounds the divisor count there. -/
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset

def mkRule (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : smallTau d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg hcap
    obtain ⟨hqd, hqm⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [hqd.symm.card_divisors_mul, ← smallTau_eq hd, ht]
    exact (Nat.mul_le_mul_left td (rough_tau hq hb hc hqm hcap)).trans_lt hu

theorem square_three_divisors {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have hr2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt hr2, ne_of_lt (h1.trans hr2)] using hz

def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1

theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬Run (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,hcap⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg hcap
  rw [heq] at ht
  intro hrun
  rw [hrun w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (square_three_divisors hr)
  omega

/-- The interval is half-open so adjacent checked blocks compose directly. -/
def NoSquares (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬Run (r*r)

theorem NoSquares.join {a b c : ℕ} (hl : NoSquares a b) (hr : NoSquares b c) :
    NoSquares a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc

structure Cutoff where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask

structure Family where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : smallTau smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset

def Family.rule (f : Family) (c : Cutoff) : Rule :=
  mkRule f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit

/-- Read a unary index from the low bits. The fuel bounds work even on invalid data. -/
def popChoice : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match popChoice fuel (bits/2) with
      | (n, rest) => (n+1, rest)

def pickRule (families : ℕ → ℕ → Family) (cut : ℕ → ℕ → Cutoff)
    (r bits : ℕ) : Rule × ℕ :=
  match popChoice 64 bits with
  | (n, rest) =>
    let f := families (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (cut f.height q), rest)

def checkEncoded (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, rest) => w.accepts r && checkEncoded choose len (r+1) rest

theorem checkEncoded_sound (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (hstart : 2 ≤ start) (hc : checkEncoded choose len start bits = true) :
    NoSquares start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,hchoose⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [checkEncoded, hchoose, Bool.and_eq_true] at hc
    obtain ⟨hw,hrest⟩ := hc
    intro r hlo hhi
    by_cases heq : r = start
    · subst r
      exact w.sound hstart hw
    · exact ih (start+1) z (by omega) hrest r (by omega) (by omega)

end A340230
end

/- RoughSquareBound -/
section
namespace A340230.RoughSquareBound

open ExactEnumeration (needed needed_bound)

/-- A factor of three in the divisor count forces a square prime factor, with
room left for all other prime factors required by that divisor count. -/
theorem exists_prime_square {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(needed n.divisors.card - 2) ≤ n := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := DivisorChain.forced_power Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    rough q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have enough : needed n.divisors.card ≤ n.primeFactorsList.length := by
    rcases needed_bound n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := tau_le_two_pow_length hn
      have lowerpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ needed n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show needed n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm

/-- A squarefree mask covers every candidate for the forced square when the
numerical bound is small. Divisibility of the gcd by the mask remainder then
rules out a factor of three in the divisor count. -/
theorem mask_excludes_three {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1 ≤ p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))

end A340230.RoughSquareBound
end

/- StripCounts -/
section
namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p = 0
    · have d : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card = t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0 < r ∧ r.divisors.card = t' ∧
      r ∣ n ∧ ∀ p∈ps, ¬p ∣ r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u ∣ n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p ∣ u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card = t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card = t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1) = 0 then stripList ps u (t/(e+1)) else none) = _
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = t) :
    ∃ r t', strip n t = some (r,t') ∧ 0 < r ∧ r.divisors.card = t' ∧
      (∀ p : ℕ, p.Prime → p ∣ r → 11 ≤ p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end

/- SmallSquarefreeMasks -/
section
namespace A340230.SmallSquarefreeMasks

/-- Inclusive cutoffs for the six squarefree masks. -/
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521

/-- Products of all primes up to the corresponding inclusive cutoff. -/
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

end A340230.SmallSquarefreeMasks

/-! Squarefree masks for the bounded divisor-chain search. A periodic binary word
marks all proper multiples of each eligible divisor. The word is proved correct for
the entire search interval. Numerical checks multiply disjoint slices of this word
in a balanced tree and identify each of the six constants with its primorial. -/


namespace A340230.SmallSquarefreeMasks.PeriodicBits

/-- A finite periodic mask, evaluated by a single geometric quotient. -/
def repeatBits (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

private def bitSum (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)

private theorem bitSum_succ (d k : ℕ) :
    bitSum d (k + 1) = bitSum d k + 2 ^ (d * k) := by
  simp [bitSum, Finset.sum_range_succ]

private theorem bitSum_lt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    bitSum d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    have hexp : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [bitSum_succ]
    calc
      bitSum d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) hexp

/-- The fast quotient is exactly the sum of separated one-bits. -/
theorem repeatBits_eq_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeatBits d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [repeatBits, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm

private theorem bitSum_testBit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (bitSum d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    rw [bitSum_succ, ← Nat.or_two_pow_eq_add_of_lt (bitSum_lt hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)

/-- Bit n of the finite periodic mask is set exactly at the first k multiples
of d, including zero. No assertion is made for the degenerate period d = 0. -/
theorem testBit_repeatBits {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (repeatBits d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [repeatBits_eq_sum hd]
  change (bitSum d k).testBit n = true ↔ _
  rw [bitSum_testBit hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn

end A340230.SmallSquarefreeMasks.PeriodicBits

namespace A340230.SmallSquarefreeMasks

/-- The inclusive primorial after adjoining one more possible prime. -/
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]

/-- Product of the next n integers whose corresponding bitmap bit is zero. -/
def intervalProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * intervalProduct k (a+1) (flags >>> 1)

theorem intervalProduct_correct (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * intervalProduct n a flags := by
  induction n generalizing a flags with
  | zero => simp [intervalProduct]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1) = a+1+k by omega, ih (a+1) (flags >>> 1) hs, primorial_step a, intervalProduct]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Setting every second and later multiple of d leaves the divisor itself unmarked. -/
def multiples (d : ℕ) : ℕ :=
  A340230.SmallSquarefreeMasks.PeriodicBits.repeatBits d (65521 / d + 1) <<< (2*d)

private theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases hdn : 2*d ≤ n
  · simp only [hdn, decide_true, Bool.true_and, true_and]
    rw [A340230.SmallSquarefreeMasks.PeriodicBits.testBit_repeatBits hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left hdn hdiv)
  · simp [hdn]

/-- The wheel visits all primes as well as some harmless composite divisors. -/
def qualified (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)

private theorem qualified_two_le {d : ℕ} (h : qualified d = true) : 2 ≤ d := by
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem qualified_prime {d : ℕ} (hd : d.Prime) : qualified d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with hq' | rfl
      · omega
      · simp
    · simp [h]
  simp only [qualified, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]

/-- The bitmap begins with the two nonprimes 0 and 1. -/
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if qualified (k+1) then flags k ||| multiples (k+1) else flags k

private theorem flags_spec {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, qualified d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have tiny : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,qualified] using tiny
  | succ k ih =>
    rw [flags]
    by_cases p : qualified (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, multiples_spec (by have := qualified_two_le p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,hdk,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hdk with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · have hne : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩

theorem flags_prime {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [flags_spec hn]
  constructor
  · intro h
    by_contra nh
    have hn2 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,qualified_prime hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using hsq),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (qualified_two_le hd) (by have := qualified_two_le hd; omega) hv

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Split the bitmap before multiplying so both the extracted words and the product
    tree stay bounded by the size of their own interval. -/
def balancedProduct : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => intervalProduct n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    balancedProduct h a k (bits % 2^k) *
      balancedProduct h (a+k) (n-k) (bits >>> k)

theorem balancedProduct_correct (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * balancedProduct h a n bits := by
  induction h generalizing a n bits with
  | zero => exact intervalProduct_correct n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _

/-- Evaluate a checked slice of a given global nonprime bitmap. -/
def piece (bits depth start len : ℕ) : ℕ :=
  balancedProduct depth start len ((bits >>> (start+1)) % 2^len)

theorem primorial_piece (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * piece bits depth start len := by
  apply balancedProduct_correct
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

end A340230.SmallSquarefreeMasks


namespace A340230.SmallSquarefreeMasks


private def window (a len : ℕ) := piece (flags 255) 9 a len

private theorem window_correct (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * window a len :=
  primorial_piece _ _ _ _ (fun _ hn => flags_prime hn) hr

private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (prior : primorial a = x) (step : x * window a len = y) :
    primorial (a + len) = y := by
  rw [window_correct a len hr, prior, step]

private theorem tier0 : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)

private theorem tier1 : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) tier0 (by decide +kernel)

private theorem tier2 : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) tier1 (by decide +kernel)

private theorem tier3 : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) tier2 (by decide +kernel)

private theorem tier4 : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) tier3 (by decide +kernel)

private theorem tier5 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) tier4 (by decide +kernel)


theorem value_eq_primorial (i : Fin 6) : value i = primorial (cut i) := by
  fin_cases i
  · exact tier0.symm
  · exact tier1.symm
  · exact tier2.symm
  · exact tier3.symm
  · exact tier4.symm
  · exact tier5.symm

theorem value_squarefree (i : Fin 6) : Squarefree (value i) := by
  rw [value_eq_primorial]
  exact squarefree_primorial _

theorem prime_dvd (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ cut i) :
    p ∣ value i := by
  rw [value_eq_primorial]
  exact hp.dvd_primorial_iff.mpr h

end A340230.SmallSquarefreeMasks
end

/- SquarefulExceptions -/
section
namespace A340230.SquarefulExceptions

/-- Starting value, initial divisor count, failing offset, and a factor that
contains complete prime powers of that neighbor. -/
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (166746132844, 6, 4, 16), (170987977924, 6, 0, 268),
  (96821685724, 6, 0, 76), (137320744324, 6, 0, 76),
  (162304981924, 6, 5, 81), (143923896124, 6, 4, 64),
  (207599207524, 6, 0, 236), (98058948124, 6, 1, 625),
  (94718041324, 6, 4, 16), (202166259124, 6, 1, 17125),
  (135024109324, 6, 4, 16), (91046716924, 6, 4, 512),
  (99515376724, 6, 0, 14044), (201461821324, 6, 4, 16),
  (163100813324, 6, 4, 16), (99924284524, 6, 4, 16),
  (115744953724, 6, 0, 4916), (142986267124, 6, 1, 1625),
  (156605990524, 6, 2, 10602), (124554938524, 6, 5, 124554938529),
  (95207182324, 6, 2, 673542), (193804836219, 6, 0, 81),
  (140254818219, 6, 5, 16), (197555538759, 6, 1, 40),
  (204110183650, 12, 0, 1850), (62316197050, 12, 6, 64),
  (85148666950, 12, 1, 85148666951), (83563051450, 12, 6, 64),
  (188566884724, 6, 0, 1348), (171733314747, 6, 5, 64),
  (36583258630, 12, 0, 2890), (89251809250, 12, 0, 250),
  (99503447350, 12, 0, 2050), (197273879644, 12, 0, 306532),
  (206930977324, 6, 4, 16), (190029325450, 12, 6, 16),
  (201505107370, 12, 6, 16), (138793512580, 12, 2, 138793512582),
  (111222752020, 12, 3, 111222752023), (131206950520, 12, 0, 40),
  (172075334920, 12, 0, 40), (140254818220, 12, 4, 16),
  (126890919150, 12, 2, 16), (73248773319, 6, 1, 40),
  (99941522, 6, 4, 99941526), (1832424722, 6, 2, 640484),
  (2938224482, 6, 3, 35400295), (4237705922, 6, 1, 6171),
  (9228154658, 6, 5, 2401), (27527495522, 6, 1, 1539483),
  (32218895858, 6, 1, 252339), (59153552882, 6, 1, 1809),
  (64175830322, 6, 0, 146882), (72375666722, 6, 5, 8281),
  (167482726322, 6, 6, 167482726328), (193590064322, 6, 0, 354482),
  (182924541339, 6, 0, 123), (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144), (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237), (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370), (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130), (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980), (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850), (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150), (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257), (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239), (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489), (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170), (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237), (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872), (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830), (139513532890, 12, 0, 260830),
  (117209468084, 6, 0, 116)]

def knownBad (m K : ℕ) : Bool := witnesses.any (fun w => w.1 == m && w.2.1 == K)

private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := smallTau d
  let target := 2^j*w.2.1
  decide (j < 7 ∧ d ≠ 0 ∧ d*u = n ∧ d.gcd u = 1 ∧
    ((u = 1 ∧ t ≠ target) ∨ (1 < u ∧ (target%t ≠ 0 ∨ target < 2*t))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : witnesses.all valid = true := by decide +kernel

private theorem two_le_tau {u : ℕ} (h : 1 < u) : 2 ≤ u.divisors.card := by
  have subs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card subs
  simpa [ne_of_lt h] using c

theorem knownBad_sound (m K : ℕ) (hk : knownBad m K = true) :
    ¬ (∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j < 7 ∧ d ≠ 0 ∧ d*u = a+j ∧ d.gcd u = 1 ∧
    ((u = 1 ∧ smallTau d ≠ 2^j*k) ∨ (1 < u ∧ (2^j*k%smallTau d ≠ 0 ∨ 2^j*k < 2*smallTau d)))) = true at hv
  obtain ⟨hj,hd,hm,co,bad⟩ := of_decide_eq_true hv
  have cop : d.Coprime u := co
  rw [smallTau_eq hd] at bad
  have val : d.divisors.card*u.divisors.card = 2^j*k :=
    (cop.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases bad with ⟨hu,wrong⟩|⟨hu,rem|below⟩
  · exact wrong (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have greater := Nat.mul_le_mul_left d.divisors.card (two_le_tau hu)
    rw [val] at greater
    omega

end A340230.SquarefulExceptions
end

/- ReducedCheck -/
section
namespace A340230.ReducedCheck
open ExactEnumeration

/-- The largest selected cutoff is 65,521. -/
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)

private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p ≤ z.1 → p ∣ z.2

private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩

/-- Once the size inequality holds, exactly one gcd tests all squares up to the cutoff. -/
def testMask (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else testMask n weight rest

private theorem testMask_false {n : ℕ} (hn : n ≠ 0)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → 11 ≤ p) (h3 : 3 ∣ n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs = false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n) ∣ p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_three hn (by decide : 0 < 11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])

def term (n t : ℕ) : Bool := match StripCounts.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u < 11^needed v) || ((v%3 == 0) && testMask u (11^(needed v-2)) rows)

theorem term_false {n t : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = t) : term n t = false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v = 1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0 < 11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3 ∣ u.divisors.card
    · rw [←hv,testMask_false (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]

def runOffsets (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)

private theorem offsets_false {m K : ℕ} (hm : 0 < m) (h : ∀ i < 7, (m+i).divisors.card = 2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i < 7) : runOffsets m K is = false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_false (by omega : m+i ≠ 0) (h i (hi i hmem))] at yes

private theorem except_false {m K : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*K) :
    SquarefulExceptions.knownBad m K = false := by
  by_contra! hn
  exact SquarefulExceptions.knownBad_sound m K (by simpa using hn) h

def alone (m K skip : ℕ) : Bool := runOffsets m K ([6,5,4,3,2,1,0].filter (·!=skip)) ||
  SquarefulExceptions.knownBad m K

def paired (l K : ℕ) : Bool := runOffsets l K [5,4,3,2,1] ||
  ((term l K || SquarefulExceptions.knownBad l K) &&
    (term (l+7) (128*K) || SquarefulExceptions.knownBad (l+1) (2*K)))

theorem alone_false {m K : ℕ} (hm : 0 < m) (h : ∀ i < 7, (m+i).divisors.card = 2^i*K) (skip : ℕ) : alone m K skip = false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i < 7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_false hm h _ hi,except_false h]

theorem paired_left_false {l K : ℕ} (hl : 0 < l) (h : ∀ i < 7, (l+i).divisors.card = 2^i*K) : paired l K = false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i < 7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card = K := by simpa using h 0 (by decide)
  simp [paired,offsets_false hl h _ hi,term_false (by omega : l ≠ 0) start,except_false h]

theorem paired_right_false {l K : ℕ} (h : ∀ i < 7, (l+1+i).divisors.card = 2^i*(2*K)) : paired l K = false := by
  have common : runOffsets l K [5,4,3,2,1] = false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K) = 2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ = i by omega]
    rw [show l+1+(i-1) = l+i by omega,power] at eq
    simp [term_false (by omega : l+i ≠ 0) eq] at yes
  have last : (l+7).divisors.card = 128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_false (by omega : l+7 ≠ 0) last,except_false h]

end A340230.ReducedCheck
end

/- RunFamilies -/
section
namespace A340230.SquarefulTrees

inductive Family where
  | left | right | paired | half
  deriving DecidableEq

def bound (f : Family) : ℕ := if f=.half then 106768415253 else 213536830506

def divisorCount (f : Family) (K : ℕ) : ℕ := match f with
  | .left | .paired => 64*K
  | .right | .half => 32*K

def lower (f : Family) : ℕ := if f=.half then 5 else 3

def allowed (f : Family) (q : ℕ) : Bool := if f=.half then q%4 == 1 else true

end A340230.SquarefulTrees
end

/- PrimeChecks -/
section
namespace A340230.PrimePower

theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p = true → g p = true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start = true) :
    scan g cap exp step fuel start = true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]

private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b = true → g k l b = true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v = 0
  · simpa only [inspect,if_pos hz] using h
  · simp only [inspect,if_neg hz] at h ⊢
    apply scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (hfg _ _ _)

def checkedTree (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => known 0 k lo base || reject base
  | depth+1, k, lo, base =>
    known (depth+1) k lo base ||
      (if k = 0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))

theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b = true → verify bound primeOK reject d k l b = true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base = true) :
    verify bound primeOK reject depth k lo base = true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k = 0
    · simpa only [verify,if_pos hz] using (show reject base = true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i = true

/-- Store an arithmetic interval and its proof as an ordinary checked data declaration. -/
structure RowCertificate (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : RowSpan ok first last

theorem RowSpan.join {ok : ℕ → Bool} {a b c : ℕ} (l : RowSpan ok a b) (r : RowSpan ok b c) :
    RowSpan ok a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi

def rowBlock (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && rowBlock ok n (start+1)

theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start = true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i = start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)

def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i < size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base

theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b = true) :
    verify bound primeOK reject d k l b = true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h

end A340230.PrimePower
end

/- PrimeFilter -/
section
namespace A340230.PrimeFilter

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e = 0 then acc % modulus else
      powLoop modulus fuel (if e%2 = 1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)

theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2 = 1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1 = e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2) = e by omega]
      rw [eq] at hmod
      exact hmod

/-- A one-sided Fermat test. Its rejection proves compositeness. -/
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1

theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]


/-- Product of the primes through 997. The sole mathematical fact used about
the stored integer is its verified divisibility into 997 factorial. -/
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel

/-- The trial mask covers the small divisors needed for the factor enumeration.
For a large input, the test may pass composites. This is safe for enumeration. -/
def trialMask : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6

def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd trialMask == 1

private theorem trialMask_dvd : trialMask ∣ (167 : ℕ).factorial := by decide +kernel
private theorem possiblePrime_small : ∀ n : Fin 168,
    n.val.Prime → possiblePrime n.val = true := by decide +kernel

theorem possiblePrime_prime (p : ℕ) (hp : p.Prime) : possiblePrime p = true := by
  by_cases h : p ≤ 167
  · exact possiblePrime_small ⟨p,by omega⟩ hp
  · have hno : ¬p ∣ trialMask := fun d => h (hp.dvd_factorial.mp (d.trans trialMask_dvd))
    simp [possiblePrime,h,hp.coprime_iff_not_dvd.mpr hno]

def viable (m : ℕ) : Bool :=
  let half := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*half).gcd smallMask == 1) &&
  fermatTwo m && fermatTwo half

theorem viable_of {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48 = 37 ∨ m%768 = 637)
    (h₃ : m%9 = 1 ∨ m%9 = 4 ∨ m%81 = 25 ∨ m%81 = 52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask = 1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997 < p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩

end A340230.PrimeFilter
end

/- PrimeGaps -/
section
namespace A340230.PrimeGaps

open PrimePower

private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]

private def word1 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]

private def word2 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]

private def word3 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]

private def word4 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]

private def word5 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]

private def word6 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]

private def word7 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]

private def word8 : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]

private def word9 : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]

private def word10 : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]

private def word11 : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]

private def word12 : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]

private def word13 : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]

private def word14 : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]

private def word15 : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]

private def word16 : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]

private def word17 : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]

private def word18 : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]

private def word19 : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]

private def word20 : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]

private def word21 : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]

private def word22 : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]

private def word23 : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]

private def word24 : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]

private def word25 : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]

private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then word0 else (if j < 2 then word1 else word2)) else (if j < 4 then word3 else (if j < 5 then word4 else word5))) else (if j < 9 then (if j < 7 then word6 else (if j < 8 then word7 else word8)) else (if j < 11 then (if j < 10 then word9 else word10) else (if j < 12 then word11 else word12)))) else (if j < 19 then (if j < 16 then (if j < 14 then word13 else (if j < 15 then word14 else word15)) else (if j < 17 then word16 else (if j < 18 then word17 else word18))) else (if j < 22 then (if j < 20 then word19 else (if j < 21 then word20 else word21)) else (if j < 24 then (if j < 23 then word22 else word23) else (if j < 25 then word24 else word25))))))[i%24]?.getD 0

def gap (n : ℕ) : ℕ := if n < 19968 then (word (n/32) >>> (6*(n%32)))%64 else 0

private def linked (n : ℕ) : Bool := gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))

private theorem gap_step {n : ℕ} (h : 0 < gap n) : PrimeFilter.possiblePrime n = false ∧ gap n = gap (n+1)+1 := by
  have low : n < 19968 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl

/-- Skipping a composite interval keeps every possible prime in the enumeration. -/
theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ p) : n+gap n ≤ p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n = p := by omega
    subst n
    by_cases hz : gap p = 0
    · simp [hz]
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).1
      simp [PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap n = 0
    · simpa [hz] using hn
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

end A340230.PrimeGaps
end

/- FastChoices -/
section
namespace A340230.ExactEnumeration

private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t = key then xs else divisorChoices t

private theorem select_eq {k : ℕ} {xs : List ℕ} (hc : xs = divisorChoices k) (t : ℕ) : select k t xs = divisorChoices t := by
  unfold select; split <;> simp_all

private theorem list1 : [] = divisorChoices 1 := by decide +kernel

private theorem list2 : [2] = divisorChoices 2 := by decide +kernel

private theorem list3 : [3] = divisorChoices 3 := by decide +kernel

private theorem list4 : [2,4] = divisorChoices 4 := by decide +kernel

private theorem list6 : [2,3,6] = divisorChoices 6 := by decide +kernel

private theorem list8 : [2,4,8] = divisorChoices 8 := by decide +kernel

private theorem list9 : [3,9] = divisorChoices 9 := by decide +kernel

private theorem list12 : [2,3,4,6,12] = divisorChoices 12 := by decide +kernel

private theorem list16 : [2,4,8,16] = divisorChoices 16 := by decide +kernel

private theorem list18 : [2,3,6,9,18] = divisorChoices 18 := by decide +kernel

private theorem list24 : [2,3,4,6,8,12,24] = divisorChoices 24 := by decide +kernel

private theorem list32 : [2,4,8,16,32] = divisorChoices 32 := by decide +kernel

private theorem list36 : [2,3,4,6,9,12,18,36] = divisorChoices 36 := by decide +kernel

private theorem list48 : [2,3,4,6,8,12,16,24,48] = divisorChoices 48 := by decide +kernel

private theorem list64 : [2,4,8,16,32,64] = divisorChoices 64 := by decide +kernel

private theorem list72 : [2,3,4,6,8,9,12,18,24,36,72] = divisorChoices 72 := by decide +kernel

private theorem list96 : [2,3,4,6,8,12,16,24,32,48,96] = divisorChoices 96 := by decide +kernel

private theorem list128 : [2,4,8,16,32,64,128] = divisorChoices 128 := by decide +kernel

private theorem list144 : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = divisorChoices 144 := by decide +kernel

private theorem list192 : [2,3,4,6,8,12,16,24,32,48,64,96,192] = divisorChoices 192 := by decide +kernel

private theorem list256 : [2,4,8,16,32,64,128,256] = divisorChoices 256 := by decide +kernel

private theorem list288 : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = divisorChoices 288 := by decide +kernel

private theorem list384 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = divisorChoices 384 := by decide +kernel

private theorem list512 : [2,4,8,16,32,64,128,256,512] = divisorChoices 512 := by decide +kernel

private theorem list576 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = divisorChoices 576 := by decide +kernel

private theorem list768 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = divisorChoices 768 := by decide +kernel

private theorem list1152 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = divisorChoices 1152 := by decide +kernel

private theorem list1536 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = divisorChoices 1536 := by decide +kernel

def fastChoices (t : ℕ) : List ℕ :=
  (if t < 64 then (if t < 12 then (if t < 4 then (if t < 2 then select 1 t [] else (if t < 3 then select 2 t [2] else select 3 t [3])) else (if t < 8 then (if t < 6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t < 9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t < 24 then (if t < 16 then select 12 t [2,3,4,6,12] else (if t < 18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t < 36 then (if t < 32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t < 48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t < 288 then (if t < 128 then (if t < 72 then select 64 t [2,4,8,16,32,64] else (if t < 96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t < 192 then (if t < 144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t < 256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t < 576 then (if t < 384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t < 512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t < 1152 then (if t < 768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t < 1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))

theorem fastChoices_eq (t : ℕ) : fastChoices t = divisorChoices t := by
  unfold fastChoices
  exact (if h : t < 64 then by rw [if_pos h]; exact (if h : t < 12 then by rw [if_pos h]; exact (if h : t < 4 then by rw [if_pos h]; exact (if h : t < 2 then by rw [if_pos h]; exact select_eq list1 t else by rw [if_neg h]; exact (if h : t < 3 then by rw [if_pos h]; exact select_eq list2 t else by rw [if_neg h]; exact select_eq list3 t)) else by rw [if_neg h]; exact (if h : t < 8 then by rw [if_pos h]; exact (if h : t < 6 then by rw [if_pos h]; exact select_eq list4 t else by rw [if_neg h]; exact select_eq list6 t) else by rw [if_neg h]; exact (if h : t < 9 then by rw [if_pos h]; exact select_eq list8 t else by rw [if_neg h]; exact select_eq list9 t))) else by rw [if_neg h]; exact (if h : t < 24 then by rw [if_pos h]; exact (if h : t < 16 then by rw [if_pos h]; exact select_eq list12 t else by rw [if_neg h]; exact (if h : t < 18 then by rw [if_pos h]; exact select_eq list16 t else by rw [if_neg h]; exact select_eq list18 t)) else by rw [if_neg h]; exact (if h : t < 36 then by rw [if_pos h]; exact (if h : t < 32 then by rw [if_pos h]; exact select_eq list24 t else by rw [if_neg h]; exact select_eq list32 t) else by rw [if_neg h]; exact (if h : t < 48 then by rw [if_pos h]; exact select_eq list36 t else by rw [if_neg h]; exact select_eq list48 t)))) else by rw [if_neg h]; exact (if h : t < 288 then by rw [if_pos h]; exact (if h : t < 128 then by rw [if_pos h]; exact (if h : t < 72 then by rw [if_pos h]; exact select_eq list64 t else by rw [if_neg h]; exact (if h : t < 96 then by rw [if_pos h]; exact select_eq list72 t else by rw [if_neg h]; exact select_eq list96 t)) else by rw [if_neg h]; exact (if h : t < 192 then by rw [if_pos h]; exact (if h : t < 144 then by rw [if_pos h]; exact select_eq list128 t else by rw [if_neg h]; exact select_eq list144 t) else by rw [if_neg h]; exact (if h : t < 256 then by rw [if_pos h]; exact select_eq list192 t else by rw [if_neg h]; exact select_eq list256 t))) else by rw [if_neg h]; exact (if h : t < 576 then by rw [if_pos h]; exact (if h : t < 384 then by rw [if_pos h]; exact select_eq list288 t else by rw [if_neg h]; exact (if h : t < 512 then by rw [if_pos h]; exact select_eq list384 t else by rw [if_neg h]; exact select_eq list512 t)) else by rw [if_neg h]; exact (if h : t < 1152 then by rw [if_pos h]; exact (if h : t < 768 then by rw [if_pos h]; exact select_eq list576 t else by rw [if_neg h]; exact select_eq list768 t) else by rw [if_neg h]; exact (if h : t < 1536 then by rw [if_pos h]; exact select_eq list1152 t else by rw [if_neg h]; exact select_eq list1536 t)))))

theorem mem_fastChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ fastChoices (d*u) := fastChoices_eq (d*u) ▸ mem_divisorChoices d u hd hu

end A340230.ExactEnumeration
end

/- PrimeScan -/
section
namespace A340230.PrimeScan
open ExactEnumeration

/-- The next admissible integer is known to lie at or before the next prime. -/
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGaps.gap lo
    if p^e ≤ cap then yes p && walk yes cap e fuel (p+1) else true

theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo ≤ p)
    (hc : p^e ≤ cap) (hf : p-lo < fuel) (hh : walk yes cap e fuel lo = true) : yes p = true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    have hx : x ≤ p := PrimeGaps.reach hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e ≤ cap then yes x && walk yes cap e fuel (x+1) else true) = true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x = p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p = true → g p = true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo = true) : walk g cap e fuel lo = true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e ≤ cap
    · simp only [walk,show (lo+PrimeGaps.gap lo)^e ≤ cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+PrimeGaps.gap lo)^e ≤ cap from hc]

def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u = 1 then walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo

def tree (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t = 1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t = 1 then reject b else (fastChoices t).all fun d =>
      branch B allowed reject (tree B allowed reject known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t = 1) : n = 1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (B : ℕ) (allowed reject : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0 < b) (c : DivisorChain lo t n) (bound : b*n ≤ B) (valid : allowed (b*n) = true)
    (h : tree B allowed reject empty depth t lo b = true) : reject (b*n) = true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1) = t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p ≤ p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t = 1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b = true → tree B allowed reject empty d t lo b = true)
    (d t lo b : ℕ) (h : tree B allowed reject known d t lo b = true) :
    tree B allowed reject empty d t lo b = true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t = 1
    · simpa only [if_pos ht] using (show reject b = true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e = 1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh

end A340230.PrimeScan
end

/- ReducedRuns -/
section
namespace A340230.ReducedRuns
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScan.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScan.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0 < q) (small : q ≤ bound f)
    (ht : q.divisors.card = divisorCount f K) (hlo : ∀ p, p.Prime → p ∣ q → lower f ≤ p)
    (hres : allowed f q = true) (checked : search f K = true) : reject f K q = true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScan.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRuns
end

/- PrimeStart -/
section
/-!
Necessary conditions on a seven-term doubling run with prime initial value.
The two progressions and the odd anchor coprimality substantially reduce the
finite search for OEIS A340230(7).
-/

namespace A340230.PrimeStart

def Run (m : ℕ) : Prop :=
  ∀ i < 7, (m+i).divisors.card = 2^i*m.divisors.card

theorem prime_of_two {n : ℕ} (h : n.divisors.card = 2) : n.Prime := by
  have hn : 1 < n := by
    by_contra! hh
    interval_cases n <;> simp_all
  have hne : n ≠ 0 := by omega
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [hne]
  have eq := Finset.eq_of_subset_of_card_le subset (by simp [h, ne_of_lt hn])
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro a ha had
  have mem := Nat.mem_divisors.mpr ⟨had,hne⟩
  rw [←eq] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  omega

private theorem one_of_one {n : ℕ} (h : n.divisors.card = 1) : n = 1 := by
  have hn : n ≠ 0 := by intro f; simp_all
  by_contra f
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp [hn]
    · obtain rfl := Finset.mem_singleton.mp hd
      simp [hn]
  have := Finset.card_le_card subset
  simp [h, Ne.symm f] at this

private theorem tau_pow_mul {p e u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) :
    (p^e*u).divisors.card = (e+1)*u.divisors.card := by
  rw [((hp.coprime_iff_not_dvd.mpr hu).pow_left e).card_divisors_mul,
      Nat.divisors_prime_pow hp]
  simp

private theorem three_dvd_tau_four {n : ℕ} (h : n % 8 = 4) :
    3 ∣ n.divisors.card := by
  have eq : n = 2^2*(n/4) := by omega
  have odd : ¬2 ∣ n / 4 := by omega
  calc
    3 ∣ (2^2*(n/4)).divisors.card := by rw [tau_pow_mul Nat.prime_two odd]; simp
    _ = n.divisors.card := by rw [←eq]

/-- A factor with exact 2-adic valuation two would contribute three to its divisor count. -/
theorem mod_eight {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) : m % 8 = 5 := by
  have ex (i : ℕ) (hi : i < 7) : (m+i)%8 ≠ 4 := by
    intro hv
    have ht := three_dvd_tau_four hv
    rw [hr i hi, h] at ht
    interval_cases i <;> norm_num at ht
  have h0 := ex 0 (by decide)
  have h1 := ex 1 (by decide)
  have h2 := ex 2 (by decide)
  have h3 := ex 3 (by decide)
  have h4 := ex 4 (by decide)
  have h5 := ex 5 (by decide)
  have h6 := ex 6 (by decide)
  omega

/-- The first two required divisor counts give two simultaneous primes. -/
theorem two_primes {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m.Prime ∧ ((m+1)/2).Prime := by
  refine ⟨prime_of_two h, prime_of_two ?_⟩
  have hm := mod_eight hr h
  have odd : ¬2 ∣ (m+1)/2 := by omega
  have h₁ : (m+1).divisors.card = 4 := by simpa [h] using hr 1 (by decide)
  have eq : 2 ^ 1 * ((m+1)/2) = m+1 := by omega
  have hτ := tau_pow_mul (e:=1) Nat.prime_two odd
  rw [eq, h₁] at hτ
  omega

private theorem not_five (hr : Run 5) : False := by
  have t := hr 2 (by decide)
  exact (by decide : ¬((5+2).divisors.card = 2^2*(5:ℕ).divisors.card)) t

/-- The two primes omit two residue classes modulo three. -/
theorem mod_twenty_four {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 24 = 13 := by
  have hm := mod_eight hr h
  obtain ⟨p,q⟩ := two_primes hr h
  have p3 : ¬ 3 ∣ m := by
    intro hh
    have := (Nat.dvd_prime_two_le p (by decide : 2 ≤ 3)).mp hh
    omega
  have q3 : ¬ 3 ∣ (m+1)/2 := by
    intro hh
    have eq := (Nat.dvd_prime_two_le q (by decide : 2 ≤ 3)).mp hh
    have f : m = 5 := by omega
    exact not_five (f ▸ hr)
  omega

/-- The surviving 2-adic exponents of the fourth entry are three and seven. -/
theorem branch_mod_two {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 48 = 37 ∨ m % 768 = 637 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+3) (by omega) 2 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_two hu
  have ht : (m+3).divisors.card = 16 := by simpa [h] using hr 3 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 16 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 16) divides
  have p := (two_primes hr h).1
  have he' : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 7 ∨ e = 15 := by
    have : e ≤ 15 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7 | h15
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card = 1 := by omega
    rw [one_of_one uu] at he
    have mm : m = 32765 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 32765) (mm ▸ p))

/-- The surviving 3-adic exponents of the third entry are one and three. -/
theorem branch_mod_three {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 81 = 25 ∨ m % 81 = 52 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+2) (by omega) 3 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_three hu
  have ht : (m+2).divisors.card = 8 := by simpa [h] using hr 2 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 8 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 8) divides
  have he' : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 7 := by
    have : e ≤ 7 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card = 1 := by omega
    rw [one_of_one uu] at he
    have mm : m = 2185 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 2185) (mm ▸ (two_primes hr h).1))

/-- A prime square dividing one of the seven entries must divide it to at least the third power. -/
theorem square_implies_cube {m p i : ℕ} (hr : Run m) (h : m.divisors.card = 2)
    (hp : p.Prime) (hi : i < 7) (hs : p^2 ∣ m+i) : p^3 ∣ m+i := by
  obtain ⟨u, he⟩ := hs
  by_contra hcube
  have hu : ¬p ∣ u := by
    rintro ⟨a, rfl⟩
    exact hcube ⟨a, by rw [he]; ring⟩
  have ht := tau_pow_mul (e:=2) hp hu
  rw [←he, hr i hi, h] at ht
  have bad : 3 ∣ 2^i*2 := ⟨_,ht⟩
  interval_cases i <;> norm_num at bad

/-- The largest odd entry has neither 3 nor 5 as a prime factor. -/
theorem last_coprime_thirty {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    (m+6).Coprime 30 := by
  have hm := mod_twenty_four hr h
  have hq := (two_primes hr h).2
  have n5 : ¬5 ∣ m+6 := by
    intro h5
    have hh : 5 ∣ (m+1)/2 := by omega
    have := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 5)).mp hh
    omega
  have n3 : ¬3 ∣ m+6 := by omega
  have n2 : ¬2 ∣ m+6 := by omega
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr n2
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr n3
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  exact (h2.mul_left (h3.mul_left h5)).symm

end A340230.PrimeStart
end

/- SixStart -/
section
namespace A340230.SixStart

/-- Separate the complete power of a known prime divisor. -/
private theorem extract {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    ∃ e r : ℕ, 0 < e ∧ ¬p ∣ r ∧ n = p^e*r ∧ n.divisors.card = (e+1)*r.divisors.card := by
  let e := padicValNat p n
  let r := n.divMaxPow p
  have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hd)
  have hmul : p^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
  have hnr : ¬p ∣ r := Nat.not_dvd_divMaxPow hp.one_lt hn
  refine ⟨e,r,he,hnr,hmul.symm,?_⟩
  rw [← hmul, ((hp.coprime_iff_not_dvd.mpr hnr).pow_left e).card_divisors_mul,
    Nat.divisors_prime_pow hp]
  simp

theorem three_is_prime_square {n : ℕ} (h : n.divisors.card = 3) : ∃ p : ℕ, p.Prime ∧ n = p^2 := by
  have hn : n ≠ 0 := by intro he; simp [he] at h
  have hn1 : n ≠ 1 := by intro he; simp [he] at h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  obtain ⟨e,r,he,_,hm,ht⟩ := extract hp hn (Nat.minFac_dvd n)
  have hd : e+1 ∣ 3 := ⟨r.divisors.card,h.symm.trans ht⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have el : e ≤ 2 := by omega
  have he2 : e = 2 := by interval_cases e <;> first | rfl | norm_num at hd
  have hr : r.divisors.card = 1 := by rw [he2,h] at ht; omega
  refine ⟨p,hp,?_⟩
  simpa [he2,(Nat.divisors_card_eq_one_iff r).mp hr] using hm

/-- The three even shapes with exactly six divisors. -/
theorem even_six {m : ℕ} (heven : 2 ∣ m) (h : m.divisors.card = 6) :
    m = 32 ∨ (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4*p) ∨
      (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 2*p^2) := by
  have hn : m ≠ 0 := by intro he; simp [he] at h
  obtain ⟨e,r,he,hnr,hm,ht⟩ := extract Nat.prime_two hn heven
  have hd : e+1 ∣ 6 := ⟨r.divisors.card,h.symm.trans ht⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
  have el : e ≤ 5 := by omega
  have ed : e = 1 ∨ e = 2 ∨ e = 5 := by
    interval_cases e <;> first | decide | norm_num at hd
  rcases ed with rfl | rfl | rfl
  · right; right
    have h3 : r.divisors.card = 3 := by rw [h] at ht; omega
    obtain ⟨p,hp,rfl⟩ := three_is_prime_square h3
    refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa using hm⟩
    rintro rfl; norm_num at hnr
  · right; left
    have h2 : r.divisors.card = 2 := by rw [h] at ht; omega
    have hp := PrimeStart.prime_of_two h2
    exact ⟨r,hp,hp.odd_of_ne_two (by rintro rfl; norm_num at hnr),by simpa using hm⟩
  · left
    have h1 : r.divisors.card = 1 := by rw [h] at ht; omega
    simpa [(Nat.divisors_card_eq_one_iff r).mp h1] using hm

theorem even_run_shapes {m : ℕ} (he : 2 ∣ m)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*6) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4*p) ∨ (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 2*p^2) := by
  rcases even_six he (by simpa using h 0 (by decide)) with rfl | h'
  · have h33 : (33 : ℕ).divisors.card = 12 := by simpa using h 1 (by decide)
    have hn : (33 : ℕ).divisors.card ≠ 12 := by decide +kernel
    exact (hn h33).elim
  · exact h'

end A340230.SixStart
end

/- CompositeRuns -/
section
namespace A340230.CompositeRuns
open ReducedRuns

abbrev Counts (m K : ℕ) : Prop := ∀ i < 7, (m+i).divisors.card = 2^i*K

private theorem odd_rough {n : ℕ} (h : n%2 = 1) (p : ℕ) (hp : p.Prime) (hn : p ∣ n) : 3 ≤ p := by
  have := hp.two_le
  by_contra! lt
  have eq : p = 2 := by omega
  rw [eq] at hn
  omega

theorem odd_left {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (odd : m%2 = 1)
    (h : Counts m K) (checked : search .left K = true) : False := by
  have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
  have a := search_sound (f:=.left) (K:=K) (q:=m+6) (by omega) (by change m+6 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.alone (m+6-6) K 6 = true at a
  simp [ReducedCheck.alone_false hm h] at a

theorem odd_paired {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (odd : m%2 = 1)
    (h : Counts m K) (checked : search .paired K = true) : False := by
  have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
  have a := search_sound (f:=.paired) (K:=K) (q:=m+6) (by omega) (by change m+6 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.paired (m+6-6) K = true at a
  simp [ReducedCheck.paired_left_false hm h] at a

theorem even_right {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (even : m%2 = 0)
    (h : Counts m K) (checked : search .right K = true) : False := by
  have ht : (m+5).divisors.card = 32*K := by simpa using h 5 (by decide)
  have a := search_sound (f:=.right) (K:=K) (q:=m+5) (by omega) (by change m+5 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.alone (m+5-5) K 5 = true at a
  simp [ReducedCheck.alone_false hm h] at a

theorem even_paired {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (even : m%2 = 0)
    (h : Counts m (2*K)) (checked : search .paired K = true) : False := by
  have ht : (m+5).divisors.card = 64*K := by simpa [←Nat.mul_assoc] using h 5 (by decide)
  have a := search_sound (f:=.paired) (K:=K) (q:=m+5) (by omega) (by change m+5 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.paired (m+5-6) K = true at a
  have he : m+5-6+1 = m := by omega
  have h' : Counts (m+5-6+1) (2*K) := he ▸ h
  rw [ReducedCheck.paired_right_false h'] at a
  exact Bool.noConfusion a

theorem four_prime {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : 4*p < 213536830501)
    (h : Counts (4*p) 6) (checked : search .half 6 = true) : False := by
  let q := 2*p+3
  have qodd : ¬2 ∣ q := by dsimp [q]; omega
  have eq : 2*q = 4*p+6 := by dsimp [q]; omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr qodd).card_divisors_mul
  have h6 := h 6 (by decide)
  rw [eq,h6,show (2:ℕ).divisors.card = 2 by decide] at hc
  have ht : q.divisors.card = 192 := by omega
  have p3 : p ≠ 3 := by
    rintro rfl
    have bad := h 1 (by decide)
    exact (by decide +kernel : (4*3+1:ℕ).divisors.card ≠ 2^1*6) bad
  have nr : ¬3 ∣ q := by
    intro hq
    have hd : 3 ∣ 2*p := (Nat.dvd_add_left (dvd_refl 3)).mp hq
    have hdp := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h1 <;> omega
  have lower (r : ℕ) (hr : r.Prime) (hd : r ∣ q) : 5 ≤ r := by
    by_contra! smallr
    have rh := hr.two_le
    interval_cases r <;> first | exact qodd hd | exact nr hd | norm_num at hr
  have hr : SquarefulTrees.allowed .half q = true := by
    obtain ⟨v,hv⟩ := odd
    change ((2*p+3)%4 == 1) = true
    simp only [beq_iff_eq]; omega
  have a := search_sound (f:=.half) (K:=6) (q:=q) (by dsimp [q]; omega)
    (by change 2*p+3 ≤ 106768415253; omega) ht lower hr checked
  change ReducedCheck.alone (2*q-6) 6 6 = true at a
  rw [eq,Nat.add_sub_cancel,ReducedCheck.alone_false (by have := hp.pos; omega) h] at a
  exact Bool.noConfusion a

def squareTest (a : ℕ) : Bool :=
  let p := 2*a+1
  !PrimeFilter.possiblePrime p || ReducedCheck.alone (2*p^2) 6 7

theorem twice_square {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : 2*p^2 < 213536830501)
    (h : Counts (2*p^2) 6) (cover : PrimePower.RowSpan squareTest 0 163377) : False := by
  obtain ⟨a,ha⟩ := odd
  have hpa : p = 2*a+1 := by omega
  have bound : a < 163377 := by
    by_contra! large
    have low := Nat.pow_le_pow_left (by omega : 326755 ≤ p) 2
    norm_num at low
    omega
  have hc := cover a (by omega) bound
  simp [squareTest,←hpa,PrimeFilter.possiblePrime_prime p hp,
    ReducedCheck.alone_false (show 0 < 2*p^2 by have := hp.pos; positivity) h] at hc

end A340230.CompositeRuns
end

/- CompositeBranches -/
section
namespace A340230.CompositeRuns

theorem four_prime_lower (checked : ReducedRuns.search .half 6 = true) (p : ℕ)
    (hp : p.Prime) (ho : Odd p) (run : Counts (4*p) (4*p).divisors.card) :
    213536830501 ≤ 4*p := by
  have notTwo : ¬2 ∣ p := by obtain ⟨a,ha⟩ := ho; omega
  have cop : Nat.Coprime 4 p := (Nat.prime_two.coprime_iff_not_dvd.mpr notTwo).pow_left 2
  have counts := cop.card_divisors_mul
  have second : p.divisors.card = 2 := by simp [hp.divisors,ne_of_lt hp.one_lt]
  rw [show (4 : ℕ).divisors.card = 3 by decide,second] at counts
  change (4*p).divisors.card = 6 at counts
  by_contra! small
  exact four_prime hp ho small (show Counts (4*p) 6 from counts ▸ run) checked

theorem paired_lower (checked : ReducedRuns.search .paired 6 = true) (m : ℕ) (hm : 0 < m)
    (shape : (m % 2 = 1 ∧ m.divisors.card = 6) ∨ (m % 2 = 0 ∧ m.divisors.card = 12))
    (run : Counts m m.divisors.card) : 213536830501 ≤ m := by
  by_contra! small
  rcases shape with ⟨odd,h6⟩ | ⟨even,h12⟩
  · exact odd_paired hm small odd (h6 ▸ run) checked
  · exact even_paired (K:=6) hm small even (show Counts m 12 from h12 ▸ run) checked

end A340230.CompositeRuns
end

/- ReducedFront -/
section
namespace A340230.ReducedRuns
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i < size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScan.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b = true) : subtree f K PrimeScan.empty d t l b = true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRuns
end

/- R6Half -/
section
namespace A340230.R6Half
open ReducedRuns PrimePower
private def checkedBlock (test : ℕ → Bool) (start len : ℕ)
    (h : rowBlock test len start = true := by
      set_option maxRecDepth 32768 in
      set_option maxHeartbeats 0 in
      decide +kernel) : RowCertificate test start (start+len) :=
  ⟨rowBlock_sound test len start h⟩

private def p0 : Array ℕ := #[0x11400400a0068, 0x71bc0040130026, 0x15c5800402d0026, 0x210d00040330026, 0xe2c00c0240047, 0x45a400c0240048, 0x51db800c0600026, 0xf3c0140150047, 0x24900140240047, 0x11c4c0140180026, 0x3789801409f0026, 0xe801c0160088, 0x103e401c01e0026, 0x2197801c0340026, 0x3886c01c0450026, 0x4632c01c0a60026, 0x4f15c01c0790027, 0xf402401e0088, 0x6f80240250047, 0x14bd00240180026, 0x35c180240460026, 0x49c040240840026, 0x5507c0240640027, 0x2475802c0390026, 0x3dc0802c05b0026, 0x34007060b, 0x2b1680340390026, 0x1a54003c0280026, 0x2632c03c0870026, 0x44009060b, 0x2780440150088, 0x125404400a0048]
private def p1 : Array ℕ := #[0x26900440100048, 0x24dd00440250027, 0x346a404407e0027, 0x3e30c04406a0026, 0x4c00a060b, 0x1e404c0090089, 0x147c04c00a0048, 0x3d8004c0220048, 0x411c04c01e0047, 0x2cdc004c0460027, 0x1c1c0540280047, 0x1632405402d0026, 0x1e77c0540240027, 0x59bc40540630026, 0x2469c05c0b40026, 0x283c06402a0047, 0xa6680640160026, 0x1453806400c0048, 0x186a00640340026, 0x1c69c0640240026, 0x331300640600026, 0x1c406c00c0089, 0x13d006c0160047, 0xf45806c0150026, 0x2385406c0340026, 0x304dc06c04c0026, 0x3712406c0ae0026, 0x46dcc06c0450027, 0x4c80806c08e0026, 0x1807401300c8, 0xdc40740340047, 0x17c01807400a0028]
private def p2 : Array ℕ := #[0x1cf807c0160047, 0xae3407c0090048, 0x1385407c0250026, 0x2784007c05a0026, 0x80840180109, 0x9be40840240026, 0x222e80840a90026, 0x4223c0840570027, 0x1c7008c0220047, 0xe8f808c0160026, 0x222e008c0340026, 0x2820808c0460026, 0x4781008c0600026, 0x48d6408c05a0026, 0xc09400f0109, 0xc3c009401f0026, 0x262d40940360026, 0x306580940520026, 0x395a00940460026, 0x142c09c0220047, 0x1a73809c0220026, 0x4e2a409c0570027, 0x240480ac02a0026, 0x486280ac0570026, 0xb540b40100047, 0x1bbc0b400f0047, 0x330e00b40640026, 0x3a3b80b404b0026, 0x10880bc00f0047, 0x6580c40160047, 0xb0f80c40100026, 0x2a4440c40420026]
private def p3 : Array ℕ := #[0x382d80c40460026, 0x1ba40cc0070049, 0xf0ec0cc0240026, 0x2a9280cc0370026, 0x6480d40180047, 0xf0e40d40130026, 0x1db800d40930026, 0x344700d40370027, 0x362840d409d0026, 0x44d200d40360027, 0x17340dc01f0047, 0x192300dc0240026, 0x30d2c0dc0540027, 0x3e2740dc0520026, 0x584d00dc0780027, 0x10d440e40240026, 0x130d00e40340026, 0x2b7d40e40630026, 0x3b0a80e40a90026, 0x1e680ec0100048, 0x100f400c00c8, 0x16680f401b0047, 0x18340f40180047, 0xf2680f40250026, 0x170bc0f402d0026, 0x1840fc0090089, 0x1b7cc0fc0880026, 0x477a00fc0640026, 0x17ce7c0fc00a0028, 0x34d01040220047, 0xadfc1040160026, 0xc60c1040150026]
private def p4 : Array ℕ := #[0x162741040280026, 0x1db501040240026, 0xfc10c00a0088, 0x1d810c0180088, 0x130a810c01e0027, 0x2760c10c0340027, 0x4756010c0700026, 0x2c11400a010a, 0x167011401f0047, 0x2d52c11404f0026, 0x30cf41140640026, 0x477881140a90026, 0x4d48011408e0027, 0x19b3c11c05b0026, 0x2bbfc11c0570026, 0x3707411c0c90026, 0x599e411c0720026, 0xd141240450047, 0x22a7c1240220027, 0x4c5ac1240780026, 0xcf0812c0180026, 0x205d012c0370026, 0x9f81340160047, 0x1b3c1340240047, 0x1f101340280047, 0x530413400a0027, 0x2706c13406a0026, 0x38ccc13404f0026, 0x245813c0150048, 0x18ce413c02a0026, 0x4569013c04b0027, 0x661ec13c0720026]
private def p5 : Array ℕ := #[0x101aac13c00c0027, 0x18c82813c0100027, 0x1b2c1440330047, 0x1778814402d0026, 0x1c5bc1440310027, 0x2014c00a0109, 0x1706414c0720026, 0x3ccb014c0ae0026, 0x3e80814c0600026, 0x154009030a, 0x1681540160089, 0x102fc1540150026, 0x1935c15401e0027, 0x2a21015409a0026, 0x39ae41540610026, 0x4b7441540540027, 0xc5b415c0370026, 0x19afc15c0240026, 0x2e20415c0460026, 0x3013015c04b0026, 0x3d10015c0630026, 0xa41640180088, 0x2701640100088, 0x330301640630026, 0x49f016c0220047, 0x621c16c00a0027, 0xf39416c0160026, 0x1a20816c04c0026, 0x19e417401f0047, 0x1fe81740280048, 0x1b7541740240026, 0x17c00a030a]
private def p6 : Array ℕ := #[0x1217417c0150026, 0x1458c17c01e0026, 0x1abd017c04b0026, 0x4056017c0840026, 0x43d3c17c04c0026, 0x5454c17c0540027, 0xac18401b0088, 0x30418400c0089, 0x1a4ac18402a0026, 0x319a41840400026, 0x373e018405b0027, 0x53d101840810026, 0x1374418c0450026, 0x1b02018c0330026, 0x35ab018c0810027, 0xf6019400f0047, 0xfec19401f0047, 0x21abc1940460026, 0x2c9301940630026, 0x3a1c01940750026, 0x3854819c04b0026, 0x39a9c19c0600026, 0x4de9819c08e0026, 0x4efdc19c06a0026, 0x5e19419c04f0027, 0x9ac41a400a0048, 0x1f0041a40240027, 0x10d01ac0130047, 0x11ab41ac0220026, 0x38c541ac0570027, 0x41a841ac08b0026, 0xc1b400c0109]
private def p7 : Array ℕ := #[0xd9c1b40130047, 0x10e41b401b0047, 0x306dc1b40390026, 0x336fc1b40750026, 0xfc41bc0390047, 0x32fd81bc0570026, 0x486bc1bc04c0027, 0xf81c401f0088, 0xc741c40150048, 0x14a81c40310047, 0x26b41c40250047, 0x5f4901c40700027, 0x1cc00c030a, 0x198c1cc0240048, 0x3da41cc0180047, 0xaff01cc0310026, 0xbd81d400f0047, 0xc641d401e0047, 0x212c1d40280047, 0x2cc381d40750026, 0x3f1581d404c0026, 0x5c2301d40790027, 0x1dc009030a, 0xacd41dc00f0026, 0x222a81dc04c0026, 0x3afb01dc09a0026, 0x3c5041dc06a0026, 0x50c0c1dc0610026, 0x1e4006040b, 0x12e41e40150047, 0x2acc1e40240047, 0x82741e400a0027]
private def p8 : Array ℕ := #[0x6b6941e40540027, 0xf081ec02d0047, 0x1cb41ec0250047, 0xe1941ec0460026, 0x1ae1c1ec0360026, 0x28c241ec0390027, 0x1d89e81ec00c0028, 0x21981f40280048, 0x245041f40310026, 0x35e1c1f40540026, 0x4b5001f40640026, 0x4f6501f40520026, 0x65a181f400c0027, 0xc3c1fc01b0047, 0x18d01fc0370047, 0x3750c1fc0630026, 0xd42040100088, 0xcc282040130026, 0x5552c2040790026, 0x1c9420c01f0047, 0x4c8d420c0520026, 0x650b420c0730026, 0x21400a030a, 0x11382140160047, 0x11d421400f0047, 0x256f021404b0026, 0x262f821404c0026, 0x2bd342140450026, 0x4368c21406a0026, 0x5a1202140840026, 0x5cb3c2140640027, 0x1421c01000c8]
private def p9 : Array ℕ := #[0x29a421c0220048, 0x1955021c02a0027, 0x1ef8c21c05a0026, 0x3769021c07e0026, 0x404c021c0b80026, 0x14602c21c00c0027, 0x2f02240150088, 0x37b742240610026, 0x362822c01e0048, 0x1215022c01b0026, 0x144dc22c02a0026, 0x31a1422c0640026, 0x404b022c05a0026, 0x470f822c08d0026, 0xc042340160047, 0xa1502340240026, 0x514d823405b0026, 0x23c007030a, 0x2ffc423c0600026, 0x782440130088, 0x1e2824402d0047, 0x214824401e0048, 0x195b42440220026, 0x35ee42440360026, 0xfe3024c0160027, 0x1586c24c02d0026, 0x195c824c0180026, 0xbe42540100047, 0x1b0c25401e0047, 0x2f66025404f0026, 0x42f302540730027, 0x4c47c25409c0026]
private def p10 : Array ℕ := #[0xcbd025c01f0027, 0x2ef3c25c0250027, 0xbd42640180047, 0x103426401e0047, 0x76782640250026, 0x10cdc2640180026, 0x3a8982640750026, 0x52f102640810027, 0xd59826c01e0026, 0x7f02740180047, 0x1dd02740240047, 0x2d9d02740460027, 0x376382740af0026, 0x1e0427c0240047, 0x610c27c00c0026, 0x2364427c0700026, 0x2847827c04f0026, 0x28400c030a, 0x11b82840400047, 0x14d82840160047, 0x19ec2840340047, 0x22202840310047, 0xad9428400c0027, 0xf6502840310026, 0x24d342840340026, 0x2e39828404c0026, 0x3b6242840870026, 0x5199c28406a0026, 0x19da028c0280026, 0x3eefc28c0630026, 0x1b802940360048, 0x33b82940250047]
private def p11 : Array ℕ := #[0xf33429400a0048, 0x2ed602940420026, 0x17429c0150088, 0x289829c0250048, 0x364429c0130048, 0x2a4007040b, 0x1a582a40220047, 0xb6342a400a0027, 0x38b5c2a40600026, 0x484302a406a0026, 0x5c9082a40610027, 0x121c2ac01e0047, 0x84682ac0250026, 0x219a42ac0450026, 0x3ce982ac06a0026, 0x416c82ac0750026, 0x4a9bc2ac0880026, 0x5cb302ac0810027, 0x12e0cc2ac00c0028, 0x187c582ac00f0028, 0x2f102b400f0026, 0xd9b02b40150026, 0x119a42bc02a0026, 0xe302c40180047, 0x153942c40220026, 0x25a8c2c40390026, 0x23663c2c400f0027, 0x1942cc0160068, 0x13a02cc02a0047, 0x1c4c02cc01e0027, 0x4e4d42cc0460026, 0x1dac2d40160047]
private def p12 : Array ℕ := #[0xd06c2d40100026, 0x14b502d40220026, 0x36ebc2d40840027, 0x4f5c02d408e0026, 0x22ec82dc0390026, 0x264ec2dc0600026, 0x269d02e40330027, 0x2ec009030a, 0x3182ec0160068, 0x220802ec0280026, 0x3d7a42ec04b0026, 0x5ec742ec06a0026, 0x11c2f40130088, 0x1b202f40130047, 0x237702f402a0027, 0x2b5c42f405a0026, 0x2cb182f40420026, 0x38e542f40330026, 0x3fa9c2f40520026, 0x4d9302f407e0026, 0xd82fc00c0068, 0x1d482fc0310047, 0x187dc2fc0250026, 0x2f0cc2fc0330027, 0x3b5ac2fc04f0026, 0x417902fc0570026, 0x4604c2fc06a0026, 0x10c30400700ca, 0x16eac3040540026, 0x2d79c30404b0027, 0x42e803040720026, 0x103c843040100027]
private def p13 : Array ℕ := #[0x219830c0150047, 0xdfe830c0130049, 0x366dc30c0400026, 0x49431400a0089, 0x29c43140220047, 0x1968831402a0026, 0x213243140280026, 0x343d43140450026, 0x13ad7831400f0027, 0x6ea431c01f0026, 0x3045c31c0870026, 0x13c32400f0088, 0x3a432400c0089, 0x1a05032402d0027, 0xa832c0130088, 0xb0c32c0220047, 0x1a4832c0160047, 0xdadc32c00f0027, 0x2ae7032c05b0026, 0x193c3340220047, 0x2a4c33401b0047, 0xf5a033402a0026, 0x2b4803340340026, 0x421bc3340730026, 0x15ec33c01e0047, 0xa04833c0250026, 0x28ad433c0450026, 0x5b3a833c05b0026, 0x34400a030a, 0x14cc3440090048, 0x20e1c34402d0027, 0x358f83440600026]
private def p14 : Array ℕ := #[0x3ad3034404b0026, 0xaec34c0100047, 0x655034c00c0026, 0xf84434c0150026, 0x1c3b434c0250026, 0x2734034c0310026, 0x2f56834c0610026, 0x3a60c34c05a0026, 0x10c35401e0088, 0xc8835401b0047, 0x355dc3540400026, 0x17fc35c01f0047, 0x3b8835c0220048, 0xf00035c00f0027, 0x20abc35c0420026, 0x4b88435c0870026, 0xcdc3640150047, 0xcac83640160026, 0xe9f43640100027, 0x12b0836401e0026, 0x25dd436406a0026, 0x3e4d836404c0026, 0x4c36c3640090027, 0x626583640700026, 0x92836c0160047, 0x190436c0240047, 0x1c4c36c0310047, 0xbda036c0100027, 0x45f5036c05a0026, 0x20183740150047, 0x3f73837404c0026, 0x201037c00f0048]
private def p15 : Array ℕ := #[0xb55c37c01e0026, 0x4352437c04b0027, 0x18093c37c0100027, 0x17d438401e0048, 0x24b83840240047, 0x2353c3840600026, 0x2c36c3840450027, 0x465c83840720026, 0x561583840750027, 0xaac38c0160047, 0xc5038c0100048, 0x58e038c00a0027, 0x1a80838c01e0026, 0x47e3438c0610026, 0x5189438c05a0026, 0x250c3940180047, 0x3b643940220048, 0x1a78839401f0026, 0x35fc439408d0026, 0x86c39c0130047, 0x1353439c0280026, 0x1547c39c00a0048, 0x298ac39c0460026, 0xa943a401b0047, 0xd503a40130048, 0x33fc3a401b0048, 0xdfdc3a40220027, 0x303483a40640026, 0x3ede43a40810026, 0x12343ac0220047, 0x1ae003ac01e0026, 0x235143ac04b0026]
private def p16 : Array ℕ := #[0x29fb83ac04f0026, 0x379443ac0340026, 0x46b183ac05b0026, 0x5b5f43ac0780027, 0x1fc3b40160088, 0xbf03b40090089, 0x12e003b402d0026, 0x3070c3b40330027, 0x379583b404f0026, 0x539f03b40640026, 0x1583bc00f0067, 0x1bfc3bc0340047, 0x1e903bc0150047, 0x4d1d83bc0520026, 0x103c400a00c9, 0x20e03c40130048, 0x1ade83c402d0026, 0x24a503c40360026, 0xdb43cc0160047, 0x18a4c3d402a0026, 0x465783d404c0027, 0x5db4c3d40700026, 0x18943dc0090048, 0x26dc43dc02d0027, 0x46ea83dc04c0026, 0x52e243dc0600026, 0x1fa83e401f0047, 0x1f4e03e40310027, 0x3b4c43e40730026, 0x402f83e404b0026, 0x589fc3e40630026, 0x19b3643e40150027]
private def p17 : Array ℕ := #[0x19883ec0130047, 0x1f8c3ec01f0047, 0x7e143ec0160048, 0xedcc3ec01b0026, 0x11c483ec00c0049, 0x44a083ec0640026, 0x516903ec0810026, 0x38343f40240048, 0x16dbc3f40220026, 0x183103f40310026, 0x358483f404b0026, 0x5ad783f40720026, 0x143fc00f00c8, 0x1cc3fc0150088, 0x431c3fc0130026, 0x177dc3fc00a0048, 0x27e983fc0640026, 0x18bc4040250047, 0x25a040402d0047, 0x2c544040180047, 0x174c84040240027, 0x1b0f04040360026, 0x1c2fc4040280026, 0x3ce584040700027, 0x3ec6c40409d0026, 0x10bc40c01b0047, 0x186440c0180047, 0x1173c40c0130027, 0x1ba441401e0047, 0x1d0c4140150047, 0xca184140250026, 0x3349c4140450026]
private def p18 : Array ℕ := #[0x4f48041404f0027, 0xee63441400a0028, 0x332041c01b0048, 0x2ec6441c0370027, 0x382c841c0870027, 0xfa6042400f0026, 0x218b842402a0026, 0x34b844240750026, 0x43c244240420027, 0x124042c0160047, 0xccbc42c00f0026, 0x2d81842c0840026, 0x4772c42c06a0026, 0x1d04340180088, 0xb1c43402d0047, 0x1ad784340240026, 0x23a904340400026, 0x206843c0250048, 0x6a3c43c0130026, 0x142cc43c01b0026, 0x2df2443c0400026, 0x617d443c0750026, 0x9f44440130047, 0x27fa444402d0026, 0x1ba9444c02a0026, 0x52d2844c08d0026, 0x13bc4540180047, 0x257f84540390026, 0x4d1cc4540780026, 0x9dc45c00c0047, 0x1d8c45c01e0047, 0xd80845c0250026]
private def p19 : Array ℕ := #[0x36d3445c0450026, 0x4827845c0780026, 0x16684640250047, 0xed544640150026, 0x16d4c46401b0026, 0x41ee846404c0027, 0x4db944640640026, 0x20846c0130088, 0x222c46c0220047, 0x89c446c00f0026, 0x117f446c0160026, 0x55ecc46c0600026, 0x1b0847401b0047, 0x20304740330047, 0x24fa44740390026, 0xfc47c01f0088, 0x1356c47c0150027, 0x157e047c02a0026, 0x296b447c0400026, 0x5c8d447c0730026, 0x484009040b, 0xcc04840090048, 0x29f84840150047, 0x12448c00c0088, 0x16cc48c0160047, 0x31ed048c0460026, 0x4217c48c0630026, 0x9a44940330047, 0x2a744940280048, 0xa0084940130026, 0x2db844940360027, 0x2de404940310026]
private def p20 : Array ℕ := #[0x36cfc4940420026, 0x9ee849c0150026, 0x2c25449c04c0027, 0x3acf049c0700026, 0x136c4a400c0048, 0xd9f04a40160026, 0x174284a401f0026, 0x2a17c4a40310026, 0x442344a405a0026, 0x1c9704ac0310026, 0x217a44ac05b0026, 0x4c4b4003018b, 0x1d344b40310047, 0x144844b40160027, 0x1c24c4b402d0026, 0x264b84b40310026, 0x2604bc0130088, 0x15344bc0150047, 0x18b084bc01b0027, 0x4b9e04bc05b0026, 0xbd604c40150026, 0x1179c4c40330026, 0x12cf04c40180026, 0x402184c40360027, 0x505144c40790026, 0x13444cc0100048, 0x1ab04cc0340047, 0xc2444cc0130027, 0x11c804cc01b0026, 0x31e904cc0540026, 0x40c744cc04f0026, 0x51b284cc08e0026]
private def p21 : Array ℕ := #[0xa44d400c0067, 0x110c4d40130047, 0xe53c4d401b0026, 0x11ea84d40220026, 0x23c204d40330026, 0x1de1f04d400f0027, 0x19e984dc0330026, 0x1f8d44dc01f0027, 0x373d04dc0c30026, 0x573244dc0570026, 0x1c4e401000c8, 0x202184e40420026, 0x239e04e402a0027, 0x2892c4e40400026, 0x2dc4c4e40520026, 0x52c904e408b0026, 0x1ca6044e400c0027, 0x14784ec0280047, 0x422c4ec01f0048, 0xf3e84ec0250027, 0x317544ec0600026, 0x3de644ec0450027, 0x52eb84ec0810026, 0x628184ec0720026, 0x1e0c4f40340047, 0x22f84f40240047, 0xdab84f40130027, 0x1084fc0130067, 0x2204fc0070069, 0x115c4fc0220047, 0x12884fc0240047, 0x2b244fc0180048]
private def p22 : Array ℕ := #[0x436b04fc05b0026, 0x586b44fc0610026, 0xc45040160088, 0x15645040100047, 0x39e505040780026, 0x3b6605040a60026, 0x41ca450409f0026, 0xe4050c00a0048, 0x202450c0090069, 0x2ee850c0150047, 0x105140100109, 0xfb45140130047, 0x20f085140330026, 0x341d45140b80026, 0xb2451c0160047, 0x1e7051c0240047, 0x235c51c0180048, 0x430051c0090048, 0x248f851c01f0027, 0x3d71851c04c0026, 0x10085240100047, 0x197c5240220047, 0x73b852400f0026, 0x162b45240180027, 0x1913052401b0026, 0x3171c52404b0026, 0x3ac6852404f0026, 0x80852c0100047, 0xc5452c0250047, 0xc90052c01b0026, 0xfcf452c0130027, 0x4c57852c0790026]
private def p23 : Array ℕ := #[0x588b452c00a0027, 0x85340100109, 0xd053401b0088, 0x11385340220048, 0x2c905340280048, 0x101d85340250026, 0x3c1ac5340790026, 0x42df453405b0027, 0x148e853c0360026, 0x4dc6053c0640026, 0x8f45440220047, 0xb16454400f0027, 0x22c6054405b0026, 0x267ac5440280026, 0x37d405440870026, 0x4ec3454409a0026, 0x1fe454c0330047, 0xec6c54c01f0026, 0x1108454c01e0026, 0xb05540220088, 0x2419c55c0390026, 0x116fc56401f0026, 0x19d845640250026, 0x22de45640370026, 0xc56c00a0109, 0x156056c0240047, 0xeaa856c0100026, 0x1c07c56c0240026, 0x2f34856c05a0026, 0x1a445740250048, 0x1ac3857401b0027, 0x2ec245740e70026]
private def p24 : Array ℕ := #[0x4cd6457407e0026, 0x16f457c00c0048, 0x1019057c0160026, 0x296cc57c0420026, 0x34b4457c0610027, 0x5086c57c05a0026, 0x1ac58400f0089, 0x8b458401e0047, 0x10e85840160047, 0x12005840340047, 0x241745840840026, 0x4c14c5840700026, 0x573085840790026, 0x19058c01b0067, 0x16e458c0370047, 0x19de858c0520026, 0x1c59400f00c8, 0xd045940130047, 0x5df45940130026, 0x1b4d85940330026, 0x1dddc5940280026, 0x2ffb45940340027, 0x37e085940640026, 0x89c59c0150047, 0x2c87059c0dc0026, 0x16cc5a40240047, 0x156b85a40330026, 0x185345a400a0038, 0x3b3045a40420027, 0x544f85a40520027, 0x45ac007018a, 0x585ac0180088]
private def p25 : Array ℕ := #[0x14b345ac01b0026, 0x3085c5ac04f0026, 0x4147c5ac0460026, 0x4fa905ac0810026, 0x42edc5b404b0026, 0x4fcb85b40600026, 0x39d985bc0400026, 0x416745bc0570026, 0x481185bc0810026, 0x7d6385bc00c0027, 0x1585c40100068, 0x45285c40100048, 0x11db85c40250026, 0x159e05c40220026, 0x23e785c40570026, 0x3f2e05c404c0026, 0x4a4105c409a0026, 0x55e8c5c40720026, 0x20cc5cc0130048, 0x18ffc5cc01b0027, 0x3d6685cc07e0026, 0x49cec5cc0750026, 0x17a05d401e0047, 0x11a9c5d401b0026, 0x296745d404f0026, 0x1c2c85dc04f0026, 0x228bc5dc00a0049, 0x3ec385dc0450026, 0x4b2bc5dc0930026, 0x1385e40130067, 0x32fc5e40180048, 0x56885e401e0048]
private def p26 : Array ℕ := #[0x27785ec0160048, 0x32685ec0220048, 0x1eaa45ec02a0027, 0x313205ec0330026, 0x1d985f401e0047, 0x2c8185f404c0026, 0x3b2b45f406a0026, 0x1205fc01e0067, 0xd285fc0100047, 0x647d85fc0640027, 0x18106040390047, 0x1d8860402a0047, 0x181006040370026, 0x39e6860405b0026, 0x4dd3c6040570026, 0x166460c0310047, 0x12ba860c0250026, 0x30ce860c0610026, 0x3fd8860c0540027, 0x1b9b3c60c0130027, 0x239061401e0047, 0x25d546140bb0026, 0x2eb846140360027, 0x5d1a061406a0026, 0x114061c00c0048, 0x165461c02a0047, 0x2bc7461c05b0026, 0xf86240160088, 0x1163c62401e0026, 0x1b2a462404f0026, 0xe2462c01f0047, 0x342062c0250047]
private def p27 : Array ℕ := #[0x247e862c0810026, 0x53de062c0720027, 0x9a86340130047, 0x107f46340280027, 0x1441c6340330026, 0x37f986340420027, 0x434106340520026, 0xe8c63c0130047, 0x25d863c01b0047, 0x33c4c63c0390026, 0x3c0a463c0ae0026, 0x162c6440250048, 0x1eb46440160047, 0x36b4c6440570026, 0xad23864400a0028, 0xd064c0220088, 0x7ec64c02a0047, 0x102064c00f0048, 0x2d9cc64c04b0026, 0x3c46864c0360026, 0x4651c64c06a0026, 0xc86540150067, 0x106c65400c0047, 0x272686540370026, 0x2847465404b0026, 0x5323c6540610026, 0x556546540640027, 0x1c9c66400c0048, 0x1bbb06640240026, 0x2b2546640570026, 0x1b466c0070089, 0x75b866c0150026]
private def p28 : Array ℕ := #[0x1c09466c0400026, 0x5067866c05a0026, 0x1c146740240047, 0xd4d86740100027, 0x1bd4467401e0027, 0x35ce46740720026, 0x12c67c0180067, 0x115e467c0240026, 0x2c70467c0310026, 0x12468401e0088, 0xc146840180048, 0x604c68400f0026, 0x295c46840450026, 0x380606840b10026, 0x1f23868c09a0026, 0x2406c68c0720026, 0x4b20c68c0540026, 0x7a46940130047, 0x23886940330047, 0x258069401f0047, 0x100786940330026, 0x1eb1469402d0026, 0x251586940310027, 0x1069c004020b, 0x1c69c00c0109, 0x1176869c0100026, 0x1478869c0250026, 0x16b1469c0360026, 0x28c6069c02d0026, 0x5074c69c06a0026, 0x29186a401f0047, 0x3db86a40150048]
private def p29 : Array ℕ := #[0xf2306a401e0026, 0x1dccc6a40390026, 0x1598b86a400c0027, 0x706ac00c0067, 0x2286ac0090089, 0x9cd86ac01b0026, 0x109206ac0150026, 0x187746ac0330026, 0x1cc5c6ac01f0027, 0x3aae06ac08d0027, 0x686b40180088, 0xfa46b40130047, 0x3cdd86b40870026, 0x18de086b400f0027, 0x27c6bc0150088, 0x15b46bc01f0047, 0x6071c6bc0790026, 0x1cc86c40340047, 0x16aec6c40240026, 0x2aad86c409c0026, 0x1a1086cc01f0027, 0x1b1f46d40600026, 0x29c906d40310026, 0x30edc6d405b0026, 0x4846dc0070089, 0x78046dc00c0026, 0xd5886dc0130027, 0x1aad06dc0840026, 0x217186dc0250026, 0x4071c6dc0790026, 0xa9c6e40090048, 0x2eb46e401e0048]
private def p30 : Array ℕ := #[0x12ad06e40150026, 0x155786e40250027, 0x209f06e40390026, 0x27906ec0280047, 0x33986ec0160047, 0xa5e46ec0150026, 0x2e1606ec04c0027, 0x3d64c6ec0700026, 0x213b86f40340026, 0x231cc6f40360027, 0x2c8306f40520027, 0x4c1806f40880026, 0xfd46fc00a0089, 0x11146fc0160048, 0x22aa86fc0460026, 0x327506fc0700026, 0x4e87040100089, 0x1871c7040790026, 0x2bfec7040730026, 0x1070c01300c8, 0x21c6070c02a0026, 0x21c587140390026, 0x354107140630026, 0x4aaf47140730026, 0x171b071c0220026, 0x22c2c71c02d0026, 0x2866871c0390026, 0x446d871c05b0026, 0x4a3d071c0570027, 0x208c7240240047, 0xe6347240180026, 0x29d5872402a0026]
private def p31 : Array ℕ := #[0x3c6d872404c0026, 0x44e787240540026, 0x502f07240780026, 0x1e0472c00c0048, 0x42a5872c0700026, 0xd1c73400c0047, 0x2a8873c00f0048, 0x1f18873c0340026, 0x23fbc73c0520026, 0x594dc73c04b0027, 0x2317c7440310026, 0x2d5007440400026, 0x49c007440630026, 0x5d7dc74407e0026, 0x140c74c0250047, 0x31c1074c0870026, 0x466ec74c0630026, 0xf47540100088, 0xce87540180047, 0x13fb47540630026, 0x15dc87540370026, 0x1f9a47540220027, 0x12c8875c0150026, 0x2427475c0220026, 0x2cb9c75c0700026, 0x394dc75c0610026, 0x46ab075c05a0026, 0x8a1476400c0048, 0xb31876400f0048, 0x264387640390026, 0x439707640a90026, 0x4dbdc7640720026]
private def p32 : Array ℕ := #[0x76c00a020a, 0x2f4476c0090049, 0x3fac76c00f0026, 0x214e476c0390026, 0x25d1476c0420026, 0x39be876c0700026, 0x18232876c00c0027, 0xe6c77401f0047, 0x171587740250026, 0x26a2c7740520026, 0x31b5477c08b0026, 0x3ba5077c0400026, 0xde47840150047, 0x102d078401b0027, 0x1ff7878402d0026, 0x1c78c00900c9, 0x13478c00a0089, 0x119c78c0130047, 0x1c0078c0250047, 0x1869478c01f0026, 0x1da4078c0420026, 0xdaa6478c00a0027, 0x14dc7940330047, 0x210c79401f0047, 0x17f707940390026, 0x3dbbc7940340027, 0x3de787940730026, 0x554887940810026, 0x5c8507940630026, 0x1686e079400f0027, 0xb74079c0100027, 0x1f12879c02a0026]
private def p33 : Array ℕ := #[0x4149479c05b0027, 0x142c3079c00c0027, 0x1a2a2c79c00f0027, 0x27f507a405b0026, 0x406547a407e0026, 0x582687a406a0026, 0xc907ac01e0047, 0x35787ac0220047, 0x356c07ac0540026, 0x15c07b400f0048, 0x1ad47b40220047, 0xdbcc7b40160026, 0xea047b40340026, 0x346c7bc01e0048, 0x7c9c7bc0100026, 0x17f487bc0250027, 0x2c6507bc05b0026, 0x4db847bc0600026, 0x217d47c40240027, 0x214c7cc0180047, 0x23f47cc0250047, 0xd4987cc0420026, 0x330e47cc0390027, 0x47f087cc0540026, 0xec7d40130067, 0xf887d40220047, 0x149c7d400a0048, 0x1f007d40330047, 0x7f407d40160026, 0x29ca87d40360026, 0x3c5247d405b0026, 0x5144c7d40810026]
private def p34 : Array ℕ := #[0xc607dc0150047, 0xc6507dc0180026, 0x3a7a87dc04f0026, 0x45eb47dc0570026, 0x529987dc0730027, 0x1d4c7e40180047, 0x125707e40250026, 0x5157c7e40540026, 0xf987ec0150047, 0x1b147ec01f0048, 0x1063c7ec0220026, 0x383e47ec0880026, 0x47ee87ec0870026, 0x12d87f400c0047, 0xb0e47f40370026, 0x1f0d07f40420026, 0x294547f40460026, 0x2b0387f404b0026, 0x597f87f40730026, 0x247fc00c00c9, 0x226ec7fc0250027, 0x25ae07fc04b0026, 0x3a1707fc06a0026, 0x13f048040100027, 0x2860c80404c0026, 0x3143c8040b40026, 0x36e788040720026, 0x1480c00a00c8, 0x160880c0150048, 0x15b6c80c0160027, 0x2bee480c0640026, 0x8293880c0090028]
private def p35 : Array ℕ := #[0x129a081400a0038, 0x145481c01b0047, 0x1c60081c0280026, 0x2e97c81c0520026, 0x4f21c81c04f0026, 0x19c482400f0048, 0x1e748240090069, 0x860c82401e0026, 0x104608240160026, 0x1bedc82404c0026, 0x2cd908240460026, 0x4307c82404b0026, 0x4fea88240600026, 0x58082c00f0089, 0x7ee882c00c0026, 0x943c82c0100026, 0x11b5082c0240026, 0x26fa082c0090049, 0x2e48082c0700026, 0x34ac482c04f0026, 0x2771883404f0026, 0x29b308340790026, 0xa5c83c02a0047, 0x174083c0100048, 0x3307483c04b0026, 0x4694483c08e0026, 0xf408440220047, 0x697c8440090027, 0x105e48440160026, 0x3b3ac84405b0026, 0x6a4d48440630026, 0x1e95c84c0240026]
private def p36 : Array ℕ := #[0x3b05c84c0570026, 0x4c74484c0780026, 0x2cb885401f0047, 0x127bc8540340026, 0x453d885406a0027, 0x4ae1485408b0026, 0x24085c0150088, 0x29f485c01b0048, 0x541085c0130026, 0x186dc85c0330026, 0x31fec85c0640026, 0x4b03c85c07e0026, 0x45c886c0160026, 0x21b0086c0370026, 0x4dad486c08b0026, 0x1897f486c00a0028, 0x13fc8740180048, 0x14888740150047, 0x253d087c02d0026, 0x3035c87c0540026, 0x4362887c0640026, 0x568f487c07e0026, 0x17088400f0088, 0x1b0888402d0048, 0x20b88840150047, 0xa9388840130026, 0x305848840360027, 0x3c8c08840790026, 0x1fec88c0310047, 0x595888c00c0048, 0x149f888c0160027, 0x4761488c0570026]
private def p37 : Array ℕ := #[0x4c56088c06a0026, 0x7c04488c0090028, 0x245808940730026, 0x4f3488940930026, 0x330089c0150048, 0x1058c89c0340026, 0xe48a40130088, 0xfe688a40150027, 0x254348a40280027, 0xa08ac01f0088, 0x39588ac00f0048, 0x1a5b88ac0400026, 0x268f48ac0340026, 0x471948ac08e0026, 0x16c88b40180047, 0x3138c8b40540026, 0x3fe288b404f0026, 0x590588b40780026, 0x1c748bc0100048, 0xd3a88bc00f0048, 0x2d3888bc0390026, 0x32a7c8bc04f0026, 0x888c40180088, 0x93a48c40130026, 0x353788c408b0026, 0x57ce88c40640026, 0x15c8cc00a0088, 0xdab48cc0280026, 0x213848cc0310026, 0x2e6108cc0420026, 0x322388cc0400026, 0x1e8d48d40280026]
private def p38 : Array ℕ := #[0x24e8c8d40370026, 0x393648d40700026, 0x684fc8d40730026, 0x1188dc0150088, 0x28e88dc0130048, 0x313f08dc04c0026, 0x3863c8dc04b0026, 0x5d6808dc0780026, 0x2e8b48e40870026, 0x4bdec8e40930026, 0x1304248e400f0027, 0x2c208ec0240048, 0x106548ec0280026, 0x3d2308ec0610026, 0xf1c8f40130047, 0xfe188f40220026, 0x19fe48f400a0048, 0x201dc8f40400026, 0x31a688f40370026, 0x8fc00c020a, 0x285148fc0390026, 0x47dd88fc0930026, 0x136c9040100047, 0x1dd09040250047, 0x31a5890404f0026, 0x384fc9040630026, 0x4ef909040730026, 0x36c9490c0640026, 0x40fdc90c0810026, 0x1a49140180088, 0x135c9140310047, 0x1850c9140240026]
private def p39 : Array ℕ := #[0x26fa89140460026, 0x2726491402a0027, 0x2fdd891405a0026, 0x55a2491407e0026, 0x3091c00f00c9, 0x1cc9240060069, 0x93449240100026, 0x1c4f89240250027, 0x66f092c0100026, 0xd33892c0130026, 0x104fc92c01f0026, 0x4093400c010a, 0xb9493402a0047, 0x3da1c9340450026, 0x591409340750027, 0x66c6493406a0026, 0xe4893c0100047, 0x2da2493c0330027, 0x3d2f893c0930027, 0x452e89440450027, 0x398894c01f0047, 0x1531094c01e0026, 0x2530094c0370026, 0x11095400f0068, 0x5848c95406a0026, 0x11a2095c01e0026, 0x2477495c0340026, 0x3252c95c04c0026, 0x399f895c04b0026, 0x5135095c04f0027, 0x2284096402d0027, 0x3af449640790026]
private def p40 : Array ℕ := #[0x1bc496c0250047, 0x144b896c0240026, 0x2bd8496c05b0026, 0x1cc27496c00f0027, 0x1a189740310047, 0x84bc97400c0027, 0x4c7c097405a0027, 0x1e497c0150088, 0x10ec97c0250047, 0xec1097c01f0026, 0x1283897c0360026, 0x2af3c97c09d0026, 0x550fc97c04c0026, 0x1e689840330047, 0x259e49840310027, 0x27dfc9840330026, 0x2e8049940930026, 0x37d509940570027, 0x46f089940870026, 0xc4499c0180047, 0x19f099c01f0048, 0x1a81099c0540026, 0x2fef499c0780026, 0xe6c9a40150047, 0x681c9a40150026, 0x3fa7c9a40390026, 0x1b49ac00900c9, 0x25c9ac00a0089, 0x2d9b49ac0370026, 0x326d09ac08d0026, 0x3bd349ac0880026, 0x12bc9b40400047]
private def p41 : Array ℕ := #[0x199c09b40240027, 0x26f089b40340026, 0x727a09b40600027, 0x389bc007010a, 0x167f49bc01e0026, 0x29fac9bc02d0027, 0x3aeec9bc0420026, 0x3e5109bc0520027, 0x4b1989bc04b0026, 0x12ac9c401b0047, 0x1edc9c40250047, 0x2bd2c9c40390027, 0x546dc9c40630026, 0x989cc0180088, 0xe449cc0220047, 0x376889cc05b0026, 0x3eed89cc0640026, 0x19b89d40250047, 0x1bc09d40130048, 0x25349d40180048, 0x399809d40630027, 0x19b09dc0150047, 0x344289dc0e70026, 0x41c2c9dc0460026, 0x4a7a09dc0630026, 0x1c2089e40340027, 0x3e4549ec0610026, 0x14d7c9f40130026, 0x280489f40700026, 0x49db09f405a0026, 0x1d10ac9f400a0028, 0xd889fc0310047]
private def p42 : Array ℕ := #[0x19909fc0340047, 0x2d9649fc04c0026, 0x2df689fc0450026, 0x567749fc0780026, 0xeca040160088, 0xc68a040240047, 0x10910a0401e0026, 0x2d240a0405b0026, 0x31958a040540026, 0x232130a040100027, 0x14418a0c0310027, 0x2e930a0c0370027, 0xeec0a1401f0026, 0xa7a0a1c00c0026, 0x25c94a1c0540026, 0x3a770a1c0780026, 0x5528ca1c0610026, 0x6096ca1c05a0026, 0x270a240160068, 0x1e54a2402a0047, 0x27a0a240280047, 0x4410a240100026, 0x35218a240450027, 0x548d4a240720026, 0x611eca2404c0027, 0x18d4a2c01b0047, 0x918a3400f0047, 0x123ca340280047, 0x3c3c8a340540027, 0x118a3c00a0089, 0x17cc8a3c02d0026, 0x25210a3c0400027]
private def p43 : Array ℕ := #[0x391fca3c0790026, 0x4c9b4a3c07e0027, 0x5ae4ca3c06a0026, 0x1c54a440180047, 0x20f0a4401b0048, 0x143e0a4401f0026, 0x1710a4c0130047, 0x183d4a4c0220026, 0x32e64a4c0e10026, 0x49754a4c0870027, 0x25ca540160088, 0x598e0a5407e0026, 0x354090a540070028, 0x8a5c00c00c8, 0xc10a5c01b0047, 0x1e1ca5c0330047, 0xae7ca5c0130026, 0x156eca5c0220026, 0x22978a5c0390026, 0x3ce90a5c0400027, 0x410a640100089, 0x5924a6400f0026, 0x21c50a640220026, 0x29900a640370026, 0x34f1ca640420026, 0x244ca6c0220047, 0x2fe0a6c01f0047, 0x13c9ca6c0340026, 0x4aae4a6c05b0026, 0x2548a7401f0047, 0x16ffca7401b0026, 0x183aca740420026]
private def p44 : Array ℕ := #[0x10dca7c00c0047, 0x25a4a7c0240047, 0x10a3ca7c0180026, 0x1bc84a7c0420026, 0x26724a7c0330026, 0x3038ca7c07e0026, 0x43c5ca7c09a0026, 0x4a700a7c0750026, 0x13338a840360026, 0x1c398a840370026, 0x44140a8406a0026, 0x15195ca8400c0028, 0x1db64a8c01f0026, 0x4c358a940790026, 0x151ca9c00c0048, 0x218d0a9c0390026, 0x2dc0ca9c0310027, 0x2e6fca9c05b0026, 0x38364a9c0520026, 0x44feca9c0780026, 0x56aa8a9c0730026, 0x17cecaa40250026, 0x182f0aa40280026, 0x24370aa402d0026, 0x3ae04aa40630026, 0x1e8aac00f0088, 0x23c4caac0370027, 0x28364aac02d0027, 0x111acab401b0027, 0x22894ab40250026, 0x45e98ab405a0026, 0x37cabc0150068]
private def p45 : Array ℕ := #[0x16a0abc0240047, 0x18d0abc00f0047, 0x1fc40abc01b0027, 0x144ac401e0088, 0x1580ac40060089, 0x2c348ac40780026, 0x31d84ac40360027, 0x42c38ac40640026, 0x11a4acc0360047, 0x2fb8acc00f0048, 0x8cb0acc00c0027, 0xe6ecacc01e0026, 0x2d08ad40280047, 0x4964ad401e0048, 0x1c340adc0520026, 0x1ec0ae40150048, 0x2280ae40220047, 0x14fd4ae402a0026, 0x5668cae40720026, 0x5a8b8ae406a0027, 0x9dcaec0280047, 0x24b5caec0310026, 0xec0af40150048, 0x117caf40100048, 0x3d140af40b10026, 0xe4afc00f0088, 0x238afc0100088, 0x1008afc00a0047, 0x2c770afc0460026, 0x1e8cb0401f0047, 0x20bcb0402d0047, 0x23b4b0401b0047]
private def p46 : Array ℕ := #[0x3584b040250047, 0x1273cb040160027, 0x4ad94b040610027, 0x10ba4b0c0100026, 0x2fa3cb0c0330027, 0x385b0b0c0750026, 0x1044b1401b0047, 0xa6a8b140160026, 0x20304b140310026, 0x402e4b140ae0026, 0x16ccb1c0150048, 0x305f8b1c0340026, 0x49e2cb1c0730026, 0x5a6dcb1c06a0026, 0xe04b2402a0047, 0x1250b240280047, 0x4a310b240810026, 0x12da4b2c01f0026, 0x17bd8b2c0570026, 0x5a640b2c05a0027, 0x11848b3401e0026, 0x1c2e8b340390026, 0x2111cb340360026, 0x286d8b3402a0026, 0x2ad84b340540026, 0x2fbb8b3405b0026, 0x3a658b3404c0026, 0x513f8b340570026, 0xf540b3c0180026, 0x1a3b4b3c0240027, 0x27bb8b3c0460026, 0x1ed8b440150048]
private def p47 : Array ℕ := #[0x30954b440340027, 0x3d80cb440640026, 0x1124b4c02a0047, 0x2074b4c0150048, 0xb5400f020a, 0x15824b540340027, 0x32d5cb540390026, 0x4662cb5407e0026, 0x50294b540630026, 0x1ac4b5c0280047, 0x13ef4b5c0250027, 0x40ad0b5c0600026, 0x1a30b64007008a, 0xad74b640280026, 0x19810b640220026, 0x19e14b640360026, 0x24c88b640420026, 0x25804b6402a0027, 0x1104b6c01b0047, 0x2040b6c0160048, 0x2930b6c0220047, 0x114c8b6c00f0048, 0x190ecb6c02a0026, 0x21b48b6c0340026, 0x4cf14b6c0630026, 0x213cb7402a0047, 0x1d0e0b740450026, 0x2c298b7409c0026, 0x2bb74b7c0d80026, 0x3a610b7c0790026, 0x258cb8401b0047, 0x108a8b8400a0048]
private def p48 : Array ℕ := #[0x269f0b8402d0026, 0x32d2cb840400026, 0x1170b8c00a0048, 0x1a08b8c02a0047, 0x2638b8c01f0047, 0x2d54b8c0150048, 0x12628b8c0240026, 0x1bb74b8c0390026, 0x210c4b8c0600026, 0x10dcb940220047, 0x17f44b940220026, 0x417b8b9405b0026, 0x437f4b9c06a0026, 0x49230b9c04f0027, 0x297c0ba40cd0026, 0x5a5c8ba40750027, 0x6ecbac0150047, 0xf20bac0160047, 0x6d30bac0160026, 0x1027cbac0130027, 0x2909cbac0090027, 0x22334bb40330026, 0x32784bb40360027, 0x1624bc40160047, 0x1934bc40150047, 0x35fc8bc404c0026, 0x41440bc40780027, 0x53b04bc40750026, 0x5d76cbc40790027, 0x13b3cbcc0280026, 0x49778bcc0610026, 0x24d8bd402a0048]
private def p49 : Array ℕ := #[0x3fff4bd405a0026, 0xb8bdc0180088, 0x1e4bdc00a0089, 0x2c00bdc0250047, 0xf6d0bdc01f0026, 0x3022cbdc0360026, 0x3d058bdc0520026, 0x4021cbdc0400027, 0x3d050be40600026, 0x1cbec00f0109, 0x54bec00c00c9, 0x25d8bec02d0048, 0x7d58bec0180048, 0xece8bec0130026, 0x2a5b0bec0730026, 0x3369cbec0370027, 0x107cbf401e0047, 0x260cbf402a0047, 0x1adecbf40240026, 0x304d0bf40600026, 0x1fb00bfc0390026, 0x2e59cbfc05a0026, 0x38204bfc0cd0026, 0x1a8c040160088, 0x10f44c0401b0026, 0x1dbccc0401e0026, 0x24210c040450026, 0x4657cc040750026, 0x128c0c0090068, 0xf614c0c0180026, 0x2d754c0c0c90026, 0x3e57cc0c04b0026]
private def p50 : Array ℕ := #[0x4a084c0c0720026, 0x51014c0c07e0027, 0x601ccc0c06a0026, 0x2000c1400f0047, 0x2de4c1401f0048, 0x14210c1401e0026, 0x29a0cc140340026, 0x2ee44c140540026, 0xc1c010020a, 0x1770c1c0250047, 0x110314c1c0090028, 0xecb0c2400c0027, 0x28bc4c240720026, 0x31738c240570026, 0x1d028c2c04c0026, 0x2eae4c2c0610026, 0x65328c2c06a0027, 0x11e0c340180047, 0x12c9cc340220026, 0x21738c340310026, 0x2656cc3402d0026, 0x10c0c3c01f0047, 0x1750c3c0330047, 0xd744c3c0150027, 0x1ac8cc3c0390026, 0x2ce00c3c0520026, 0x3e54cc3c0a90026, 0x1f4c4400c0068, 0xf14c440150047, 0x38ff4c440750026, 0x4653cc440840026, 0x1a88c4c02d0047]
private def p51 : Array ℕ := #[0x898cc4c00f0049, 0x42538c4c0520026, 0x10a8c540100048, 0x1faa8c540700026, 0x1014c5c0370047, 0x354ccc5c0390027, 0x5018cc5c0700026, 0xd0c6400c0088, 0x180c640160088, 0x2c7cc640240047, 0x13aa4c640180026, 0x23a94c640460026, 0x2d6fcc640330026, 0x1720c6c0150048, 0x265cc6c0310047, 0x44188c6c06a0027, 0xa3f84c6c00c0027, 0xd4ad0c6c00f0027, 0x141b0c7402a0026, 0x40184c740810026, 0x4d5c8c7408d0026, 0xd0d88c7400c0027, 0x18c7c00f00c9, 0x2340c7c0180048, 0x2c190c7c0c30026, 0x10348c840220026, 0x1b7c0c8401e0027, 0x20194c8402a0026, 0x3ddc0c840400026, 0xb84c8c0100047, 0x1818c8c01e0047, 0xd6f4c8c0180026]
private def p52 : Array ℕ := #[0xc9400c0189, 0xfdcc940130047, 0x1c188c9408b0026, 0x3c0dcc9405a0026, 0x16c30c9c0370027, 0x1fa60c9c02a0026, 0x38f9cc9c0b40026, 0x1854ca40100047, 0x116d8ca40400026, 0x24fa8ca40750026, 0x18ccac0180067, 0xfc4cac0280047, 0x130ccac0370047, 0x10fb4cac0360026, 0xbccb40130088, 0x344ccb401e0048, 0x3f280cb40610026, 0x41698cb40600026, 0x47a20cb405a0026, 0x60fe8cb40720027, 0xcb48cbc0180026, 0x3c140cbc0640026, 0x196b0cc405a0026, 0x4ece8cc40600026, 0x13b4ccc0090048, 0x1490ccc0220047, 0x3538ccc0280047, 0x4fdd4ccc05b0026, 0x1370cd401f0047, 0x16b8cd401b0047, 0xbbe0cd40160027, 0x20144cd40240027]
private def p53 : Array ℕ := #[0x34130cd40520026, 0x3abd4cd405a0027, 0x58710cd404f0026, 0x60cdc009010a, 0x2ebd8cdc0450026, 0x44118cdc08d0026, 0x5b00ccdc0750026, 0x154ce401e0088, 0xf8cce40100047, 0x17a20ce40750026, 0x3dfb8ce404f0026, 0x578c8ce40730027, 0xd7ccec0160047, 0x1614cec0310047, 0x24d8cec0240047, 0x7050cec00c0027, 0x23f84cec02d0026, 0x144cf40160067, 0xa90cf400a0048, 0xcf70cf401b0026, 0x1de24cf404b0026, 0x23860cf404f0026, 0xcb8cfc01e0047, 0x982ccfc01b0026, 0x164b4cfc04f0026, 0x34bf8cfc0840026, 0xd04009020a, 0x78f8d040150048, 0x1108d0c0280047, 0x1566cd0c06a0026, 0x379d8d0c0700026, 0x1330d1402d0047]
private def p54 : Array ℕ := #[0x1678d140360047, 0x11924d140150026, 0x40f1cd1409c0027, 0x4e1a8d1404c0027, 0x18d1c00c00c8, 0xf54d1c0250047, 0xf9f0d1c01b0026, 0x239dcd1c02d0026, 0xf4cd240160047, 0x1780d240370047, 0x1fb4d2401e0048, 0x18f34d240340026, 0x20d88d240310026, 0x21990d240060049, 0x2a470d2c0420027, 0x3c38cd2c0520027, 0x48934d2c04b0026, 0x49618d2c07e0027, 0x28d4d340130047, 0x35624d3402a0027, 0x1650d3c0160047, 0x2488d3c0310047, 0xb9d4d3c00c0027, 0x12b94d3c0240026, 0x155b0d3c0280026, 0x4fa1cd3c0610026, 0xf4d4400f0067, 0x15bcd440150047, 0x278cd440250047, 0x12470d4401b0026, 0x2f9a8d440460026, 0x3f04cd440630026]
private def p55 : Array ℕ := #[0x615e8d440700027, 0xecd4c0150088, 0x1368d4c00c0047, 0x18390d4c0160026, 0x29924d4c04c0026, 0x2b65cd4c0450026, 0x2f9a0d4c04b0026, 0x43158d4c04f0027, 0x1638d5401e0047, 0xd62cd540130026, 0x2cd4cd540450026, 0xd73cd5c0100026, 0x10f04d5c0540026, 0x32c6cd5c0370027, 0x50dacd5c0790026, 0xf0cd6400f0047, 0x2348d640100048, 0x1f998d6404b0026, 0x100bcd6c0390026, 0x2e42cd6c0570026, 0x44ec0d6c08d0026, 0x428d740090089, 0x112cd740180047, 0x2809cd7402d0026, 0x431bcd740780026, 0xbcd7c0090068, 0x2f1c8d7c0720026, 0xb4d840130067, 0x4a0ecd840870026, 0x20d8c0100109, 0x26b30d8c0390026, 0x523e8d8c08b0026]
private def p56 : Array ℕ := #[0xa4d9401b0088, 0x1f1cd9401f0047, 0x1c088d940220026, 0x34ea8d9405b0027, 0x36cbcd9405a0026, 0x563dcd940700026, 0x10d9c00f00c8, 0x17f8d9c0180047, 0x1120cd9c01f0026, 0x208b0d9c0310026, 0x28998d9c0370026, 0x33b7cd9c0420026, 0x8da40130109, 0x94da40220088, 0xb84da400f0048, 0x18cacda401e0026, 0x9b0dac00a0047, 0x24ea0dac0870026, 0x1e0cdb40280047, 0x3804cdb40730026, 0x39258db404c0026, 0x4078dbc00c0026, 0x1a3f0dbc02a0026, 0x25264dbc05a0026, 0xeacdc402d0047, 0x1a3e8dc40360026, 0x22e08dc402a0026, 0x3e450dc40ae0026, 0x4f908dc40700026, 0xea4dcc01e0047, 0x44c8dcc00f0026, 0xab0cdcc0100026]
private def p57 : Array ℕ := #[0x28044dcc0b10026, 0x1724dd400f0047, 0xa3e8dd40330026, 0x1b29cdd402d0027, 0x30034dd40400026, 0x30980dd404b0026, 0xcddc0100109, 0x5cddc00a0067, 0x1268ddc0370047, 0x1a9cddc0220048, 0x18e7cddc0250026, 0x2cf64de40360026, 0x3be74de40400027, 0x560d0de40870026, 0x1b8dec0150088, 0x12ae4dec0330026, 0x263b4dec0640026, 0x123c0df401e0026, 0x14544df401f0026, 0x22068df402d0027, 0x44e38df40790026, 0x1590dfc0240048, 0x8034dfc0280026, 0x1b300dfc0420026, 0x2254cdfc0400026, 0x2556cdfc02a0026, 0x42aa4dfc0ae0026, 0x460c8dfc08b0026, 0x183db4dfc00c0027, 0x23ce0400a0089, 0x123b0e0401f0026, 0x2dea8e040360027]
private def p58 : Array ℕ := #[0x2eab0e0404c0026, 0x370c0e040420026, 0x4bfe8e040880026, 0x11ace0c02a0047, 0x278ce0c0150048, 0x89fce0c0160026, 0x178f8e0c0240026, 0x1aabce0c0340026, 0x3ce28e0c0630026, 0x27c0e1401b0048, 0x6ac8e140180026, 0x1f7d0e1404f0026, 0x39ce8e140780026, 0x14e40e1c01f0026, 0x365a4e1c0880026, 0xe4ce240360047, 0x6284e240130048, 0x19550e240240026, 0x42360e240700026, 0x45524e240610026, 0x62a5ce240730026, 0xce2c00f00c8, 0x124e2c0150067, 0x1d08e2c01f0047, 0x18e2ce2c0310026, 0x278c8e2c0420026, 0x4ba48e2c08b0027, 0x51484e2c0630026, 0x4000e3401e0048, 0x138d4e340390026, 0x3aa74e340640026, 0x16f4e3c00f0048]
private def p59 : Array ℕ := #[0x1139ce3c02a0026, 0x160e4400a0088, 0x1e6ce440310047, 0x1aa84e4401e0027, 0x4b378e4405a0026, 0x1540e4c0280047, 0x1b94e4c0130047, 0x38cce4c0090027, 0x1b3c8e4c0310026, 0x2064e5401b0047, 0x21518e5402d0026, 0x3dca4e540420027, 0x4ff94e540790026, 0xe14e5c01f0047, 0x26448e5c0460026, 0x42328e5c09f0027, 0xb50e640220047, 0xbfc8e640150027, 0x1f898e640360026, 0x27face640520026, 0x1b54ce6c0390026, 0x1d130e6c0220026, 0x37878e6c0720026, 0x32320e7405a0026, 0x47248e740600026, 0x7438e7c00a0027, 0x36a30e7c06a0026, 0x5e01ce7c0610026, 0x1ee0e8400f0048, 0x34db8e840700026, 0x5f630e840720026, 0xe8c00a020a]
private def p60 : Array ℕ := #[0x7888e8c0160026, 0x3aa1ce8c09f0026, 0x1631ce9402a0026, 0x46c10e940810026, 0x58d84e940750026, 0xf78e9c0160048, 0x14f0e9c0400047, 0x18a74e9c01f0026, 0x1f0b8e9c0570026, 0x36a10e9c04c0026, 0x4a484e9c0720026, 0x33844ea404c0026, 0x394b0ea400a0027, 0x521b8ea40640026, 0x2a2ceb40180047, 0xd29ceb40160026, 0x114c8eb40370026, 0x222f0eb40360026, 0x30e18eb405a0027, 0x557cceb40630026, 0x78ebc00a010a, 0xa8ebc0130088, 0x251a0ebc0280026, 0x56c8cebc0720027, 0x15fe1cebc00f0027, 0x8cec40100088, 0x154b4ec402a0026, 0xb9cecc00f0047, 0x7ced40160088, 0x8bf0ed401e0026, 0x45fa0ed404b0026, 0x880edc00a0089]
private def p61 : Array ℕ := #[0xfecedc0180047, 0x2381cedc0360026, 0x248b4cedc00f0027, 0xf828ee40160027, 0x1d48cee40310026, 0x5d44cee40090028, 0xf0eec01b0088, 0x19b4eec00f0048, 0x2d78eec01f0047, 0x2b804eec09f0026, 0x4d56ceec05b0027, 0xe8ef40180088, 0x44cef4006010a, 0x91cef40250047, 0x9490ef401b0026, 0x4d44cef40930026, 0x4e284ef405a0027, 0x1490efc0150047, 0x17f24efc01b0027, 0x33a1cefc0600026, 0x39458efc0a60026, 0x409ecefc0450027, 0x12e4f0402a0047, 0x1fa28f040310026, 0x2d45cf040600026, 0x17c8f0c0280047, 0x1f304f0c0280026, 0x1ff0cf0c0240026, 0x24214f0c0310026, 0x537bcf0c0700026, 0x1cacf140240048, 0xa98f1c00f0047]
private def p62 : Array ℕ := #[0x1588f1c0160047, 0xb7f4f1c0180026, 0x1c6a8f1c01f0027, 0x23ef8f1c09f0026, 0x160cf240220047, 0x3f10f240160048, 0xff04f240130026, 0x1e9a0f240700026, 0x55a18f2405b0026, 0xd44f2c0460047, 0x194cf2c0360047, 0x23cb8f2c0390026, 0x6b618f2c0640026, 0x1a5cf340330047, 0x18d24f3401f0026, 0x1a994f3402d0026, 0x277c0f340520026, 0x3021cf340640026, 0x41904f340460027, 0x170cf3c0250047, 0x29ccf3c01e0047, 0x3613cf3c0780026, 0x15ac4f440160026, 0x2a974f4404b0026, 0x3c05cf4404f0027, 0x57e9cf440610026, 0x106cf4c0130048, 0x1ad0f4c0100047, 0x34cf0f4c0540026, 0x3a72cf4c0390027, 0x3b794f4c0640026, 0x3e234f540570026]
private def p63 : Array ℕ := #[0x2268f5c01f0048, 0x47778f5c0880026, 0x56930f5c0730026, 0x1428f640330047, 0x16e4f6400a0069, 0x21408f640250026, 0x24ce8f640640026, 0x28ce4f640370026, 0x32230f640460027, 0xd4f6c01f0088, 0x31fcf6c01b0047, 0x22f6cf6c0400026, 0x4e20cf6c0730026, 0x3a7cf7401b0047, 0x12fecf740180026, 0x3293cf740570027, 0x5fb1cf740700027, 0xa54cf7c0100026, 0x28cccf7c0360026, 0x2cb24f7c0340026, 0x3c484f7c0700026, 0x4d3c4f7c0610026, 0x1932c4f7c00c0027, 0x1408f840310047, 0x1f84f840240048, 0xbb60f840280026, 0x2bab4f840610026, 0x2ccc0f840570026, 0x41da0f840060049, 0x18b350f840130027, 0x236de0f8400c0027, 0x11a80f8c0250026]
private def p64 : Array ℕ := #[0x3d3c4f8c0730026, 0x5e5b0f8c0780026, 0x4cd8f9400c0027, 0x644d0f940640026, 0xc1d8f9c0100026, 0x1727cf9c0240026, 0x1a78fa40340048, 0x193d0fa40280026, 0x213c8fa40570026, 0x2c40fac01e0048, 0x6930fac0100026, 0x3c9ccfac05a0026, 0x3e1dcfac0b40026, 0x521c8fac0450027, 0x6a8ccfac06a0027, 0x1234fb400c0048, 0x153c4fb40180027, 0x1b74cfb40570026, 0x38c84fb409a0026, 0x40d08fb40450026, 0x428ecfb40610026, 0x1088fbc0180047, 0x7758fbc0180026, 0xb754fbc0070049, 0x409b8fbc0780026, 0xff4fc401b0047, 0xcca0fc40250026, 0x14ec8fc401b0026, 0x25d770fc400f0028, 0xca4fcc0180047, 0x461b4fcc0370027, 0x4e008fcc0610026]
private def p65 : Array ℕ := #[0x204cfd40360047, 0x2aecfd402a0047, 0x14f1cfd40160026, 0x1a0c0fd40340026, 0x3a014fd404f0027, 0xfdc00f0189, 0x168fdc0180088, 0x1ea0fdc0310047, 0x2274fdc0180047, 0xd318fdc02d0026, 0x1e1ccfdc0340027, 0x368d0fdc0700026, 0x1b50fe402a0047, 0xd540fe40160026, 0x29380fe40340026, 0x397d0fe408b0026, 0x42ac4fe405a0026, 0x194fec0150088, 0x1d78fec01b0048, 0x121c8fec01f0026, 0x3a8bcfec0520026, 0x3aec0fec0750026, 0xe1c4ff40160027, 0x1f078ff40310026, 0x2cc50ff40360026, 0x48c34ff408d0026, 0x64c18ff40700027, 0x18c5cffc0330026, 0x21370ffc0930026, 0x1500400c00c8, 0xd37d00401b0026, 0x163dd0040160027]
private def p66 : Array ℕ := #[0x1e1a50040400026, 0x1e23100402d0026, 0x24c500c01f0047, 0x199f900c0090049, 0x40c2500c05a0026, 0x16da50140330026, 0xc5501c00f0048, 0x167d01c0310047, 0x2acd01c0280047, 0x1184d01c0150027, 0x1a8ad01c01e0026, 0x1fdfd01c0250027, 0x2e17d01c0360026, 0x21a10240100048, 0x2f86d0240730026, 0x3bdd902404f0026, 0xe8a902c02a0026, 0x15bd502c0070049, 0x28b0502c04b0027, 0x3bdd102c0720026, 0x5bd2502c0520026, 0xe86fd02c0100027, 0xd0340150109, 0x11103400c0067, 0x2dc103401f0048, 0x3a2d0340240047, 0x17ce903401b0026, 0x2ea250340460026, 0x4a86503407e0026, 0x2b103c0090089, 0xb1d03c0180047, 0x25c103c0250047]
private def p67 : Array ℕ := #[0x3494503c0930026, 0x4942103c0880026, 0x5489903c0630027, 0x110440150109, 0x13d04401b0089, 0x16504400c0088, 0x40d0440100088, 0xc2d04401f0047, 0x16050440180047, 0x1d3d0440100047, 0x2ce10440250047, 0x3bd504401f0048, 0x221610440630026, 0xa904c0160088, 0x8dd04c0240047, 0xbd5504c01e0026, 0x236ad04c0540026, 0x3a14104c0cd0026, 0x4647d04c04b0027, 0x6766904c0720026, 0x1917b504c0100027, 0x105400a0189, 0x26e90540280047, 0x8c1505400f0026, 0x22b290540570026, 0x9905c0130088, 0xc71d05c00f0027, 0x1e601105c0100027, 0x132906402a0047, 0x253050640880026, 0x2590906405b0026, 0x1d9f8906400a0028]
private def p68 : Array ℕ := #[0x117d06c0220047, 0x1c6d06c0280048, 0x1286506c0150027, 0x1eba106c0310026, 0x1fdad06c08d0026, 0x30bd506c0360026, 0x51dc106c07e0026, 0x2090740150088, 0x1a8550740400027, 0x142907c01b0047, 0x263507c0160048, 0x286507c0130047, 0x134e907c01e0026, 0x152fd07c0220026, 0x3b66507c05a0026, 0x43d7907c0720026, 0x100610840150026, 0x4739508404c0027, 0xb908c01b0088, 0x1f108c0180088, 0xbe508c02d0047, 0xa84d08c0160026, 0x1028908c0370026, 0x15cc508c01e0027, 0x1f77508c0220026, 0x2197108c0240026, 0x3b65508c05b0027, 0x3c51908c0460026, 0x435109401f0047, 0xa8109c0100047, 0x1ce509c0180047, 0x106d909c01b0026]
private def p69 : Array ℕ := #[0x2682109c04f0026, 0x44b9109c0810026, 0x14d1a509c0090028, 0x7d8d0a40130026, 0x17d7d0a401b0026, 0x405750a40450026, 0x485810a405a0026, 0x7650ac01b0047, 0xed10ac0130047, 0x27a10b402d0047, 0x252b50b40460026, 0x402590b40750026, 0xbb50bc0240047, 0x19c50bc0090069, 0x38b7d0bc04b0026, 0x3cb790bc04f0026, 0x439f10bc0600026, 0x3790c40130088, 0x18790c400f0047, 0x1cb910c402d0027, 0x1fd550c40340026, 0x336250c404b0026, 0x12d0cc01e0088, 0x1ba090cc0250026, 0x2e0cd0cc04b0026, 0x3a7dd0cc0630026, 0x5fd0d0cc0730026, 0x12b90d40220047, 0x280d0d40240048, 0xb63d0d402a0026, 0x47ec10d40520026, 0x12b10dc02d0047]
private def p70 : Array ℕ := #[0x60e50dc00f0027, 0x1e7e90dc0870026, 0x4a7bd0dc0790026, 0x4f5f10dc07e0026, 0x6cb290dc0070028, 0xb8d0e40070048, 0x21e50e40160047, 0x355bd0e406a0026, 0x18a50ec0220047, 0xacd90ec0160026, 0x254850ec02a0026, 0x360a50ec05a0026, 0x10f40100189, 0x15550f402a0048, 0x22390f40330047, 0x112890f400c0048, 0xb750fc0150047, 0x120b90fc0340026, 0xd111040150047, 0x61ab110405b0026, 0x1b6910c01b0047, 0xbd2110c0130026, 0x1c31510c02d0026, 0x2f5e110c0ea0026, 0x3608510c0360027, 0x43ab910c0790026, 0x10491140150048, 0x4097911406a0026, 0x66911c00a0089, 0x127111c0090048, 0x1bbd11c0330047, 0x2392511c02a0026]
private def p71 : Array ℕ := #[0x7add1240130026, 0x352351240400026, 0x37cdd1240640026, 0xd7512c0090048, 0x151d12c0150047, 0x2fd512c0240047, 0x1524d12c0180026, 0x4a0dd12c04f0027, 0x4fcbd12c0750026, 0x5604512c0630027, 0xb3d1340130048, 0x12591340100047, 0x4d1811340790026, 0x6044d1340600026, 0x1fe8113c0400026, 0x12491440160048, 0x2277d1440370026, 0x24b091440570026, 0x312191440630026, 0x3604d1440700026, 0x57c9d1440720026, 0x1f6114c0280048, 0x299d14c0250047, 0x1d22514c0810026, 0x2bcc114c0400026, 0x39b5514c0520026, 0x5eee114c00c0027, 0x92311540100026, 0xe0651540250026, 0x3e3411540540026, 0x23b115c0130048, 0xaf2515c01f0026]
private def p72 : Array ℕ := #[0xd21d1640240026, 0x13cc11640390026, 0x5f55916406a0027, 0xe58ed16400c0027, 0x129bf116400f0027, 0x666d16c0180047, 0xd70116c0220026, 0x2275516c0330026, 0x9591740220047, 0x163d1740160047, 0x244d517405b0026, 0x570f117406a0026, 0xa75d17c00f0027, 0x39bcd17c0360026, 0x75911840100026, 0x28ac51840c90026, 0x37c7d18404b0026, 0x43be518405a0026, 0xfd118c0160047, 0x1c5b518c0340026, 0x3502918c06a0026, 0x3bc7118c0750026, 0x9194006018a, 0x11f91940370047, 0xf5791940160026, 0x149b11940460026, 0x191e11940310026, 0x1e0151940360026, 0x119c00c020a, 0x91e919c0160026, 0x1a8d119c02a0026, 0x2755919c08b0026]
private def p73 : Array ℕ := #[0x40e6919c0640026, 0x32c211a40390026, 0x624ad1a406a0027, 0x1791ac01e0067, 0xac51ac0250047, 0x267111ac0be0026, 0x1271d1b40150026, 0x211b91b405a0026, 0x24f51bc02a0047, 0x30491bc0280047, 0x3dfcd1bc05b0026, 0x4dc751bc08b0026, 0xd51c40160088, 0x113d1c40100048, 0x17e11c40340047, 0xeeb91c401e0026, 0x2ca811c40540026, 0x30c211c404b0026, 0x583c51c40840026, 0x10bd1cc00a0047, 0x32411cc0220048, 0xca991cc00f0027, 0x111b11cc01f0026, 0x24a811cc0460026, 0x351791cc0370026, 0x3fc2d1cc0870026, 0x7e11d40130047, 0x11c991d40180026, 0x291911d40330026, 0x4ce251d40520027, 0xcc51dc0180047, 0x28711dc02d0047]
private def p74 : Array ℕ := #[0xd1a51dc00f0027, 0x28a6d1dc0520026, 0x36f051dc0370026, 0x41fa91dc0870026, 0x2051e400c0088, 0x168d1ec02a0047, 0x1a291ec0100047, 0x161691ec04b0026, 0x1b30d1ec0250026, 0x215e11ec0370026, 0x1b711f40330047, 0x391611f404c0026, 0x19b11fc01b0047, 0x1a6cd1fc02d0026, 0x47bf51fc07e0026, 0xd9b12040060039, 0x11920c0180089, 0x8c120c00f0047, 0x16a0920c0250026, 0x2116120c0750026, 0x226b520c02d0026, 0x2fbfd20c04c0026, 0x5bbd120c0790026, 0x6a66d20c00a0027, 0x69214007010a, 0x852140150088, 0x1fb12140100047, 0x11fa12140420026, 0x1d41921401f0027, 0x33d092140730026, 0xfcd21c01b0047, 0x2514d21c0390027]
private def p75 : Array ℕ := #[0x534ad21c07e0026, 0x1122400f0109, 0x13e0922400a0037, 0x1fbf522409d0026, 0x6b48d22405a0027, 0x1aad22c0250047, 0x1a69d22c0750026, 0x4546522c04f0026, 0x61d9522c0730027, 0x21d2340100068, 0x79d23400c0089, 0x386bd2340570026, 0x3d11d23405a0026, 0x25f6523c05a0026, 0x3e66923c0570027, 0x4f49123c0870026, 0xa2d2440150047, 0xbe524400f0047, 0x17d92440280047, 0x1df6524406a0026, 0x4ec552440540027, 0x225124c0160047, 0x513d24c0130026, 0xce5d24c0090048, 0x171fd24c0250026, 0x17d7125401f0026, 0x309ed25408d0026, 0x3d07125404c0026, 0x164525c0240047, 0x1e5125c0130047, 0x1c9f925c02a0026, 0x31f3925c0420026]
private def p76 : Array ℕ := #[0x232d26c0280047, 0x25e1d26c0360026, 0x5541526c0700027, 0x55f0526c0870026, 0x1b48d2740870026, 0x299252740310026, 0x3fced2740420026, 0x1f4927c0340048, 0xc8d127c0150026, 0x37c9d27c04c0027, 0x4a51927c0700026, 0xa12840150088, 0x9ed2840160047, 0xd3528400c0047, 0x3bb12840090048, 0x18a6128401e0026, 0x2b4128c01e0047, 0xb48528c01f0026, 0x34a3d28c0390027, 0x410c128c04c0026, 0x10f92940400047, 0xa64529400c0027, 0x131b92940280026, 0x234652940340026, 0x9d529c0340047, 0xf47129c01e0026, 0x8b52a40060069, 0xddd2a400c0047, 0x56e92a401e0047, 0x1eff92a40450026, 0x2fead2a404f0027, 0x3fb552a40840026]
private def p77 : Array ℕ := #[0x3352ac0100089, 0x5b9012ac06a0026, 0x712b40160088, 0x90d12b40150026, 0x17b6d2b40540026, 0x2ae392b40780026, 0x525dd2b407e0027, 0x2d2bc00f0109, 0x9b52bc0180047, 0x95b52bc0130026, 0x25ee52bc0780026, 0x5bb212bc0810026, 0x11ef12c40390026, 0x19ba12c402a0026, 0x33b412c40570026, 0x812cc0130088, 0x1b4352cc0220026, 0x3cb992cc05b0026, 0x425d52cc0720027, 0x10b92d40180047, 0x250952d404c0026, 0x2a3b52d40540026, 0x3d07d2d40610026, 0x55d852d40880026, 0x59e992d40640027, 0x18e52dc0220047, 0x35412dc0240048, 0x1a5ed2dc0150027, 0x489d92dc0720026, 0x57f492dc0520026, 0xf2d2e40130047, 0x150952e401f0026]
private def p78 : Array ℕ := #[0x19ec92e40280027, 0x289652e40390026, 0x325cd2e40b80026, 0xfd2ec0130088, 0x10a12ec0220047, 0x9d2d2ec0100049, 0x409452ec05b0026, 0x5199d2ec0570027, 0x97d2f40240047, 0x1c152f401e0047, 0x1a8912f405a0026, 0x4b3dd2f404b0027, 0x1add252f40100027, 0x85d2fc0220047, 0x10912fc02a0047, 0x1bf812fc0280026, 0x207b12fc05b0026, 0x316652fc0340027, 0x57ae52fc0810026, 0x1393040090068, 0xd4130400a0048, 0x2a2130401e0047, 0xc1b93040130026, 0x134053040250026, 0x1d06d3040460027, 0x375853040360027, 0x4504530405b0026, 0x907930c0180026, 0xc69d30c0160026, 0x1eacd30c0250026, 0x2b3e530c0540026, 0x4e35930c0780026]
private def p79 : Array ℕ := #[0x125bd31405b0026, 0x35e7d31404b0026, 0x4db593140570026, 0x14b531c00f0047, 0xd06531c01e0026, 0x184dd31c02d0027, 0x4c90931c09a0026, 0x588fd31c0730026, 0x1e13240100088, 0xd9132400a0047, 0x106932401f0047, 0x2b0853240370026, 0x33ae13240870026, 0x1e9932c01f0047, 0x1892d32c0150027, 0x28c2932c0310026, 0x333bd32c08b0026, 0x375e932c0450026, 0xc853340100048, 0x10d13340150047, 0x1a3133401e0048, 0x1394d33401b0027, 0x2de6533404f0027, 0x10133c0160089, 0x105133c0280047, 0x199d33c01f0047, 0x1201d33c01e0027, 0x1bbf933c0240026, 0x35e5533c0540027, 0x934400f0109, 0xa534400700c9, 0xd13440150088]
private def p80 : Array ℕ := #[0x112534400c0047, 0x134c00a0189, 0xfb534c00400ca, 0xa58d34c00f0026, 0x2901934c0570026, 0xf2a13540180026, 0x1890535405a0026, 0x3006535402d0026, 0x310093540600026, 0x448d935408e0026, 0xe57935c0330026, 0x16b8935c01f0026, 0x2607535c02d0027, 0x4cfe535c0790026, 0x36c13640250048, 0xde553640450026, 0x4bee93640520027, 0xaa936c01f0047, 0x194536c0370047, 0x88fd36c0150027, 0x1c8e936c0520026, 0xdd3740150088, 0x101937401b0048, 0x122137400c0047, 0x20813740250047, 0x28793740240047, 0x11e413740180026, 0x48c893740630027, 0x534f93740840026, 0xe6d37c0180047, 0x48f137c0150048, 0x1655137c0630026]
private def p81 : Array ℕ := #[0x1fbb537c02a0027, 0x24fed37c0340026, 0x32e8137c0330026, 0x42a0938404c0026, 0x45dfd3840540026, 0xb138c01f0088, 0x299938c01b0047, 0x1f37138c0330026, 0x440f938c0700027, 0x5733938c0610027, 0xb0d3940160048, 0x1e313940240048, 0x48d93940180047, 0xb37d3940280026, 0x119c139401f0026, 0x301053940400026, 0x546e539405a0027, 0x21effd39400c0027, 0xca939c0100047, 0x3a9939c01b0048, 0x28fc939c0400027, 0x3ba6139c0610026, 0x6f113a40060049, 0xf3693a401f0026, 0x1d8013a40640026, 0x288a53a402d0026, 0x30fb93a40310027, 0x49dd93a40780026, 0x570653a40810026, 0x1b5d3ac0220047, 0x25353ac0310047, 0x10a593ac02a0026]
private def p82 : Array ℕ := #[0x15bfd3ac0280026, 0x448813ac0720026, 0x49cb93ac0420026, 0x511993ac0610026, 0x893b40250088, 0x8bd3b401b0047, 0x2782d3b40630026, 0x3a4f53b40a90026, 0x9b93bc0100047, 0x132353bc0130027, 0x3e6013bc09c0026, 0x13c400c0189, 0xfc93c40360047, 0x18ed3c40130047, 0x1c5d3c402d0047, 0x33553c40070049, 0xf353cc0370047, 0x1f9d3cc0240047, 0xcfb53cc0160026, 0x555fd3cc05b0027, 0xf53d40150089, 0x7a5d3d400f0026, 0x1e4f13d40570026, 0x488553d40720026, 0x8953dc0160047, 0x16413dc01b0047, 0x18fd3dc02a0047, 0x2a2d3dc0160048, 0x73393dc0240026, 0x20c493dc02a0026, 0x41da93dc0570026, 0x12b53e400a0068]
private def p83 : Array ℕ := #[0x23093e40180047, 0x28f813e40460026, 0x363c53e40630026, 0x3ba193e40700026, 0x7193ec0070089, 0x40f613ec0330027, 0xfd3f40150088, 0x5dcd3f40090037, 0xbced3fc0180026, 0x388c93fc0540026, 0x41d893fc0610026, 0x1dc14040280047, 0x4f854040090027, 0x148594040180027, 0x405214040610026, 0xc3940c0150047, 0x2adf940c04f0027, 0x3083540c0570026, 0xdda54140180026, 0x4081d4140840026, 0xf7141c0150047, 0x824941c00f0026, 0x16ce541c0280026, 0x15bd42401b0047, 0x165c142402d0026, 0x1cc054240220027, 0x3cb5942407e0026, 0x1431d42c0160026, 0x2881d42c0600026, 0x339d942c06a0026, 0x12a143401e0047, 0x1fed14340340026]
private def p84 : Array ℕ := #[0x372b14340610026, 0x1a543c00f0068, 0x299143c02a0047, 0xd44400a00c8, 0x1f9d54440280026, 0x239d14440400026, 0x3511d4440390026, 0x5c0294440700026, 0x19d6144c0370026, 0x20e9544c0420026, 0x298f144c0400026, 0x3b9b144c0780026, 0x582e144c0750026, 0x14254540160047, 0x18f214540390026, 0x406c54540b40026, 0x46945c00f0089, 0xf2b145c0180027, 0x139c945c0570026, 0x465e545c09c0026, 0x3a4454640610026, 0x153946c01b0047, 0x16c946c0360047, 0x15d4546c02d0026, 0x5ff4946c0630026, 0x6980546c0700026, 0x14740090189, 0x1a2b14740220026, 0x210114740280026, 0x2b7694740570026, 0x67fed4740720026, 0x1dd547c0220047]
private def p85 : Array ℕ := #[0x9d4147c0160048, 0xe0e3147c00f0027, 0x150d48401b0048, 0x34ed4840240047, 0xc7e148400f0026, 0xcefd48401f0026, 0x1ac7948402a0026, 0x29d194840520026, 0x47e594840460027, 0x1b99148c0250026, 0x2f97d48c0370027, 0x101c949401e0027, 0x1f2694940720026, 0x123949c0130047, 0x1326d49c0220026, 0x2639549c0330026, 0x7cd4a40100047, 0xee94a40240047, 0xb1554a40150026, 0x1c0094a40310026, 0x21d014a40610026, 0x3b9594a40540026, 0x7c54ac0130047, 0x56854ac00c0049, 0x1dcfd4ac02a0026, 0x21f294ac0730026, 0xed94b401e0047, 0x1eb54b40340047, 0x3f314b40220047, 0x9d094b40180027, 0x151814b401e0026, 0x3f2294b40540026]
private def p86 : Array ℕ := #[0x60aa54b406a0026, 0x127214bc0220026, 0x1ceb54bc0420026, 0x3a3ed4bc0b80026, 0x54c40100109, 0x16714c401e0047, 0x19054c401f0047, 0x263f94c40790026, 0x34e954c40460026, 0x3f9354c40640026, 0x409114c40810026, 0x14cc006030b, 0x1154cc01f0088, 0xcfcd4cc0150026, 0x39ba94cc04c0027, 0x4ce754cc0700026, 0x1a354d402a0047, 0xaf8b54d400c0027, 0x1f194dc0060049, 0x79554dc0150026, 0x2c0d94dc0370026, 0x607354dc0600027, 0x1ce2394dc0100027, 0x3ce6d4e409f0026, 0x5a1754e40600027, 0x1afab14e40100027, 0x1e7d4ec0330047, 0x119814ec0150027, 0x173bd4ec0240026, 0x230694ec0390026, 0x1537f94ec0090028, 0x196b54f401b0027]
private def p87 : Array ℕ := #[0x431e54f407e0026, 0xe914fc0370047, 0x1cc94fc0360047, 0x30154fc01f0047, 0x304894fc0390027, 0x51c794fc05b0027, 0x54af54fc05a0026, 0xdd5040130089, 0x1695040100088, 0x236e15040780026, 0x4725d5040640026, 0x55a655040810026, 0x1b550c0130088, 0xb3950c0160047, 0x1cb950c0220047, 0x30e5150c04b0027, 0x3a4b550c0600027, 0x2b8f951404b0027, 0x512895140720026, 0xf8d815140100027, 0x75551c0070069, 0x2b6d51c01b0047, 0x309151c0280047, 0x2096551c0330026, 0x263a151c04b0026, 0x40e3151c0720026, 0x5b08d51c0610027, 0xe6952400c0047, 0x13bbd5240250026, 0x20e4952404b0026, 0x29c795240630026, 0x447095240730026]
private def p88 : Array ℕ := #[0xe06152c0160026, 0x1b8f152c04b0026, 0x264fd52c0240026, 0x38e2952c0610026, 0x12b953401f0047, 0x2724d5340570026, 0x3a51953408d0026, 0x5201553405a0026, 0x5da915340720026, 0x340d53c0240047, 0x10e4153c04b0026, 0x4715440060069, 0x11555440150047, 0x239d5440240047, 0x1a3855440250026, 0x3308d54406a0026, 0x445455440610026, 0x4a46d54404f0026, 0x95554c0150047, 0x239554c02a0047, 0xc3d154c0100026, 0x199a554c01e0026, 0xe3955404b0047, 0x31c415540dc0026, 0x4bb555540780026, 0x71555c01b0047, 0xe3155c0130047, 0x131d55c0450047, 0x1dc4d55c0330026, 0x1f395640130047, 0x180f156402d0026, 0x4ad0d5640700026]
private def p89 : Array ℕ := #[0x181556c01b0047, 0x5d5956c0130048, 0x252e956c02d0026, 0x2b8a156c0360026, 0x3731d56c0520026, 0x14d5740100088, 0x209557401b0047, 0x16ca55740400026, 0x2b17d5740220027, 0x305b55740750026, 0x346c95740420026, 0x4aacd5740520026, 0xd8557c0130047, 0xe35957c0220026, 0x1718957c0280027, 0x1c5c157c0330026, 0x1cbc557c0400026, 0x2f88d57c0810026, 0x2a95840150067, 0x1b2958401f0047, 0x1cded5840330026, 0x22ae55840400027, 0x3b15d5840640026, 0x1c3958c0330047, 0x24ddd58c0540026, 0x28a0558c0400026, 0x3387958c0640026, 0x3652958c0520026, 0x4231558c07e0026, 0x4631158c0460027, 0x5cebd58c0630027, 0x1159400a00c8]
private def p90 : Array ℕ := #[0x234d5940160047, 0x71815940150026, 0x125f95940160027, 0x1f88559404c0027, 0x4314559408e0026, 0x6e7cd5940090028, 0x2b6559c0240047, 0x1a8115a40280026, 0x30cb55a40420026, 0x31bf15a402a0027, 0xf87d5ac0450026, 0x5e7c55ac0730026, 0xb95b400f0067, 0x1df15b40250047, 0x20c155b40360026, 0x4783d5b404f0026, 0xd70915b400a0027, 0xc2d5bc0130047, 0x198a95bc0330026, 0x10d5c401e0088, 0x120d5c400c0047, 0x16e495c40180026, 0x18b815c40250026, 0x55bad5c40730026, 0x5ddd55c40640027, 0x1c6895cc05a0026, 0x4b67d5cc0600026, 0xd5d400c00c8, 0x12a55d401b0047, 0x86955d401b0026, 0x10da95d40130026, 0x3575d5d40390026]
private def p91 : Array ℕ := #[0x3fae15d40460026, 0x192d5dc0280047, 0x1a455dc01e0047, 0x106855dc0150026, 0x115d55dc0180027, 0x271195dc0700026, 0x3dbad5dc05a0026, 0x283a95e40340026, 0x1715ec00c0088, 0x10e95ec0180048, 0x500315ec0930027, 0x1c6ed5f40450026, 0x277915f40330026, 0x3c03d5f40420026, 0x3c6415f40730026, 0x4e7015f40810027, 0x9815fc0150047, 0xb1155fc01b0027, 0xe8f15fc0100026, 0x162d15fc0130027, 0x1658d5fc0250026, 0x48ba55fc0700026, 0x1816040150068, 0x28e160402a0047, 0x2fa0d6040570026, 0x66560c0220047, 0x187160c02d0047, 0x7eb560c00f0027, 0x18d6960c05b0026, 0x27e0960c0870026, 0xb4961401b0047, 0x169d6140130047]
private def p92 : Array ℕ := #[0x222ad6140450026, 0x2f6f16140330026, 0x3b7e961407e0026, 0x542c16140540026, 0x13320561400c0028, 0xa2961c0130047, 0x22c561c0220047, 0x4691161c0600027, 0x3562400f0109, 0xb0ed6240130026, 0xdb9562401b0026, 0x2508d6240450026, 0x19f562c0330048, 0x2c0162c02a0047, 0x2677d62c0450026, 0x3228562c04f0026, 0x3fa8962c0640026, 0x51b4962c0730026, 0x163400f020a, 0x11f563401b0047, 0xb7f96340160026, 0x1278963402d0026, 0x3d5516340460026, 0x4c5f16340700026, 0xdc8163c0130026, 0x2b97563c04c0026, 0x385fd63c0c70026, 0x1196440100088, 0x1b8164401b0047, 0x28d216440750026, 0x3f0996440520026, 0x186d64c01f0047]
private def p93 : Array ℕ := #[0x1061564c01b0026, 0x2c33d64c0450026, 0x3f09164c0810026, 0x10a67964c00f0027, 0x1156540100088, 0x19b596540460026, 0x310516540360026, 0x4cced6540810026, 0x133565c0150047, 0x435f565c04f0027, 0x4480165c05b0026, 0x15b166400c0047, 0x1db456640250026, 0x3080d6640450026, 0x3624966404f0026, 0x3b07d6640600026, 0x670516640730026, 0xd2166c02d0047, 0x2a24d66c0400026, 0x88256740150026, 0xf7b56740250026, 0x1309567401b0026, 0x117167c01b0047, 0x3b92567c0460026, 0x4377967c0630026, 0x26968400a0089, 0xd096840130047, 0x24016840220048, 0x430556840780026, 0x51af16840400027, 0x311968c0280048, 0xccf568c0390026]
private def p94 : Array ℕ := #[0x3dafd68c06a0027, 0x4487968c0400026, 0x4ba6d68c0720026, 0x9489968c00c0027, 0x1694009020a, 0xcf969400c0048, 0x17e96940160048, 0x1b06d6940240026, 0x403f96940630026, 0x46a3d6940700026, 0x12a169c0150047, 0x3a89d69c0450027, 0x6022d69c0750026, 0x145b96a402a0026, 0x38f6d6a404b0027, 0x1456956a40100027, 0x2a556ac02a0047, 0x324d6ac0240047, 0x163c56ac0180026, 0x19b016ac0340026, 0x322056ac0b10026, 0x222d6b40310047, 0x13fa56b40280026, 0x260656b402a0026, 0x343dd6bc0330027, 0x361f16bc0610026, 0x570096bc0600026, 0x14e96c40150047, 0x3773d6c40400027, 0x41b4d6c40450027, 0xb96cc0100089, 0x18f16cc01e0047]
private def p95 : Array ℕ := #[0x142496cc0180026, 0x1e1f96cc0280026, 0x56b0d6cc0880026, 0x5a1bd6cc0750026, 0x1af16d40160047, 0xe05d6d400a0049, 0x16dc00a0189, 0xbd696dc0160026, 0x205756dc0240026, 0x20c916dc04f0027, 0x309396dc0570026, 0x14dd6e40180048, 0x17996e401b0047, 0x1b7396e40360026, 0x1f3616e40220027, 0x2f0096e40a60026, 0x5bbe56e40720026, 0x645216ec0700026, 0x916f40130088, 0x1716f400900c9, 0xc996f401f0047, 0x24816f402d0047, 0x10c896f40310026, 0x1eb1d6f40220026, 0x1f7256f40250026, 0x269716f40370026, 0xb7316fc0330026, 0x1a7d16fc0310027, 0x4afd56fc0630026, 0x79d70401f0047, 0x1c99570401b0026, 0x45a7d7040870026]
private def p96 : Array ℕ := #[0x4d2cd7040450026, 0x7970c00a0067, 0xc8170c0420047, 0x1575d70c0360026, 0x16164d70c00f0027, 0x11657140340047, 0x357d7140160048, 0x1b07971401e0026, 0x49a6971405b0026, 0x5efa97140720026, 0x6386571406a0027, 0x129e172401f0027, 0x383717240420027, 0x48c217240790026, 0x49a597240520027, 0x1c52972c0330026, 0x1e33d72c0280027, 0x22fcd72c0310027, 0x2afc572c0520026, 0x34c2d72c0780026, 0x3e29172c0810026, 0xdd7340100067, 0x15a573401b0047, 0x1ca0d7340220027, 0x2425d7340390026, 0x2173c01000c8, 0x3617173c0520026, 0x36e0573c0460026, 0xf9174400a0068, 0x245974402d0047, 0xc52174401e0027, 0x12fc57440240026]
private def p97 : Array ℕ := #[0x2217d7440460026, 0xafc574c0130026, 0x1f6cd74c0730026, 0x21a5974c02d0026, 0x13b317540160026, 0x225cd75401f0026, 0x364a17540460026, 0x4614975408d0026, 0x175c00c0189, 0x160975c0250047, 0x218575c02d0047, 0x14c1d75c0240027, 0x2d89975c0370026, 0xad76400f0089, 0xc297640070048, 0x175576401e0047, 0xf6c57640180027, 0x1b1417640220026, 0x47d1d7640840027, 0x544b97640750026, 0xa16d76c02d0026, 0x10c1176c0280026, 0x38d8d76c0420026, 0x1008d7740100027, 0x13cb577401e0026, 0x2214d7740070048, 0x26f817740390026, 0x5b66977405b0027, 0xcf4d77c00c0026, 0xe15977c0130026, 0x2e13977c0840026, 0x37d1577c0570026]
private def p98 : Array ℕ := #[0x5222d77c07e0026, 0xc097840250047, 0x13b178401b0047, 0x1faf57840420026, 0x2af6d7840be0026, 0x8578c0240088, 0x205178c0150047, 0x15d179400f0048, 0x38bc17940810026, 0x436617940720026, 0x21979c0130068, 0x36d79c0100088, 0xa4d79c01f0047, 0x18bd79c0100047, 0x44b2179c0a60026, 0xae57a40180047, 0x178217a40420026, 0x3efc57a40750026, 0x21357ac01b0047, 0x459d57ac0610027, 0x55d997ac05a0027, 0x22997b40150047, 0x8b457b40100026, 0x161197b401f0026, 0x236617b40af0026, 0x16d7bc0130088, 0x1ddd7bc02a0048, 0x5a057bc0150026, 0xc4a97bc0160026, 0x370a57bc0390026, 0x26317c40220047, 0x99f97c400f0026]
private def p99 : Array ℕ := #[0x1af3d7c40280026, 0xd2d7cc00f0047, 0x19f97cc0250047, 0x30b917cc09a0026, 0x335ad7cc0460027, 0x1917d400c0068, 0x1cb9d7d405b0026, 0x642957d40720026, 0x3abbd7dc08e0026, 0x46ef97dc04f0027, 0x2d7e400600c9, 0x25e97e401f0048, 0x16f217e40220026, 0x29cc57e402d0026, 0x3e0c17e40520026, 0x14ed7ec0180047, 0x888d7ec0100026, 0xd1997ec0250026, 0x56ed97ec0790027, 0xc897f40130047, 0x299a97f40b80026, 0x2c9c97f40390026, 0x157fc01300c8, 0xb917fc0160047, 0x1bf97fc00f0048, 0x5eec17fc06a0026, 0xb8980400c0047, 0xb6298040180026, 0x629c98040780026, 0x2180c00f0109, 0x2044580c0330026, 0x24e1980c0520026]
private def p100 : Array ℕ := #[0x26c2d80c0400027, 0x3d51d80c04f0026, 0x4209580c0640026, 0x12c3981401b0026, 0x144498140280026, 0x319818140460026, 0x3da018140600026, 0x41a758140630026, 0x4441181c05a0026, 0x138982400f0047, 0x1a24982401f0026, 0x2209d8240520027, 0x2905582404b0026, 0x182c0090189, 0x3cd82c00f0089, 0x1cb4582c08e0026, 0x335d982c0570026, 0x1983400a00c9, 0xcfd83401f0047, 0x100e58340130026, 0x1c4218340640026, 0x2dedd8340730026, 0x842d83c0160026, 0x156b983c01b0026, 0x75e584c00a0027, 0x24b1d84c0600026, 0x3194984c08e0026, 0xe8185402a0047, 0x75d85c01e0047, 0x4060585c0700026, 0x49c6985c0790026, 0x1a47ad85c00a0028]
private def p101 : Array ℕ := #[0x12d018640220026, 0x199498640310026, 0x3ad118640370026, 0x40ae98640930026, 0x4bf6186408d0026, 0x692f58640700027, 0xb2186c01b0047, 0x164d86c0130047, 0x143f186c0180026, 0x8d8740100088, 0xdd587401b0047, 0x2ea58740160048, 0x124bd8740220027, 0x243d987402a0027, 0x2f5958740280027, 0x3f0998740640026, 0x523658740810026, 0x183dd87c0780026, 0x30ae187c0640026, 0x4878187c0540026, 0xe188400a0067, 0x40a18840220048, 0xf25d8840150027, 0x27dad8840360026, 0x328618840520026, 0x3d90588407e0026, 0x2603188c08b0026, 0x3590588c04f0026, 0x178d8940280047, 0x35a189401b0047, 0xf5958940150026, 0x343a98940570026]
private def p102 : Array ℕ := #[0x4439989404c0027, 0x4dcb98940540027, 0x506d58940640026, 0x132589c0160047, 0x192989c0370047, 0x1010989c0240026, 0x1cd9189c0460026, 0x2253989c0340026, 0x11018a40160047, 0x1b518a402d0047, 0x8d9d8a400f0027, 0x1458ac00f0088, 0x10ad18ac0160027, 0x24abd8ac0310026, 0x333298ac0420026, 0x58dd18ac07e0026, 0xad98b40180047, 0x19118b40330047, 0x103ad8b40220026, 0x21e698b40280027, 0x335518b40930026, 0x98bc00c0109, 0x213d8bc0330047, 0x60218bc01b0026, 0x2d7c58bc0460026, 0xac98c40390047, 0x7d158c400c0048, 0x318d18c404c0027, 0x5751d8c40730026, 0xfad8cc01f0048, 0x39c98cc0250048, 0x33bc98cc0af0026]
private def p103 : Array ℕ := #[0x44a7d8cc09c0026, 0x483558d40600026, 0x6b1258d40720027, 0xd98dc0220088, 0x24498dc0160047, 0x3fa098dc0750027, 0x1858e400a0088, 0x380998e40400026, 0x459298e40790026, 0x18ec00f0189, 0x16e198ec01e0027, 0x34f598ec0570026, 0x3f50d8ec0460026, 0x4ee6d8ec08d0026, 0x518898ec0720026, 0x12418f40150047, 0x1c198f401b0047, 0x118c18f40570026, 0x11fdd8f40160026, 0x29fc58f40720026, 0x3ae798f40610027, 0xef18fc0130048, 0x43718fc01f0048, 0xc3698fc02d0026, 0x175258fc0250026, 0x13d59040250047, 0xa5ed90400c0048, 0x1435990401b0026, 0x1f51590405b0026, 0x2dfb19040390026, 0xe65119040090028, 0x148ae590400f0027]
private def p104 : Array ℕ := #[0xa990c0150088, 0x1035590c0180026, 0x19fbd90c0220027, 0x4c78d90c04f0026, 0x5986190c0640026, 0xa799140240047, 0xdfc191401e0026, 0x1cebd9140340026, 0x31f9d9140610026, 0x3c80d9140600026, 0x4586d9140880026, 0x8ec991c0160026, 0xf50d91c04c0026, 0x1dfa991c0310026, 0x2ca4591c05a0026, 0x2032d92402d0026, 0x353819240b40026, 0x4b4c992409a0026, 0x128192c01e0047, 0x4a5d92c0150026, 0x4792592c0540026, 0xdfa193401b0026, 0x25b799340450026, 0x2a8d19340460026, 0x3030d9340630026, 0x4d8459340840026, 0xa5193c0150047, 0x1ab993c0160048, 0xa0b593c0090049, 0x359f993c0570026, 0x4ef3593c0700026, 0x2194400c0109]
private def p105 : Array ℕ := #[0x1899440180089, 0x1fad99440250026, 0x2585d9440a60026, 0x2d0ad94407e0026, 0x493d99440720026, 0x1994c0100109, 0x32594c0130068, 0xc4994c01b0047, 0x4be194c01f0048, 0xca3594c02d0026, 0x2030594c02a0027, 0x29f6d94c0460026, 0x1b19540150088, 0x4c1b995404c0026, 0x2195c009018a, 0x186995c0310047, 0x2dbd95c0250047, 0x1b29195c02a0026, 0x22ae195c0310026, 0x237c595c0280026, 0x125d96401f0047, 0x1815196401f0026, 0x218419640330026, 0x21f5d9640400026, 0x519b59640790026, 0xd96c00c0109, 0xfd96c0180088, 0x1f7596c00f0048, 0xada596c0360026, 0x234a996c0070028, 0x2583596c0310026, 0x4ed6196c0630026]
private def p106 : Array ℕ := #[0x25d9740150089, 0xa1997400c0047, 0x12d9597401e0026, 0x26fb19740340026, 0x16be597c01b0027, 0x4b61597c0610026, 0x18419840160048, 0x98399840220026, 0x134a198401f0026, 0x36d6198409d0026, 0x15d9d98c0220026, 0x22a2598c0610026, 0x40b6598c05b0026, 0x278199402a0047, 0x1748d9940280026, 0x25f2999401e0027, 0x397f99940d20026, 0x56d319940610026, 0x10999c0160088, 0x349999c00f0026, 0x82cd99c0100026, 0x37a7d99c0540026, 0x10799a40130047, 0x16d619a401f0026, 0x2ed499a40540026, 0xc2b99ac0180026, 0x274659ac0340026, 0x297f19ac0360027, 0x349ad9ac0520027, 0x41ef59ac0810026, 0x573019b405a0026, 0x9459bc0160047]
private def p107 : Array ℕ := #[0x1f259bc0310047, 0x332199bc04c0026, 0x1419c40180088, 0xb6d9c401b0047, 0x15bc19c40240026, 0x1df019c402a0027, 0x270799c40460026, 0x1de8bd9c40100028, 0x9c19cc0250047, 0x142919cc0370026, 0xfbd9d40250047, 0x17f19d402d0047, 0xed399d40240027, 0x2ad1d9d40360026, 0x382f19d40be0026, 0x11e59dc02a0047, 0x97e19dc0160026, 0x3c859e400f0048, 0x42899e40150026, 0xe19ec0150088, 0x16359ec0340047, 0xa1a99ec0130027, 0x10299f40240047, 0x185d9f40390047, 0x2d259f40130047, 0x34419f400c0026, 0x409599f40540026, 0x4ecd99f40570026, 0x4ff719f408b0026, 0x1499fc00a0088, 0xf959fc00f0048, 0x202559fc0280026]
private def p108 : Array ℕ := #[0x302459fc0720026, 0x2f405a040420027, 0x3ecd9a040460027, 0x4aefda040730026, 0x2a2151a0400c0028, 0x12cda0c01e0047, 0x1ed5a0c00a0026, 0xb539a0c0130026, 0x21e29a0c0330026, 0x2dea9a0c0780026, 0x32cdda0c0420027, 0x4d76da0c0880026, 0x14a7da1401f0026, 0x18245a1401b0026, 0x19eb5a140360026, 0x30f61a140370026, 0x3c221a1409d0026, 0xa89a1c0150048, 0x1bb9a1c0360047, 0x2cfda1c00c0048, 0xd5f1a240150026, 0x18541a240250026, 0x22cd5a2409a0026, 0x961a2c0180047, 0x189da2c00a0048, 0x2e19a2c0180048, 0x35e81a2c0460027, 0x39aa9a2c0c30026, 0x35a34007010a, 0x99a340100088, 0x1eada340330048, 0x2d765a340450026]
private def p109 : Array ℕ := #[0x3f9c9a340840026, 0x4b3b9a340640026, 0x52691a3406a0026, 0x65f61a3405b0026, 0x1581a3c02a0047, 0x12ccda3c0450026, 0x19a440100109, 0x3509a440220048, 0xd775a4401f0026, 0x185e9a440310026, 0x3a121a440460026, 0x40909a4405a0027, 0x1265a4c0240047, 0x1431a4c0150047, 0x2445a4c01e0047, 0x821da4c0180026, 0x20921a4c0340026, 0x15a5401000c8, 0x2a9a540130068, 0x14925a540310026, 0x1b3c9a5402a0027, 0x2f4cda540370026, 0xf49a5c01e0047, 0x1f9da5c0340047, 0x373a5a5c0750026, 0x3b1fda5c0540026, 0x20da640070089, 0x29a9a640180048, 0x368da6400c0026, 0xc2da6c0180047, 0x1155a6c0130047, 0x1a461a6c0420026]
private def p110 : Array ℕ := #[0x1ac95a6c02a0027, 0x22ebda6c0460026, 0x5e69a740160026, 0xf4cda7401b0026, 0x54db1a740840026, 0x3b039a7c04c0026, 0xd5a840180088, 0x13f9a840220047, 0x4d925a8405b0026, 0x51e0da840720027, 0x24e5a8c0310047, 0x9e4da8c0130026, 0x2122da8c0450026, 0x3f36da8c0520027, 0x441a1a8c0840026, 0x5e259a8c0640026, 0x1dda940160068, 0xbb5a940220047, 0x1731a9402a0047, 0x1e4da940280047, 0x2d791a9405b0026, 0x64179a940540027, 0x17385a9c01f0026, 0x2d06da9c0640026, 0x1951aa40310047, 0x2185aa402a0048, 0x2f365aa40610026, 0x389c9aa40570026, 0x516d1aa405b0026, 0x8e1aac0160047, 0xdcdaac0100047, 0x1a61aac0240047]
private def p111 : Array ℕ := #[0x4df1aac0150047, 0x11709aac0280026, 0x25be1aac0220026, 0x2c199aac0330027, 0x3bd29aac0610026, 0x11bedab40130027, 0x46c21ab40630026, 0x6362dab400a0027, 0xb371abc0100026, 0x156f5abc0240026, 0x38065abc0700026, 0x125b5ac40180026, 0x1ec39ac40400026, 0x3f795ac407e0026, 0x16f9acc01f0047, 0xcdc9acc00a0048, 0xde09acc0160027, 0x3e6fdacc0460026, 0x456b5acc05a0027, 0x19dad400a0068, 0x37a5ad401e0047, 0x10561ad400f0026, 0x26249ad402d0026, 0x36af9ad40520026, 0x3b329ad40bb0026, 0x56e5adc0100026, 0x3ac05adc0730026, 0x8a9ae40100047, 0x2c87dae404b0026, 0x19aec0090109, 0x31361aec0460026, 0x5970daec0730026]
private def p112 : Array ℕ := #[0xdadaf401e0047, 0x1c49af40340047, 0x316a1af40750026, 0x34e69af40540026, 0x51d9daf40780026, 0x175afc00f0088, 0x1525afc0090048, 0x1de5afc01b0048, 0x147f1afc0240026, 0x1b0400a0189, 0x2611b0400c0048, 0x2014db0408e0026, 0x39689b040570026, 0x6c9e9b040700026, 0xc159b0c0150026, 0xe201b0c00f0026, 0x332f9b0c0bb0026, 0x46bc9b0c09f0026, 0x65fdb140160026, 0x116a1b140240026, 0x1569db140310026, 0x5b1c009018a, 0x1f69b1c01f0047, 0x3f73db1c04f0026, 0x45d81b1c09d0026, 0x16a1b2401e0047, 0x2da85b240450026, 0x32391b2404f0026, 0x3b3f1b2406a0026, 0x3dd81b240b10026, 0x4565db2409c0026, 0x27a9b2c0180047]
private def p113 : Array ℕ := #[0x1835db2c0360026, 0x382b1b2c09d0026, 0x44815b3409a0026, 0x472bdb340520027, 0x135b3c0150067, 0x1689b3c01b0048, 0x1961b3c00c0047, 0x2d81b3c0250047, 0x38a9b3c0240047, 0x3e3f9b3c04b0026, 0x65e59b3c0630027, 0xb05b440280047, 0x1c99b4401e0047, 0x72edb440150026, 0x4a011b440880027, 0x15d81b4c0340026, 0x178d9b4c0250026, 0x51d45b4c06a0027, 0xc50a1b4c00c0027, 0x1f1c1b540390026, 0x22ba5b5402a0026, 0x24815b540360026, 0x35efdb540700026, 0x1d3e31b5400f0027, 0x22b1d1b540100027, 0x2eb91b5c0600026, 0x332a9b5c05a0026, 0x45481b5c0720027, 0x1eea5b6402a0026, 0x105b6c0100067, 0x7db5b6c01b0026, 0x21d55b6c0220027]
private def p114 : Array ℕ := #[0x2ab85b6c0390026, 0x41619b6c0930026, 0x42221b6c05a0027, 0xb2b9b740130026, 0xdcd5b7401f0026, 0x1eb89b740880026, 0x39619b740400027, 0x1a1db7c0240047, 0xab95b7c0160026, 0x407d1b7c0090027, 0x19b15b8402d0026, 0xe5b8c0180067, 0x1be0db8c0460026, 0x5808db8c0720027, 0x3f265b9408e0026, 0xd5b9c0130088, 0x11619b9c00f0027, 0x1ebedb9c01f0026, 0x25e39b9c0280027, 0x3eb41b9c08d0026, 0x2e81ba401e0047, 0x1535a1ba400a0028, 0x1bac00c0189, 0x1619bac0360047, 0x22e5bac0130047, 0x47ddbac0070049, 0xe549bac0160026, 0x11d25bac0340026, 0x17761bac0310026, 0x3dcf9bac08b0026, 0x15bb40090109, 0xbdbb401f0088]
private def p115 : Array ℕ := #[0x1f265bb40400026, 0x73211bb405a0027, 0x7d1bbc01b0047, 0xc31bbc00c0047, 0x3049bbc01f0048, 0x1ab45bbc0460026, 0x235a1bbc0630026, 0x39e91bbc0730026, 0xadbc400c0067, 0xf265bc401b0026, 0x25cf9bc40330026, 0x32b25bc40930026, 0x3c78dbc40880026, 0x49415bc40730026, 0x4b229bc40810027, 0x54059bc40840026, 0x2f3e1bcc0570027, 0x3c069bcc0870026, 0x9dbd40240088, 0x99bdbd40100026, 0x7b1bdc0100047, 0x20791bdc0450026, 0x315b9bdc09c0026, 0x8dbe400f0067, 0xc95be40150047, 0x16e5be40250047, 0x13f61be401f0026, 0x3aafdbe40840026, 0xa4705be400a0027, 0x85bec0160088, 0x14c1bec01e0047, 0x2385bec0220047]
private def p116 : Array ℕ := #[0x95d1bec01e0026, 0x32afdbec0780026, 0x56101bec0840026, 0x2a1b1bf402d0026, 0x41b09bf40400027, 0x75bfc01b0088, 0x130dbfc0130047, 0x14061bfc0220026, 0x25cc1bfc05b0027, 0x39591bfc0810026, 0x4802dbfc0750026, 0x15c1c040370047, 0x18f19c040460026, 0x1d629c0c02a0026, 0x1ee39c0c0360026, 0x17e1c140330047, 0xaafdc1401f0026, 0x21131c140240027, 0x27641c140250026, 0x38025c1407e0026, 0x3b649c140460027, 0x1149c1c0180047, 0xad25c1c0250026, 0x10761c1c02d0026, 0x41569c1c0750026, 0x15a1c240340047, 0x28741c240540026, 0x4929dc240780026, 0x4dc71c240790027, 0x1474dc2c0280026, 0x15585c2c01e0026, 0x16b65c2c0240026]
private def p117 : Array ℕ := #[0x2c249c2c0340026, 0x1c3400a020a, 0x1591c340160047, 0x206adc3402a0026, 0x2fd51c3404c0026, 0x54705c3406a0026, 0x1fb29c3c0220026, 0x35c71c3c0790026, 0x3b6adc3c04f0026, 0x49541c3c0520026, 0x59635c3c0640026, 0x171ddc440370026, 0x3554dc440780026, 0x4ee5dc440750026, 0x21559c4c04c0026, 0x39c5dc4c0d30026, 0x43fe1c4c0730026, 0xeab9c540160026, 0x5c6ddc540780026, 0x1b9c5c0180068, 0x2235c5c0100047, 0x16aa9c5c0420026, 0x238e9c5c0250026, 0x25545c5c0370026, 0x33fe1c5c0750026, 0xdc6401000c8, 0x69dc6401b0047, 0x1c7dc640220048, 0x11551c6402a0027, 0x1bce5c640330026, 0x1789c6c0180047, 0x246fdc6c0630026]
private def p118 : Array ℕ := #[0x33199c6c0730026, 0x1439c740220047, 0xc4ddc7402a0026, 0x32a75c740720026, 0x4e8b5c7405b0026, 0xc705c7c0240026, 0x232b1c7c0370026, 0x3bfb9c7c0540026, 0x2b189c840340026, 0x31c2dc840700026, 0x4f769c8408e0026, 0x122dc8c0160047, 0x9761c8c0100027, 0xcb55c8c0150026, 0x306d1c8c0400026, 0x386c1c9406a0026, 0xf11c9c0090048, 0x10c9c9c0240047, 0x3199c9c0150047, 0x1c6cdca402a0026, 0x486a1ca40730026, 0x23a8dcac0360026, 0x1be89cb40250027, 0x2f155cb406a0026, 0x875cbc00f0047, 0x1ff95cbc0750026, 0x41cfdcbc0790027, 0x1501cc400a0048, 0x46a11cc404f0026, 0xeedcd40360047, 0x1a721cd40240026, 0x451f1cd40700026]
private def p119 : Array ℕ := #[0x114d9cdc0250026, 0x151c9cdc0180026, 0x2c67dce40640026, 0x3f949ce408d0026, 0x59ba5ce40840026, 0x27729cec0330026, 0x2bf59cec0630026, 0x30185cec0370026, 0x9cf40150109, 0xcdcf400c0088, 0xe75dcf40130026, 0x11f25cf401b0026, 0x13131cf40460026, 0x3a9edcf40780026, 0x66dd1cf40730026, 0x14c9cfc01e0047, 0xdbd9cfc0180027, 0x29f05cfc0450026, 0x2b111cfc0610026, 0x1bddd0400a0048, 0x2a9edd040600026, 0x1d0c007020a, 0x1315d0c0390047, 0x1bd5d0c0280047, 0x121c9d0c0220026, 0x3db99d0c0570026, 0x27dd1400a0089, 0x28f9dd140400026, 0x38641d1404f0026, 0x270f5d1c0330026, 0x2eebdd1c0400027, 0x638edd1c0750027]
private def p120 : Array ℕ := #[0x9b1d240150047, 0x152dd240160047, 0xf44dd240340026, 0x3c62dd240af0026, 0x49b75d2409c0026, 0x1499d2c02a0047, 0x1bb5d2c0340047, 0xed29d2c01e0026, 0x28639d2c05b0026, 0x31699d2c04c0026, 0x34dd340150089, 0x2b89d340060049, 0xa9ddd340150026, 0x176c9d3400c0048, 0x19479d340700026, 0x27f15d3405a0026, 0x46bd1d3405b0026, 0x1ab69d3c01b0026, 0x229bdd3c0310026, 0x2c625d3c0570026, 0x41101d3c0870026, 0xe9c9d440280026, 0x1f87dd440340026, 0x3193dd440420026, 0x166fdd4c02a0026, 0x269a9d4c0570026, 0x43ee1d4c04c0026, 0x5c5e5d4c0720026, 0x1bdd5400600ca, 0x1b01d540240047, 0x18e41d5401b0026, 0x195fdd540330026]
private def p121 : Array ℕ := #[0x370add540370027, 0x19d5c01300c8, 0x9b7dd5c0150026, 0x38e2dd5c09f0026, 0xb1d640160088, 0x935d6400c0047, 0x2543dd640540026, 0x61b1dd640520027, 0x9d6c0100109, 0x135d6c0130089, 0x1459d6c0220048, 0x319a1d6c0780026, 0x47085d6c0790026, 0x4e2d1d6c0520027, 0x4f07dd6c05b0027, 0x55b21d6c0880026, 0x1d7400f0189, 0x15b59d740390026, 0x18809d7402d0026, 0x1d9add740310027, 0x245f5d740520026, 0x3e969d740570026, 0x10c05d7c0390026, 0x50aadd7c06a0027, 0x23e5d840280047, 0x5aa41d840610026, 0x13fdd8c01e0047, 0x23089d8c04f0026, 0x48389d8c0750026, 0xbfdd940240047, 0xde89d9400f0027, 0x21f2e5d940100027]
private def p122 : Array ℕ := #[0x10e1d9c00a0048, 0x16455d9c01b0026, 0x2bea9d9c04b0026, 0x313f9d9c0370027, 0x17eb5da406a0026, 0x21b1dda404c0026, 0x26951da404b0026, 0x3fe8dda40780026, 0x1295ddac02d0027, 0x14771dac01f0026, 0x213f9dac04b0026, 0x27a3ddac0600026, 0x11b1ddb40330026, 0x45a5ddb40520027, 0x4d8b1db40730026, 0x53ef5db404b0026, 0x18ddbc0130088, 0x15dc40130109, 0x1c71dc400f0048, 0x8391dc40150026, 0x11f6ddc40160026, 0x39079dcc0720026, 0x453b5dcc0570026, 0x2111dd402d0047, 0xab6ddd400f0027, 0x1f045dd40460026, 0x35f39dd40870026, 0x125e5ddc0180026, 0x1e921ddc0450026, 0x2a70dddc0330026, 0x353b5ddc07e0026, 0x5455dddc0810027]
private def p123 : Array ℕ := #[0x568e9ddc0720026, 0x13e1de40280047, 0x1c3e9de40280026, 0x31acdde409d0026, 0x43e49de40640026, 0x5a1dec01e0047, 0x292ddec0250048, 0x313a9dec0700026, 0x63fc5dec0750027, 0x1418b1dec00a0028, 0x1575df401f0047, 0x1aeddf40360047, 0x9ae5df401f0026, 0x1d3b5df40420026, 0x26415df40360026, 0x4394ddf40870026, 0x285dfc0130068, 0x12e85dfc01f0026, 0x268f9dfc08d0026, 0x144de040280048, 0xd3b5e040150027, 0x15f29e040310026, 0x1c56de040400026, 0x291f5e040250026, 0x1bede0c0360047, 0x23699e0c0420026, 0x2f115e0c0460026, 0x3454de0c05a0027, 0x19c9e1401f0047, 0x13e49e140220026, 0x168f1e140640026, 0x283ade140400026]
private def p124 : Array ℕ := #[0x2a8dde140240027, 0x3a46de140520026, 0x3fea9e140570027, 0x428c5e140810026, 0x50529e1408d0026, 0x51361e140870026, 0x3da89e1c0610026, 0x3e9c5e1c04b0026, 0x4aa59e1c0600026, 0x195e2400a0089, 0x9c9e240160047, 0x1abde240240047, 0x44499e240600026, 0x4ac81e2405a0026, 0x50519e2406a0026, 0x1c9e2c0100089, 0x2e08de2c02d0027, 0x33ac9e2c05a0026, 0x5d33de2c0790026, 0x21371e3402a0026, 0x36fcde340720026, 0x399e9e3406a0027, 0x4002de340400026, 0xfdde3c006008a, 0x22c5e3c01f0047, 0x19371e3c0390026, 0x48b21e3c0570026, 0x139e440160088, 0xa35e4400c0048, 0x1075e440240047, 0x15f9de4401e0026, 0x2d729e440340026]
private def p125 : Array ℕ := #[0x31351e440450026, 0x34975e440520026, 0x4e889e440610026, 0x1a95e4c01b0047, 0x1fa9e4c0180047, 0x18529e4c0370026, 0x30101e4c0360026, 0x22de540180067, 0x18e9e5401f0047, 0x17e05e540360026, 0x2e899e540340027, 0x3533de540790026, 0x43b45e540460026, 0x45bede540630026, 0x544e5e540700026, 0x1d91e5c01f0047, 0x31bf9e5c0520027, 0x35821e5c0450026, 0x37635e5c0730026, 0x3e881e5c0460026, 0x4c4e5e5c0810026, 0x52c7de5c0630026, 0xcd1e640160047, 0x16fbde640340026, 0x5355e6c00a0048, 0x9c11e6c0180026, 0x16899e6c0330026, 0x200de740160047, 0x1fddde740370027, 0x45a29e740750026, 0x4edd1e740790026, 0x15a51e7c0310026]
private def p126 : Array ℕ := #[0x220d5e7c0240027, 0x28d1de7c0330026, 0x2059e8c0160048, 0x1b24de8c0240027, 0x284d9e8c0610027, 0x2c101e8c0520026, 0x56ec9e8c0630026, 0x5f925e8c0700026, 0xde9401300c8, 0xe9e940220088, 0x392f9e9405a0026, 0x16fde9c0330047, 0x33dde9c0180047, 0x13dc1e9c02d0026, 0x2901ea402d0047, 0x2cb9ea401b0047, 0xe869ea40180026, 0x29385ea40520026, 0x492d9ea40700027, 0x1319eac0240047, 0x2da9eac0280047, 0x22019eac0250027, 0x139deb40130047, 0x1e71eb40220047, 0x12855eb402a0026, 0x1601deb40240026, 0x18e99eb40340026, 0x2af59eb40460026, 0x38dedeb40630026, 0x16245ebc01b0026, 0x1edb9ebc0390027, 0x4a185ebc0930026]
private def p127 : Array ℕ := #[0x115dec40160048, 0x11a0dec40280026, 0x26831ec40330026, 0x2ef45ec40370026, 0x27d7decc04b0026, 0x30635ecc05a0026, 0x1e1ed400f0067, 0x12f1ed401e0047, 0x2359ed402d0048, 0x36811ed40810026, 0x1a5edc00c0088, 0x104a1edc0250026, 0x2d9d9edc0400026, 0x38249edc0420026, 0x3a661edc05b0026, 0x1ee9ee40310047, 0x84a1ee40100026, 0x9d3dee400c0027, 0xfd7dee40240026, 0x2085eec02d0047, 0x16f35eec0420026, 0x20b11eec0520026, 0x27d5deec07e0026, 0x261def40160048, 0xef35ef40220026, 0x1d9d1ef402a0026, 0x27d55ef40340026, 0x2c46def405b0026, 0x378e5ef408b0026, 0x62cb1ef40600027, 0x9efc0130109, 0x218defc0220047]
private def p128 : Array ℕ := #[0x37b9f040240047, 0x92b9f0401b0026, 0x219bdf040420026, 0x3d89df040450026, 0x4fda9f0406a0026, 0xd9c9f0c01f0026, 0x2bd39f0c0310027, 0x1941f140180048, 0x31f1f140220047, 0xc959f1400f0026, 0xd2a5f1401e0026, 0x1addf1c02d0047, 0x3bd19f1c0450027, 0x12a1f240390047, 0x38e9f2401e0048, 0xd80df2400c0048, 0x13415f240150026, 0x3d265f2408b0026, 0x189f2c0100088, 0xbd39f2c01b0026, 0x1aef1f2c0400026, 0x39261f2c0750026, 0x41975f2c0840026, 0x15f3400a0109, 0x1829df340520026, 0x2526df340340027, 0x7df3c0220088, 0xaef1f3c0090027, 0x11279f3c0150026, 0x4c405f3c04c0027, 0x65941f3c0700026, 0xc69f440100047]
private def p129 : Array ℕ := #[0x130df440250047, 0xa7cdf440180026, 0x45e45f440730027, 0xe91f4c0160047, 0x11985f4c0180026, 0x3909df4c06a0026, 0xf29f5401e0048, 0x175df540240047, 0x9985f540160026, 0x1de5df540280026, 0x55015f5405b0026, 0x9261f5c0150026, 0x2eeadf5c0340026, 0x4d21df5c0780027, 0x11df6401b0088, 0x1261f6402d0047, 0x18f1f640280047, 0x2ed1f6402a0048, 0x10419f640160026, 0x127a5f640520026, 0x36321f640390027, 0x41edf6c01b0048, 0x8419f6c0130026, 0x39221f6c0400026, 0x3993df6c04c0026, 0x4e905f6c0640026, 0x196df7400c0048, 0x3cf9f740160047, 0xc40df740150026, 0x36771f7404c0027, 0x4034df740640026, 0x47b9df7409f0026]
private def p130 : Array ℕ := #[0xf1f7c01b0088, 0xf8df7c02d0047, 0xdc15f7c0160026, 0x42e79f7c0570026, 0x4dabdf7c05b0027, 0x195df840280047, 0x36e5f840220047, 0x6eadf840100026, 0xe789f8401e0026, 0x303d9f8404c0026, 0x46751f840790027, 0x375f8c00c0089, 0x6789f8c00f0026, 0x19a55f8c0570026, 0x2c3d5f8c04b0026, 0x2d20df8c04c0026, 0x33cb1f8c0450026, 0x3d5d1f8c0720026, 0x511f940100069, 0xae99f9401e0026, 0x13ef9f940240026, 0x45f0df940a90026, 0x1f9c009020a, 0x2165f9c0280047, 0x5941f9c0090027, 0x2accdf9c0310026, 0x2abdfa402a0047, 0x521dfa400c0026, 0x23ca9fa404c0026, 0x52f59fa40880026, 0x56e3dfa40640027, 0x99fac01b0088]
private def p131 : Array ℕ := #[0x1935fac02a0048, 0x1a2f5fac0220026, 0x2bc99fac05a0026, 0x316d5fac05b0027, 0x5e2b1fac0750026, 0x1c25adfac0090028, 0xcdfb401e0088, 0x43d5fb400a0026, 0x11819fb40180026, 0x12e71fb40250026, 0x44881fb40880026, 0x47c75fb40640027, 0x51851fb40840026, 0x39fbc00a010a, 0xfa9dfbc0180026, 0x1a745fbc04c0026, 0x3d515fbc0880026, 0x40391fbc0640027, 0x4b039fbc0540026, 0x4d1bdfbc05a0026, 0x13f71fc40130026, 0x391c9fc40730026, 0x43435fc40750026, 0xbf5fcc0150047, 0x16739fcc0240026, 0x2ee3dfcc0880026, 0x37c6dfcc0840026, 0x43919fcc0570026, 0x111e1fd404c0026, 0x298e5fd40640027, 0x2f321fd40840026, 0x14f5fdc01b0047]
private def p132 : Array ℕ := #[0x158f1fdc02d0026, 0x27fb5fdc0420027, 0x35241fdc0460027, 0x23a609fdc00c0028, 0x6731fe40180026, 0x18391fe40240026, 0x1ee35fe40540026, 0x5446dfe40600026, 0x19d879fe400a0028, 0x52769fec06a0026, 0xfc6dff401e0026, 0x20a09ff40340026, 0x4518dff409d0026, 0x530fdff40700026, 0xebdffc0180047, 0x2bc49ffc0450026, 0x4e6d1ffc0730026, 0x20860040340047, 0x1670200400c0037, 0x2801a0040390026, 0x43c2a00405b0026, 0x7600c00700c9, 0x1d3600c0180048, 0x210a00c01b0047, 0x266ea00c0360026, 0x526be00c0780026, 0x312e0140250047, 0x320460140790026, 0x443360140520026, 0x532320140640026, 0x7030a01400c0027, 0x9183e01400f0027]
private def p133 : Array ℕ := #[0x4601c00a00c9, 0x9d10e01c00c0027, 0xcbb8a01c00f0027, 0x220a0240160048, 0x23ae0240310047, 0x462202401b0047, 0x2ede602405b0026, 0x444ca0240570026, 0x1d80e02c0250026, 0x4bbfa02c0810026, 0x14022202c00f0027, 0x1203401000c8, 0x19c60340370047, 0x25420340220048, 0x16aa603402a0027, 0x1a6ce0340340026, 0x123b1a03400c0027, 0x17a56e03400f0027, 0x24e03c0070089, 0x1517603c0330027, 0x1c9c603c0610026, 0x23c1203c02a0026, 0x326ae03c0540026, 0x73204400a0089, 0x11820440420047, 0xd8920440100027, 0xfc1e0440460026, 0x1e0b60440360026, 0x228e60440340026, 0x17d72204400c0027, 0x106204c0310047, 0x3c2204c0150048]
private def p134 : Array ℕ := #[0x2880604c05a0026, 0x3fbe604c0700026, 0x4875a04c07e0026, 0x2e05400f00c9, 0x33a0540070068, 0x93e0540100047, 0x117205400c0047, 0x17e360540250026, 0x1d8720540330027, 0x280e20540610026, 0x52d920540730026, 0xe605c00c0088, 0x140ee05c01b0026, 0x1915205c0220026, 0x5097205c0570027, 0x21a206401e0047, 0x12dc20640370026, 0x3e67a0640450026, 0x5d3360640630026, 0x5de06c0180047, 0x23f206c02d0048, 0x1985e06c01f0026, 0x12207400f0088, 0x587d60740630026, 0x13607c0100088, 0x4e8a07c004008a, 0x12a6207c0130026, 0x5120840070089, 0xe860840100047, 0x1e6208401e0047, 0x141520840180027, 0x16b6e08401b0026]
private def p135 : Array ℕ := #[0x3ef1a0840610026, 0x4a9960840600026, 0x15e08c00a0068, 0x2f1608c01e0047, 0x1584208c0250026, 0x1a67608c0370026, 0x43ba208c0390027, 0x1720940130088, 0x19f20940240047, 0x23bba0940390026, 0x17bbe09c0180027, 0x2409e09c04b0026, 0x120a400f0109, 0x19a0a40150088, 0xe9760a401b0026, 0x22d720a40310026, 0x1ae0ac0160088, 0xa1a0ac0090089, 0xff8a0ac02d0026, 0x1e7f60ac0250026, 0x32d5a0ac04b0026, 0x5a1d20ac0540026, 0x20b400c0189, 0xe65a0b40400026, 0x1bba20b40310026, 0x26d5e0b408e0026, 0x490ca0b408b0026, 0x1d60bc0180088, 0x12ae0bc0280047, 0x91020bc0100027, 0xc2c60bc0150026, 0x357f20bc05a0026]
private def p136 : Array ℕ := #[0x3db320bc0540027, 0xefa0c400a0047, 0x1ada0c40250047, 0x390ca0c40870026, 0x3c2020c40630027, 0x16d560cc02d0026, 0x6146e0cc0610026, 0x94a0d400c0048, 0x1421a0d40310026, 0x33b6a0d404c0026, 0x4da7e0d40870026, 0x197ee0dc0280027, 0x1f4e60dc0330026, 0x297de0dc0370026, 0x1060e40150067, 0x13120e401b0048, 0x3e620e40100047, 0xbb820e401f0026, 0x282820e40220027, 0x5ecf60e40750026, 0x6cb8a0e40610026, 0x10da0ec0250047, 0x22d2a0ec0370026, 0x2c5be0ec0420026, 0x3c2660ec0be0026, 0x59020f40100026, 0x1028a0f40100048, 0x1fb5e0f405b0026, 0x4a5de0f409a0026, 0x5a2860f406a0027, 0x1427e0fc0400026, 0x26d160fc0310026]
private def p137 : Array ℕ := #[0x365ea0fc08e0026, 0x17d8610401e0026, 0x310921040370026, 0x5210c004010a, 0x197a10c02a0047, 0x1d09e10c04f0026, 0x1eeb210c0330026, 0x138a1140160047, 0x427611401e0047, 0x17b461140450026, 0x5a5ae1140780026, 0x6e2de11400a0028, 0xea211c0130047, 0x1d7aa11c0460026, 0x3676e11c0540026, 0xc612401f0088, 0x2e2a1240160047, 0x946e1240150026, 0x293c212404c0027, 0x6175e1240610027, 0xb8612c0070069, 0x3f1612c0240048, 0x23e6a12c05a0026, 0x65f7212c0720026, 0x2134009018a, 0x30213400a0089, 0x2a321340250047, 0x23b1a1340280027, 0x2bd421340330026, 0x3ac3e1340930026, 0x497661340810026, 0x59a621340870026]
private def p138 : Array ℕ := #[0x5e7ba1340630027, 0x67e1e1340700027, 0x1cba13c0180047, 0x202e13c0150047, 0x3df9e13c0420026, 0xde221440150026, 0x210ee1440700026, 0x1214c00c0109, 0x193a14c01b0047, 0xdb61540180047, 0x1fae1540330047, 0x1482a1540220026, 0x2176615c0600026, 0x2c80a15c0280026, 0x581da15c0450027, 0x120616400f0048, 0x20de1640310047, 0x37ad61640720026, 0x441e61640750027, 0x4e97a16406a0026, 0x4573216c0930026, 0x4d7221740720026, 0x10e17c0130088, 0x176617c01f0047, 0x2a57617c0450026, 0x20a1840180068, 0x22da18402a0047, 0x165821840360027, 0x1718a1840150026, 0x339161840370026, 0x3d7221840750026, 0x126a18c01f0047]
private def p139 : Array ℕ := #[0xec9e18c0150027, 0x1887a18c0310026, 0x1fac618c0400026, 0x2e56218c0340026, 0x46c6618c0730026, 0x10321940160047, 0x133e19402a0047, 0x246e1940150048, 0xbad21940340026, 0xee19c0100088, 0x16ba19c0100047, 0x1d4a19c0130048, 0x228a619c0750026, 0x2572219c0420026, 0x3556e19c0520026, 0x40fea19c07e0026, 0x10221a40070048, 0x222e1a40130047, 0x22ace1a402a0026, 0x3242e1a405a0026, 0x3967a1a40720026, 0x3ba921a40570026, 0xe7921ac01b0027, 0x190021ac0250026, 0x5044e1ac0840027, 0x14e1b400c0068, 0x37fe1b401f0048, 0xb49a1b40150026, 0x346061b40450027, 0x3fa7e1b40720026, 0xcc21bc0250047, 0x2c7a1bc0150048]
private def p140 : Array ℕ := #[0xcffe1bc01b0026, 0x1a5d21bc0370026, 0x3361c400f0088, 0xe361c40100047, 0x204f21c40330026, 0x341961c404f0026, 0x5fa4e1c40780026, 0x1b5a1cc00f0047, 0x201a21cc02d0027, 0x2fa761cc0520027, 0x4817a1cc08d0026, 0x190661d40280026, 0x1ba821d40160027, 0x1cfd61d40310026, 0x256ea1d40400026, 0x2a51e1d40570026, 0x2c3321d40340027, 0x4c2861d40720026, 0x576fe1d40880026, 0x13321dc0180047, 0x325e1dc00a0048, 0x1cb6e1dc0220026, 0x50f9a1dc0640026, 0x2aee61e402a0027, 0x10661ec0090069, 0x21e61ec02a0047, 0x20fba1ec0250027, 0x2417e1ec04b0026, 0x32c1a1ec05b0026, 0x37a4e1ec06a0026, 0x961f40160088, 0x1018a1f40180026]
private def p141 : Array ℕ := #[0x2d6c21f40a60026, 0x324f61f409f0026, 0x58a8e1f40720026, 0xfa661fc01f0026, 0x1e5021fc0600026, 0x3e4e21fc0750026, 0x4569a20408e0026, 0xfba20c0150047, 0x290a20c0240047, 0x316a620c0450027, 0x53221400a0089, 0x1bd8a21402a0026, 0x2ba322140310026, 0x17221c0090068, 0xfaa21c00a0048, 0x31ca21c01e0047, 0xe4f221c0130026, 0xe9de21c00f0026, 0x34f7621c0bb0026, 0x16322240400047, 0x164e222401e0026, 0x1e5662240240027, 0x3e4ba2240630026, 0x4c42a22408b0026, 0x24f7622c06a0026, 0x3412e22c04c0026, 0x3ba0a22c04b0026, 0x6010222c0700026, 0x15a2340150067, 0x2ebd62340420026, 0x4d31a2340600026, 0xc623c0100067]
private def p142 : Array ℕ := #[0x135e23c01b0047, 0x199d623c0220027, 0x2303a23c0360026, 0xe162440100047, 0xea422440250026, 0x3b7362440450026, 0x14224c00f0068, 0x169624c0070048, 0x4576a24c09a0026, 0x505de24c0720026, 0x2254007030b, 0x168e2540390047, 0x1567a2540220026, 0x13225c01b0088, 0x412e25c0180047, 0x1457e25c0160026, 0x18f5225c02d0026, 0x1abc225c0370026, 0x2843e25c0090049, 0x2b01225c0400026, 0x3165625c0f40026, 0x12a26401f0067, 0x23122640280048, 0x25e8e2640310026, 0x2c0fe26406a0027, 0x375762640570026, 0x6a19226400c0027, 0x1e26c00a00c9, 0x1c226c00f0088, 0xf5a26c01f0047, 0x15cf226c01f0026, 0x1810a26c0220026]
private def p143 : Array ℕ := #[0x3647a26c0730026, 0x1ace2740160047, 0x8f4a2740280026, 0x167da2740240026, 0x2164e2740610026, 0x379c62740520026, 0x12e37a2740130027, 0x1b17ca27400c0027, 0x166627c02d0047, 0x249e27c0250047, 0xa63a27c0130026, 0x1fd1e27c02d0026, 0x280ea27c0360026, 0x22228400f0088, 0x2cf1628402d0027, 0x5066a28404b0026, 0x1164628c01b0027, 0x540ae28c0750027, 0xf322940340047, 0xc0ee2940180026, 0x179c629401e0026, 0x1b18e29404c0026, 0x400ba2940610026, 0x4efb629405a0026, 0x115a29c0460047, 0x247e29c00f0048, 0x6b9629c00c0027, 0xea2a40100067, 0x14f0e2a40370026, 0x1e45a2a40220027, 0x26fce2a40840026, 0x296162a40360026]
private def p144 : Array ℕ := #[0x5e3022a40790026, 0xf1a2ac0390047, 0x15aa2ac02a0047, 0xf9b62ac0150026, 0x2ceee2ac0de0026, 0x36b562ac0400026, 0x3dda22ac0570026, 0xf312a2ac0090028, 0x13222b401f0047, 0x20062b402d0048, 0xc8762b40130026, 0x315fe2b40810026, 0x3b9822b408d0026, 0xd22bc0160067, 0xeb6e2bc01e0026, 0x2c0a62bc0540026, 0x3f9762bc0a60026, 0x4fa6a2bc0780026, 0x1c222c40220047, 0x1dc62c40310047, 0x7fbe2c400f0026, 0x2b9822c409a0026, 0xc22cc00c0067, 0x109e2cc0250047, 0x10eea2cc01b0026, 0x1798e2cc0390027, 0x2a4262cc0330026, 0x439622cc0880026, 0x51dfa2cc0730026, 0x1119f22cc00c0028, 0x15822d40330047, 0x17262d40180047]
private def p145 : Array ℕ := #[0x2ab3a2d40d30026, 0x4a1f62d40640026, 0x5a7362d40780026, 0x9e2dc0100088, 0xf762dc01b0047, 0x6cfa2dc00a0048, 0x1472e2dc0220027, 0x467422dc0640026, 0x5be262dc0810026, 0x22e400f0189, 0x73a2e40130047, 0x79862e40220026, 0x1211a2e40160026, 0x1d06a2e402d0026, 0x423f62e40340027, 0x4a24a2e40570026, 0x2eb1e2ec0630026, 0x4b93a2ec0780026, 0xfd62f40090089, 0x3f93e2f40630027, 0x49bbe2f404f0026, 0x922fc0180088, 0x553622fc0870026, 0x5faba2fc0730026, 0x22d0722fc00f0027, 0x10230400c0088, 0x12d23040180047, 0x1c2763040220026, 0x289ae3040420026, 0x467a630407e0026, 0x4630c00c010a, 0x263e30c02a0047]
private def p146 : Array ℕ := #[0x3f7a30c0130047, 0x55d230c0100026, 0x12a8e30c0160026, 0x2006230c04c0026, 0x7a3140070068, 0xfb631400f0047, 0x188a3140100048, 0x33ea23140340026, 0x3f91e3140540026, 0xeaa31c0240047, 0x95be31c0100026, 0x1394231c01e0026, 0x3559231c05b0026, 0x1d63240130088, 0x259a3240280047, 0x647e32400c0027, 0x287ea3240360026, 0x3ead63240600027, 0xd5aa32c0100026, 0x147f632c0250026, 0x8023340150047, 0xe923340250047, 0x12af23340130027, 0x2558a3340840026, 0x340263340be0026, 0x5a38e3340790026, 0x14a233c02d0047, 0x18ee33c0310048, 0x1159633c0220026, 0x24e6633c0360026, 0x5238e33c0790026, 0x337a34401f0047]
private def p147 : Array ℕ := #[0x10d5234c0220026, 0x1a3b634c02d0026, 0x29d1634c0360026, 0x43f7234c08d0026, 0xe723540150047, 0x63c235400a0027, 0x1eac63540310026, 0x29f3e35408e0026, 0x32ab235404f0027, 0x4b12a3540570026, 0x86635c0160047, 0xe6a35c04c0047, 0x13e235c0130048, 0x328235c0090048, 0x1956e35c0450026, 0x1b8fa35c01f0027, 0x4154635c0370027, 0x47fea35c0640026, 0x157e36401f0047, 0x18c636401e0047, 0x2a38e3640790026, 0x3a68a3640460026, 0x4bfde3640730026, 0x159e36c00f0047, 0x2238e36c0790026, 0x38e2236c0640026, 0x5258e36c0870026, 0x1323740100088, 0x5d8a37400a0048, 0x1b6263740370026, 0x1237c01500c8, 0x17e37c00c0067]
private def p148 : Array ℕ := #[0xd67237c01b0026, 0xa38400c00c8, 0xe4238401b0047, 0x23963840330047, 0x195463840220026, 0x28e1a3840390026, 0x407723840630026, 0x447e63840520026, 0x5a6863840730026, 0x2f8b638c0400026, 0x4b89a38c0570027, 0x30a639401b0048, 0x34963940220047, 0x2b07e3940340026, 0x3d5123940780026, 0x1ff5c63940100027, 0x1fa39c00f0068, 0x154639c0340047, 0x237e39c0070048, 0x10e1a39c0180026, 0x1f8b639c09c0026, 0x25efa39c04c0026, 0x1a35e3a40600026, 0x22dba3a40280026, 0x54dce3a40630026, 0x5d4e23a40700026, 0x92e3ac0180047, 0x15363ac0330047, 0x238a23ac0280026, 0x2b6f63ac0930026, 0x2963b40100089, 0xe123b40220047]
private def p149 : Array ℕ := #[0x36a4e3b405b0026, 0x57bae3b40870026, 0x4be3bc00f0069, 0xcf23bc0160047, 0x26ba3bc0220047, 0xa3563bc01e0026, 0x10f9e3bc0160026, 0x44dc63bc0610026, 0x4dfe3c40160026, 0x1d5023c40090027, 0x307ce3c40610026, 0x58a9e3c406a0026, 0x2bf963cc07e0026, 0x354e23cc0420026, 0x1263d40160088, 0x14dde3d40250026, 0xd4fa3dc0310026, 0x1bf963dc0630026, 0x1e9b23dc0370026, 0xcca3e400c0048, 0x14fe3e401e0047, 0x41e0a3e40520026, 0x4e623ec01b0047, 0x338523ec04f0027, 0x4c55a3ec0570026, 0x111a3f40450047, 0xb8723f40180026, 0x1aa2a3f40330026, 0x68d6a3f40520027, 0xffa3fc0160047, 0x2ba63fc0240047, 0x703a3fc0100026]
private def p150 : Array ℕ := #[0x28da23fc0540026, 0x414a63fc0b10026, 0x1ea164040610026, 0x214be40404f0026, 0x179240c0220047, 0x241240c00c0048, 0x278240c01b0047, 0xaa2240c0220026, 0x52d2240c0610027, 0xc1124140130026, 0x4597641408b0026, 0xcd9e41c0160026, 0xea0e41c0150026, 0x2248241c0280026, 0x2bf4641c0460026, 0x4947e41c08e0026, 0xa5a42401b0047, 0x2b8224240330026, 0x10f642c0130047, 0x21643400f0068, 0x190e43402a0047, 0x383a4340100026, 0xd4a24340160026, 0x20d724340250026, 0x30a1a4340880026, 0x169e643c0700026, 0x1b81a43c02d0026, 0x43f0e43c08b0026, 0x7019e43c0640026, 0x25644400f0089, 0x58de4440130047, 0x78264440100026]
private def p151 : Array ℕ := #[0x2cd5644404c0026, 0x331f64440540026, 0x14a44c0160088, 0x1f8644c0160047, 0xe2c244c01b0026, 0x37f0a44c05b0026, 0x4e99e44c0840026, 0x5a27644c07e0026, 0xee364540180026, 0x429a24540750026, 0x462824540720026, 0xff2245c02a0026, 0x14d5645c0280026, 0x2e66645c09d0026, 0x46b0245c0420026, 0xce4640240088, 0x113646401e0047, 0x1e29a46404f0026, 0x17f0a46c0330026, 0x3a4a646c0790026, 0x4226e46c0420027, 0x7d6e4740100026, 0xbf0e4740130027, 0x2ecde47404c0026, 0xa0247c0180047, 0xd4a47c0100047, 0x146647c0250047, 0x2a27647c0370026, 0x462e647c0810027, 0x7a5248400a0048, 0x11d9a48402d0026, 0x129a24840420026]
private def p152 : Array ℕ := #[0x177d64840400026, 0x2feda48408b0026, 0x38d0a48404b0026, 0x13ca48c0060049, 0x1227e48c05a0026, 0x2f35648c0390026, 0x29a249402a0047, 0x194364940340026, 0x3f94249409f0026, 0xa49c0160109, 0xb8649c01e0047, 0xd2a49c0150047, 0x2f7a649c0880026, 0xd224a40180047, 0x120e4a40160047, 0x2c9e4a40250047, 0x3e23a4a40930026, 0x5693e4a40880026, 0xbae4ac00c0047, 0x3778e4ac0730026, 0x3cbc64ac0640027, 0xe24b40100088, 0x1bd64b40130048, 0xfeca4b404f0026, 0x1d4124b40220027, 0x2379a4b40450026, 0x3b2964b40400027, 0x14264bc0180047, 0xf7a64bc0370026, 0x1e2424bc0220026, 0x1e95e4bc0360026, 0x2b78a4bc0420026]
private def p153 : Array ℕ := #[0x3c3824bc04b0026, 0xbea4c401f0047, 0x277864c40310026, 0x362224c406a0026, 0x521fe4cc0720026, 0xad36a4cc0090028, 0x15b24d40280047, 0x19224d40310047, 0x22464d40100048, 0xe23a4d40150026, 0x47a9e4d40540027, 0x1e4dc01000c8, 0xe8e4dc01b0047, 0x1d2a4dc0130047, 0x1a79e4dc0180026, 0x1ccce4dc0310026, 0xd6e4e401e0047, 0x20cc24e40780026, 0x393c64e405b0026, 0x568fe4e40790026, 0xe4ec00c0109, 0x1224ec0180088, 0x13f64ec01b0047, 0x5a4064ec0630026, 0x12ea4f40250047, 0x17364f40370047, 0x107d64f401f0026, 0x2e9164f40700027, 0x413ae4f40520026, 0x1c1a4fc02d0047, 0x2035e4fc0250026, 0x2291a4fc0520026]
private def p154 : Array ℕ := #[0xfce50401f0047, 0x2bee5040280048, 0x3a425040250047, 0xb7625040390026, 0x28c9a5040810026, 0x313ae50408d0026, 0x4539a50405a0026, 0x84e6e50400c0027, 0x1250c0100109, 0x1168250c0310026, 0x14ca650c0420026, 0x1e90e50c0370026, 0x1865140160088, 0x1c25140100068, 0x175a25140250026, 0x284565140370027, 0x251c00a018a, 0x27e4a51c0280027, 0x31a2651c0400026, 0x521ae51c0810026, 0x9965240130047, 0x221d65240390026, 0x2e85a5240310027, 0x3ccf25240930026, 0x652c0130109, 0x155a52c0220047, 0x4be1652c0640026, 0x52ebe52c05b0026, 0x48c4a53409a0026, 0x2c653c00c0089, 0xc8a53c0090048, 0xd1653c0220047]
private def p155 : Array ℕ := #[0x21de53c0280047, 0x268d653c0390026, 0x32d2a53c05b0026, 0xeb25440130048, 0x17fe5440100047, 0x1b71254401f0026, 0x1ed365440330027, 0x3536a5440640026, 0x49afe5440540026, 0x23e54c0130088, 0x139654c01f0047, 0x237254c0310047, 0x1350a54c0160026, 0x1538254c0240026, 0x4218e54c0610026, 0x4f41a54c0570026, 0x425965540790026, 0x13e55c01e0088, 0x68d655c00a0026, 0x1d36a55c0250026, 0x328aa55c0630026, 0x61b25640160026, 0x97d65640100026, 0x11e9a56400c0048, 0x3618256405b0026, 0x8c5256c0130026, 0x27dfa56c0520026, 0x38cae56c07e0026, 0xcc465740160026, 0x3fdda57405a0026, 0x4c4657c0180026, 0x1d34a57c02d0027]
private def p156 : Array ℕ := #[0x3e4aa57c0600026, 0x7612a57c0630027, 0x1201a58400a0048, 0x136da5840160027, 0x2326a5840460026, 0xdde58c0240047, 0x10a8658c01f0027, 0x376ae58c0540026, 0x47ed258c04f0026, 0x9d1e5940100026, 0x393165940540026, 0x4406a59c0870026, 0x1bcafa59c00f0027, 0xe1a5a400a0089, 0x1132e5a40240026, 0x137465a40310026, 0x24bfe5a40340026, 0x28e2a5a40630026, 0x14e365ac01e0026, 0x2a51a5ac06a0026, 0x3b9d25ac04c0026, 0x3e84e5ac0540026, 0x4442e5ac04b0026, 0x468465ac0700026, 0xe425b40250047, 0x1d7725b40370026, 0x3ae5bc00f0089, 0x345465bc0b10026, 0x452e25bc0750026, 0x4f6665bc0840026, 0x193065c40330026, 0x5365a5c40600027]
private def p157 : Array ℕ := #[0x1d0a5cc0130047, 0xfdb25cc0150026, 0x1e84e5cc0220026, 0x3ba7a5cc05a0026, 0x65d400a018a, 0x1f3e5d40280047, 0x128525d400f0048, 0x5a80a5d404c0027, 0x25825dc0180047, 0x17d9a5dc0280026, 0x3a1065dc0630026, 0xeba5e400f0047, 0x1f925e402a0047, 0x1eec65e404b0026, 0x2eb6e5e40370026, 0xd7e5ec0150047, 0x3dfd25f40720027, 0xfb5825f400f0027, 0x24665fc0280047, 0x52e25fc01b0047, 0x1ce6040160088, 0xf0a60400a0048, 0x13d7660401b0026, 0x20ca66040250026, 0x358ae6040450026, 0x4129e6040600026, 0x4129660c0870026, 0x42aa660c0460027, 0x4928e60c0730026, 0x1a9f6660c00f0027, 0xc26140180088, 0x1dbe6140220048]
private def p158 : Array ℕ := #[0x1bd5e6140250026, 0x4a7da6140720027, 0xba61c0150088, 0x31261c006010a, 0xbaa61c0180047, 0xf4661c00c0047, 0x192ae61c0420026, 0x488a661c0730026, 0x14f626240330026, 0xf6e62c0280047, 0xa0e662c0150026, 0x32f8262c0540027, 0x749263400f0026, 0x3cf9a6340390026, 0x48b4a6340600026, 0x72a63c0150047, 0xaf9a63c0100026, 0x10b7a63c0130027, 0x2fd2263c0730027, 0x367c663c09c0026, 0x4186a63c04c0026, 0x12126440360047, 0x234264401f0047, 0x199166440390026, 0x1f60e64402a0026, 0x5afce6440810026, 0x22e64c0100088, 0xfbe64c0100047, 0x31efa64c0370026, 0x1d9026540220026, 0x3525a65405a0026, 0x3cb366540720026]
private def p159 : Array ℕ := #[0x575c66540570027, 0x10b5a65c0220026, 0x11d6665c0240026, 0x1a7c265c0610026, 0x16e6640100088, 0x25a26640150048, 0xaffe66401b0026, 0x3f0ba6640730026, 0x5c96266405a0027, 0x69bee6640720027, 0x1d25a66c0370026, 0x1e7ae66c02d0026, 0x2e45666c0330026, 0x374b666c0bb0026, 0x24cd26740280027, 0x2a70e67404f0026, 0x427826740880026, 0x4522a6740730026, 0x31667c0130089, 0x50a67c0100089, 0x103667c02a0047, 0x7fa6840130047, 0x1c63a6840390026, 0x235ca68401e0027, 0x51d8a6840570026, 0x7a01e6840070028, 0xa2268c0180047, 0x176a68c0330047, 0xf28e68c0220026, 0x1e07268c02a0026, 0x13b66940160047, 0xbb669c00f0048]
private def p160 : Array ℕ := #[0xe7269c0220047, 0x381a669c05b0026, 0x1fe6a40160067, 0x1b5b26a40420027, 0x206e6ac0330047, 0x2d5526ac0460026, 0x4bc966ac06a0026, 0x14ea6b40310047, 0xbcce6b40100026, 0x18afa6b401e0026, 0x2ec426b40570026, 0x320366b406a0026, 0x17126bc0360047, 0x388a6bc0220047, 0x12dfa6bc01e0026, 0x2e4426bc0340026, 0x121e6c40250047, 0xfcba6c401f0026, 0x38c6e6c40c00026, 0x17caa6cc0310026, 0x477026cc04c0026, 0xaf26d401b0047, 0x13ca66d40360026, 0x2e01a6d40330026, 0x317e26d40630026, 0x511326d40730026, 0x12066dc0220047, 0x1e366dc01b0047, 0x135826dc0160026, 0x3f5566dc0610027, 0x45ffa6dc05b0026, 0x43c666e40810026]
private def p161 : Array ℕ := #[0x1205a6ec0130026, 0x10e6f401b0088, 0xad26f40160047, 0x11626f402d0047, 0x1cde6f40280047, 0xe01a6f40100027, 0xf5fa6f40160026, 0x56cf26f405b0027, 0x1a66fc0070089, 0xcabe6fc0150026, 0x1600a6fc01f0027, 0x3c0b66fc0780026, 0x55fca6fc0790026, 0x11de7040240047, 0x87727040100027, 0x196267040240026, 0x2b5427040400026, 0xc670c00f0088, 0x14e270c0100047, 0x1bf2270c01f0026, 0x39fd670c0a60026, 0x288e7140160047, 0xf3e27140090048, 0x1b5427140250026, 0x3752671405a0026, 0x471ce7140750027, 0x22271c0160088, 0x221a71c01e0047, 0x168aa71c0180027, 0x3861271c0370027, 0x3bc3671c04f0026, 0x16aa72401f0047]
private def p162 : Array ℕ := #[0x2d67e7240400026, 0x3cb6a7240520026, 0x4698a72408d0026, 0x49fae72407e0026, 0x53c167240880026, 0x98272c0130048, 0x1847e72c01b0026, 0x226ea72c0640026, 0x2631272c02d0027, 0x4f4f672c0780026, 0xe6673401b0047, 0x2a6da73405a0026, 0x134a73c0240047, 0x5fda73c0180048, 0x121fe73c0330026, 0x2750e73c0370027, 0x3215273c0420027, 0x182e74402d0047, 0x1fd674402a0047, 0x24da67440390026, 0x2b3ea7440360026, 0x380727440540026, 0x3e6b674405b0026, 0xf6674c01e0047, 0x1d1274c0360047, 0x21f67540130048, 0x31a8275404b0026, 0x3b33e7540600026, 0x4b70275406a0026, 0x11e75c00f0088, 0x1fc1275c02d0026, 0x29e7e75c0420026]
private def p163 : Array ℕ := #[0x329f275c0360026, 0x10a527640130026, 0x37bf27640450026, 0x41f767640570026, 0x5572e7640780026, 0xd6676c0090068, 0x180676c0250047, 0x10f3676c0130026, 0x28a3276c0460027, 0x35cbe76c0630027, 0x116e77402a0047, 0x14b67740240047, 0x17727740340047, 0x277c00a020a, 0x24a2677c0450026, 0x38a1277c04f0027, 0x4753a77c0750026, 0xaa46e77c00a0028, 0x12ca7840130047, 0x7b767840160026, 0x13bf67840220026, 0x1514a7840240026, 0xd49278c0100026, 0x41f4e78c09c0026, 0x4bbb678c05b0026, 0x12f27940310047, 0x514a79400f0026, 0x1cbce79401e0026, 0x2667e79404f0026, 0xa279c00600ca, 0x29e279c0280047, 0x1f31279c0250027]
private def p164 : Array ℕ := #[0x2112679c0790026, 0x349f679c06a0026, 0x207a7a40220047, 0x10a127a40160026, 0x47ba27a408b0026, 0x9fb4a7a400c0027, 0x1a7ac00f00c8, 0x57c27ac0130026, 0x1aea67ac01f0026, 0x1eb827ac00a0048, 0x25f4a7ac0400026, 0x5b3527ac0790026, 0x13427b400f0047, 0x1fbba7b40420026, 0x167bc00c00c8, 0x260de7bc0340027, 0x5e1327bc0540026, 0x666e7c40130026, 0x175227c401f0027, 0x3ceb27c40640026, 0x1da7cc00c0089, 0x5f4a7cc0100026, 0x1a7d401000c9, 0x15fa7d40250047, 0x1cd1e7d40250026, 0x3662e7d40c00026, 0x3d5be7d404f0026, 0x474567d40630026, 0x1acf627d400c0028, 0x17b9a7dc02a0026, 0x2263a7dc05a0026, 0x2746e7dc0720026]
private def p165 : Array ℕ := #[0x449a67dc0600026, 0x967e40130088, 0x9e27e40220047, 0x13ba7e40330047, 0x25c67e402d0047, 0x16a9e7e40390026, 0x210de7e40280026, 0x2662e7e405b0026, 0x6d2367e406a0027, 0xdf227ec0100026, 0x1c9be7ec0450027, 0x2d8727ec0720026, 0x3744e7ec0570026, 0x174667f402a0026, 0x27d167f40280026, 0x3d3fa7f40570026, 0x67fc006018a, 0x105a7fc0420047, 0x746e7fc0130048, 0x11f0e7fc0310026, 0x294067fc0370026, 0x3b8680400a0048, 0x6f7a8040180026, 0x2aaf680402d0027, 0x9ba80c01e0047, 0x141e80c0340047, 0x745e80c01b0026, 0x4cd4280c0730026, 0x5508280c0700026, 0x1f43e8140630026, 0x18fa81c0240047, 0xb44a81c0240026]
private def p166 : Array ℕ := #[0x325ea81c0600026, 0x2228240130089, 0x1bea82402d0047, 0x5362a82405a0027, 0x1d4a82c02d0047, 0x1ff282c01b0047, 0xa60282c0180026, 0x2bb3682c0390026, 0x4937a82c0520026, 0x18ce8340360047, 0x50aa8340070038, 0xe70e8340100027, 0x1365a8340150026, 0x1ddb283401b0026, 0x48b7a8340870026, 0x149683c0100047, 0x21ebe83c0420026, 0x3095a83c0f00026, 0xb4ae8440130027, 0x3687a8440790026, 0x3f3ee84400a0027, 0x6224a8440730026, 0x11ebe84c0180026, 0x294ce84c0640026, 0x3c79a84c0a90026, 0x73ace84c0610027, 0x2685400c00c9, 0x12968540180047, 0x14d28540150047, 0x25e28540250047, 0x209528540400026, 0x281a28540420026]
private def p167 : Array ℕ := #[0x2f3ee8540450026, 0x5bfca8540750026, 0x96a85c0100048, 0x14e685c0360047, 0x29e9685c0340026, 0x60c5285c0700026, 0x107e8640160047, 0x30fe8640240047, 0x895a86400a0027, 0x2493e86404c0026, 0x2e5a68640e50026, 0x1275e86c0250026, 0xb3f287400f0027, 0x13e4e87401f0026, 0x4102e87405b0026, 0x4bace87408e0026, 0x6097e8740780026, 0x1e9e87c01e0047, 0x8fd287c00f0026, 0x2d03a87c09f0026, 0x4f3a687c0880027, 0x59b3a87c0600026, 0x9428840310047, 0x154a8840370047, 0x2c428840240047, 0x433aa88409f0026, 0xe2688c0180047, 0x15f688c0100047, 0x9e8688c00c0026, 0x128e288c0180026, 0x1f56a88c04c0026, 0x273be88c01f0027]
private def p168 : Array ℕ := #[0x4c14688c0640027, 0xe5968940130027, 0x383e689404c0026, 0x3ab6e8940450026, 0x10a89c00a0088, 0x164a89c01f0047, 0x11e6e89c0150027, 0x1db1a89c0310026, 0x2657689c0400026, 0x39e4689c09d0026, 0x3e67689c0630026, 0xac68a400f0047, 0x1c6e8a40240047, 0xc9168a40180026, 0x348ee8a40c00026, 0x475b68a40540027, 0xf4428ac0130026, 0x3de328ac0780026, 0x9eea8b40220026, 0x13ac68b402a0026, 0x370ca8b404b0027, 0x50fde8b40720026, 0x13a7928b40100027, 0x15d68bc0160047, 0x22e68bc0340047, 0x83528bc0090048, 0xfe0a8bc0130027, 0x414468bc0540026, 0x16368c40150047, 0x4166e8c406a0026, 0xb64be8c400a0028, 0x10168cc0100047]
private def p169 : Array ℕ := #[0x233a8cc02a0047, 0xa5628cc01e0026, 0x156068cc0340026, 0x3253a8cc0790027, 0x100e8d400f0047, 0x16128d40390047, 0x10cb68d40160026, 0x148de8d401b0027, 0x21b6a8d404b0026, 0x1119a8dc01b0026, 0x54fb28dc0720026, 0xdce8e40280047, 0xffe8e40310047, 0x2d9aa8e40540027, 0x322b68e40340026, 0x35e028e404c0026, 0x56b168e40610026, 0x1cfda8ec0390026, 0x21e0e8ec02d0026, 0x3ed428ec0420027, 0x524fa8ec0520027, 0x5ba468ec0730026, 0x8d28f400c0047, 0x17a828f401f0027, 0x1feda8f40280026, 0x24fca8f40310026, 0x12f28fc0100047, 0x24368fc0240047, 0x88c28fc00f0026, 0x1252a8fc02a0026, 0x3c88e8fc0330027, 0x1f69690402a0026]
private def p170 : Array ℕ := #[0x4b3229040750027, 0x564de9040840027, 0xf1d2690400a0028, 0x15ee90c0160047, 0x3bea90c0240047, 0x55dba90c06a0026, 0xeca91400f0047, 0x2d569140180048, 0x174e291c0340026, 0x1a92400c0109, 0x1d4029240520026, 0x23a4692407e0026, 0x2cf929240340027, 0x1292c00a00c8, 0x1f6fa92c0340027, 0x2332292c0ae0026, 0x48f6e92c0610026, 0xd69340180088, 0x1a9e93400f0048, 0x1de69340360047, 0x1fbde9340310026, 0x2a4da9340390026, 0x42b529340630026, 0x53a0693408b0026, 0x293c00f0189, 0x88a93c0130047, 0x2972693c0310027, 0x30f7693c08e0026, 0x2c9a94402a0048, 0x1512e9440250026, 0x4e9929440790026, 0x4f2de94408b0026]
private def p171 : Array ℕ := #[0xb04c694400c0027, 0x2ca94c0160067, 0xddc294c0330026, 0x264c694c0420027, 0x41bea94c04b0026, 0x295400c020a, 0x19669540100047, 0xb75695400a0048, 0x24b969540240027, 0x29d9e9540420026, 0x37a029540460026, 0xefa95c0180047, 0x2084a95c0730026, 0x46de295c0930026, 0x1fe69640360047, 0x164be9640330026, 0x1b2f29640370026, 0x3e4969640610027, 0x4418e9640520026, 0x4cd0296405a0027, 0xb296c00a0068, 0x3249a96c0460026, 0x517ae96c04c0026, 0x56c9696c0750026, 0xaa9740100088, 0x17a297400a0048, 0x16e869740240026, 0x1ae297c0340047, 0xf28297c00c0048, 0x2dc5a97c05b0026, 0x53698400f0089, 0x126aa9840150026]
private def p172 : Array ℕ := #[0x144298c02d0047, 0x17de98c0180047, 0x4dae98c0130048, 0xf2d698c0280026, 0x17d3298c01f0026, 0x243b698c0360026, 0xc429940100047, 0x10f3e9940180027, 0x132ca99401b0026, 0x23c929940240026, 0x272b69940330027, 0x352269940610026, 0x4ea5a99409c0026, 0xdd7299c0280026, 0x10eaa99c0150026, 0x168e699c01e0027, 0x21d5e99c0360026, 0x2b9c699c0720026, 0x339be99c0610026, 0x642b299c0700026, 0x1d310299c0130027, 0x1d769a40310048, 0x1ea29a401b0047, 0x1c8069a408d0026, 0x1f8269a402d0026, 0x81a9ac00f0047, 0x311e9ac0220047, 0xb8329ac0150026, 0x2b29a9ac04c0026, 0x86f29b40180026, 0x11d569b401f0027, 0x286469b40540026]
private def p173 : Array ℕ := #[0x2a45a9b40370027, 0x17a9bc01b0067, 0xf269bc0160047, 0xe6129bc0310026, 0x1b29a9bc0340026, 0x24f029bc04c0026, 0x2ee9c40160068, 0x12669c40220047, 0x2f9e9c40280047, 0x2e4469c40600026, 0x477529c405b0026, 0xb429cc0150047, 0x4b25a9cc0730027, 0x18929d40130047, 0xd6aa9d40150026, 0x18bea9d40090049, 0x287ca9d40420026, 0x28ee69d40610026, 0x52f8e9d40570027, 0x1d3e9dc02a0047, 0xe44e9dc0160026, 0x3955e9dc05b0026, 0x1ca9e40090089, 0x7e29e401e0047, 0x3d0669e40420027, 0x44eba9e40700026, 0x187c29ec0240026, 0x35cfa9ec09c0026, 0x40b6e9ec04c0026, 0x532329ec0870026, 0x15d129f40250026, 0xee69fc0330047]
private def p174 : Array ℕ := #[0x27829fc02d0048, 0xf7529fc0130026, 0x3ceaa9fc0810026, 0x4394e9fc0790026, 0x1017329fc00f0027, 0x1aaa040180088, 0xf97aa0402d0026, 0x17256a040520026, 0x33c62a040460026, 0x2cea0c00f0089, 0x397ea0c01b0048, 0x9eaaa0c0150026, 0x11cfea0c01e0026, 0x1cb72a0c02d0026, 0x25ceaa0c02a0026, 0x172a140180088, 0x22a6a140220047, 0xfdcaa140360026, 0x11bdea140160026, 0x1f952a1c0640026, 0x2e3eea1c0a90026, 0x597baa1c0570027, 0x19aea240250047, 0xb95ea240250026, 0x2477ea240390027, 0x5546ea2406a0026, 0x1a6deaa2400c0028, 0x2247aea2400f0028, 0x21daa2c02d0047, 0x1e273ea2c0100027, 0x3ea3400900c9, 0x102a340180088]
private def p175 : Array ℕ := #[0x3d9aa340250047, 0x1598aa3401f0026, 0x1e3e6a340450026, 0x3330ea340370026, 0x631daa340720027, 0x78aa3c0280047, 0x4786a3c00f0048, 0x16d0aa3c00c0048, 0x19492a3c01e0026, 0x1fe46a3c0240026, 0x363c6a3c04c0026, 0x44e62a3c05b0026, 0x22d7f6a3c00c0027, 0xfb6a440160047, 0x13936a440610026, 0x1876aa4402a0026, 0x1edaea440280026, 0x20e7ea440340026, 0x4b1e2a440630026, 0x519caa440600027, 0x1870a6a440100027, 0x1d5aa4c0280047, 0x10ce2a4c0160026, 0x1dcb2a4c01e0027, 0x5410ea4c05a0026, 0x30aea5401f0047, 0x1f776a540370026, 0x39c8ea5404b0027, 0x44e4aa540600027, 0x25696a5c0450027, 0x48466a5c0570026, 0x4ce3aa5c0840027]
private def p176 : Array ℕ := #[0x762a640130047, 0x12c2a640090068, 0x19faa6400a0048, 0x21a2a640250047, 0x244aa640130048, 0x1da92a6402d0026, 0x23d66a640310027, 0x2873aa640360026, 0x2f1dea6404b0026, 0x4b50aa640630027, 0x142a6c00c0088, 0x3612a6c01f0048, 0x29c86a6c04b0026, 0xc2a740220088, 0x28aea740280047, 0x5ca2a7401b0047, 0x2472ea7404b0026, 0x331caa7406a0026, 0x3ce32a7404f0027, 0x1f1d6a7c04b0027, 0x36cd2a7c0570026, 0x46376a7c0520026, 0xb1beea7c0100027, 0x1836a8402a0047, 0x1fa2a840280047, 0x178f2a840250027, 0x19c7ea8404b0026, 0x32382a840de0026, 0x4c6f6a840600026, 0xf8f2a8c01e0026, 0x14726a8c04b0026, 0x28b6a9401e0047]
private def p177 : Array ℕ := #[0xa39aa940150026, 0xf1cea9404b0026, 0x5634ea940780027, 0xe46a9c0180048, 0x1e22a9c0240047, 0x71cea9c00f0026, 0x30e16a9c0450026, 0x35c4aa9c04f0026, 0x1249aaa401e0026, 0x1ce22aa40340026, 0x2285eaa40360026, 0x31d4aaa405b0026, 0x415a6aa40610026, 0x590a2aa40790027, 0x274bcaaa400a0028, 0x16aaac01b0088, 0xfdaaac0400047, 0x22feaac02d0047, 0xdc62aac0310026, 0x15ab6aac0240027, 0x1a372aac0280026, 0x20f2eaac0340026, 0x746a6aac05b0027, 0x12372ab40240026, 0x4317aab40570027, 0x106abc01b0088, 0xce1aabc0400026, 0x1c6eeabc02d0026, 0x2a352abc0520026, 0x54512abc05b0027, 0x72ac401f0088, 0x1aeaac401b0047]
private def p178 : Array ℕ := #[0x78c2ac400c0027, 0x12d3aac40400026, 0x1b8aeac40340026, 0x32c8eac408e0026, 0x386caac40610027, 0x3db02ac40520026, 0x1e6acc0150067, 0x15c3aacc01f0026, 0x2a342acc0640026, 0x1318aad40370026, 0x19c2ead401e0027, 0x1eb7aad40400026, 0x3546aad40340027, 0x3eacead408b0026, 0x4631ead405b0027, 0x23aadc0090089, 0xf1eadc0240047, 0x1752adc0100048, 0x204eadc0340047, 0x24a9aadc0400026, 0x3c6aeadc0540026, 0x132ae400f0088, 0x184eae40180047, 0x1b3aae40150047, 0x2a9baae40400026, 0x2cdd2ae40420026, 0x2606aec01f0047, 0x286b2aec0330026, 0x308daaec0400027, 0x36316aec0930026, 0x4ab36aec0790026, 0x9c1eaf40130026]
private def p179 : Array ℕ := #[0x13a2aaf40180026, 0x2d5e2af40330026, 0x30dbeaf40d80026, 0x367faaf40400027, 0x10dd6afc01e0026, 0x1cdcaafc0220026, 0x1ecf6afc0240026, 0x22e0aafc0340026, 0x25e2aafc0310026, 0x2dbf2afc0610026, 0x4f9e6afc0630026, 0x6c2b040150047, 0x13646b040180026, 0x2630eb040570026, 0xdd6b0c0220047, 0x86b2b0c02a0026, 0x1fbaab0c0390026, 0x3528eb0c0520026, 0x35bdab0c05b0026, 0x26eb140070089, 0xdceb140160047, 0x3dbcab140c30026, 0x4c666b140630027, 0x61746b140570026, 0x13deb1c0180047, 0x786ab1c01b0026, 0x144f2b1c0450026, 0x29bd6b1c0840026, 0x2ade2b1c0420026, 0x4710eb1c08b0026, 0x15be2b240450026, 0x1e2f6b240330026]
private def p180 : Array ℕ := #[0xc371ab2400c0028, 0x1b12ab2c0240026, 0x3c65eb2c0600026, 0x462c6b2c0880026, 0x1e2b340160088, 0xb56b340090089, 0x62feb3401f0026, 0x14b6ab3401b0026, 0x3f0f6b3c06a0026, 0xd9eb4401e0047, 0xa2eab4401b0026, 0x1b7a2b440450026, 0x1322b4c0130047, 0x18662b4c0400026, 0x32576b4c07e0026, 0x3f802b4c0b80026, 0x15eb540090089, 0x466eb540100026, 0x122d2b540180026, 0x1df7eb540540026, 0x1a1ab5c01b0047, 0x437eeb5c0730026, 0x4f7e2b5c0750026, 0x202b640130088, 0x20a2b6402a0047, 0x2f7fab640d20026, 0x36a46b640310026, 0x430cab640af0026, 0xf7eb6c00c0047, 0x1c8eb6c0160047, 0x6122b6c01e0047, 0xcd6ab6c01b0026]
private def p181 : Array ℕ := #[0x22a52b6c0450026, 0x2a2a2b6c0600026, 0x2f0d6b6c0420026, 0xbcab740130047, 0xc646b740220026, 0x1b0e2b740280026, 0x2f4deb740400026, 0x3a28ab740460026, 0x4cfdeb740630026, 0x5d086b840600026, 0xd56b8c01b0047, 0x12f2eb8c01b0026, 0x213c6b8c01e0026, 0x28612b8c0450026, 0x3c4e6b8c0630026, 0xf7eab9401b0027, 0x1f492b940250026, 0x29d02b940450027, 0x58cf6b940730027, 0x1976b9c0180047, 0x1b7eb9c0250047, 0x138f6b9c0370026, 0xaba4007018a, 0x25b52ba40400026, 0x26aa2ba402a0027, 0x2cae2ba40450026, 0x4dcceba407e0026, 0x1b6ebac0370047, 0x2492bac01b0047, 0x2e06bac0130048, 0x137cebac01f0026, 0x1f736bac0460026]
private def p182 : Array ℕ := #[0x26f86bac0370026, 0x3ad7ebac0420026, 0xd2ebb40100048, 0x26e2bb402a0047, 0x12f92bb40160026, 0x43796bb40840026, 0x1c6bbc0160088, 0xa042bbc00a0049, 0x1226abbc01b0026, 0x1fd62bbc01e0026, 0x29d66bbc04b0026, 0x2b576bbc0330027, 0x30fb2bbc0450026, 0x31bbabbc04f0026, 0x68ebc40180047, 0x1176bcc0180047, 0xf7b2bcc0130026, 0x17462bcc04f0026, 0x1b08abcc0630026, 0x33d92bcc0450026, 0x3a232bcc0310027, 0xdebd400f0088, 0x1542bd400f0047, 0x1d382bd40360027, 0x2307abd40420026, 0x31e5ebd40520026, 0x3ccd2bd407e0026, 0x505a2bd40750026, 0x102676bd400a0027, 0xd06bdc0280047, 0x153abdc01e0048, 0x20b6bdc0240047]
private def p183 : Array ℕ := #[0x4500abdc0610026, 0x922bec00c0048, 0xcf6bec0310047, 0x1f02bec0340047, 0x13a9abec01e0026, 0x28a9ebec0340026, 0x2f0e2bec0520026, 0x5d2bf401f0047, 0x137ebf401b0047, 0x2c5a6bf40370026, 0x3b042bf40450026, 0x49adebf40750026, 0x1df6bfc01e0047, 0x3c732bfc0450026, 0xf9ac040090048, 0xe226c040340026, 0x2d8e2c040310026, 0x416c0c004008a, 0xb1ec0c00a0089, 0x19f6c0c02d0047, 0x185a2c0c0460026, 0x2b03ac0c0390026, 0x2e6eac0c0360026, 0x152c1401b0067, 0x2a6c140130088, 0x2682c140180047, 0x187cac140280026, 0x3457ec1408e0026, 0x5b4eec140610026, 0x11aeec1c0250026, 0x44c82c1c04c0026, 0x4e6e2c1c0540026]
private def p184 : Array ℕ := #[0x183ac2401f0048, 0xf03ec240180026, 0x18c1ac240540026, 0x29acec240400027, 0x47006c240640026, 0x156c2c00f0088, 0x1b2ac2c0180047, 0x450d2c2c0450026, 0xa6c340150088, 0xff6c340100047, 0x3300ac340330027, 0x3c556c340750026, 0x180ec3c0240047, 0xaa26c3c0180026, 0xe1eec3c0100026, 0x15acac3c0250026, 0x321cac3c0720026, 0x1a36c440130047, 0x4a1aac4408d0026, 0x238ec4c0240047, 0x26fec4c00f0047, 0x321bac4c04c0026, 0x50a16c4c0610026, 0x2d5ec540250048, 0x94bac540130026, 0x1c786c5402d0026, 0x18b6c5c0150047, 0x637ac5c0100026, 0x2f32ec5c04b0026, 0x48c3ec5c06a0026, 0x1efac6401f0047, 0x297ac640160048]
private def p185 : Array ℕ := #[0x40c3ec640570026, 0x190ac6c01e0047, 0x15de2c6c01b0026, 0x25a8ac6c04c0026, 0x476dac6c0780026, 0xc6ec7400f0047, 0x1aa6c7402a0047, 0x11a96c740150026, 0x1a1aac7404b0026, 0x276f2c740370026, 0x34406c7405b0026, 0x5435ac7407e0026, 0x5afa2c740780026, 0x1f36c7c0180047, 0x356ac7c0240048, 0x770ac7c0160026, 0x13d8ec7c0280026, 0x16fdec7c0310026, 0x3051ac7c0630026, 0x10bec840150047, 0x10c4ec840180026, 0x41a56c840880026, 0x4e166c840840026, 0x882c8c01f0047, 0x1a8ec8c0360047, 0x32b2c940240047, 0x19a6ec9402a0026, 0x2850ac940750026, 0x2b8ec9c01f0047, 0x3da42c9c0600027, 0x4cb6ec9c05a0026, 0xc3eca402a0047]
private def p186 : Array ℕ := #[0x1b7aca40100048, 0x467deca404b0026, 0x1d46cac0150047, 0x12ac6cac01f0026, 0x2216acac01b0027, 0x8e6cb400f0047, 0x1622cb40100047, 0x2e4ecb401e0047, 0x23e5ecb40360026, 0x2b6aecb40c00026, 0x16166cbc01e0026, 0x29d7ecbc0570026, 0x2cbfacbc06a0026, 0x206ecc40180047, 0x2b392cc404f0026, 0x1b962ccc02d0026, 0x204daccc0360026, 0x244d6ccc0400026, 0x28f36ccc0520026, 0x4a122ccc08b0026, 0x1beacd40240047, 0x44eecd40180048, 0x5a42cd400c0026, 0x384bacd40600026, 0xe0ecdc00f0047, 0xede2cdc0100027, 0x13f86cdc0150026, 0x2f8ace40160048, 0x7ec2ce40070049, 0x1bfdace40220026, 0x2cec00c018a, 0x3c156cec0400026]
private def p187 : Array ℕ := #[0xbeecf40070048, 0x1a26cf401f0047, 0x1e126cf40280026, 0x10d2cfc0280047, 0x368ecfc0160047, 0xaf6acfc0150026, 0x30bb6cfc04c0027, 0x3972acfc0640026, 0x13676d040330026, 0x1c87ad040250026, 0x39c0ed0405a0026, 0x2332d0c02d0047, 0x398ad0c0250047, 0x10536d0c0130026, 0x3a0f2d0c0840026, 0xb5e2d140180026, 0x53ffed140880026, 0x7e0a6d140070028, 0xbc6d1c01e0047, 0x185ad1c0340047, 0x39ded1c01e0048, 0x13316d1c0240026, 0x55cb6d1c0600026, 0x196d2400f0088, 0x3af9ed2404c0026, 0x6a596d2406a0026, 0xa12d2c00a0068, 0x5f62d2c0150048, 0xc48ed2c0240026, 0x160f6d2c0460026, 0x1d342d2c0630026, 0x2446ed340330026]
private def p188 : Array ℕ := #[0x16d3c00900c9, 0x29182d3c0730026, 0x18bed4402a0047, 0xc12ed440160026, 0x14b8ad4404c0026, 0x12d5400f00c8, 0x167ed5401b0047, 0x1acad540180047, 0x39cd6d540420026, 0x3417ad5c07e0026, 0x836d640180047, 0x46d22d6409d0026, 0x4d96ad640810026, 0x5219ad640870027, 0x112d6c0160067, 0xe0bed6c0180026, 0x133ded6c01e0026, 0x39976d6c0540026, 0x1316d740160048, 0x240ad740310047, 0x72cad740090049, 0x9aa2d7400f0026, 0x13606d740280026, 0x3864ad740700026, 0x3e086d7408d0026, 0x4840ad740610026, 0x1b5f6d7c0390026, 0x27446d7c02a0026, 0x23ad8400c0088, 0x1a22d840180048, 0x1609ed840250026, 0x2eebed8404f0026]
private def p189 : Array ℕ := #[0xf2d8c00f0089, 0x273ad8c0250048, 0x13bfed940180026, 0x161fad940150026, 0x28b26d940b40026, 0x3cb12d940460027, 0x4a88ed940750026, 0x2206d9c0220047, 0x14b32d9c02a0026, 0x1bd7ed9c0340026, 0x3f8fad9c0630026, 0x1142da40250047, 0x11966da401b0026, 0x23ab2da40370026, 0x1f5c2dac05a0026, 0x1876db400a0068, 0x135c6db401e0027, 0x1dd5adb40240026, 0xde2dbc01f0047, 0x16e9edbc0240027, 0x48adedbc0390027, 0x4960adbc0630026, 0x50ad6dbc0700026, 0xbadc40240088, 0x2d3edc40150047, 0x8b16dc40180026, 0x1cdbedc401f0026, 0x2302edc40250027, 0x403c2dc40880026, 0x11a6dcc0330047, 0x1bf6dcc01f0047, 0x14472dcc0390026]
private def p190 : Array ℕ := #[0x1d932dcc0280026, 0x4829adcc0810026, 0x226add40240047, 0x1857edd401e0026, 0x4ae52dd405a0026, 0x56612dd40540027, 0x18daddc0160047, 0x1c4addc0150047, 0x534d2ddc06a0026, 0x10aeede40150026, 0x31906de40450026, 0x32e5ade40610026, 0x4b55ede409c0026, 0x20702dec02a0026, 0x4a002dec0700026, 0x266df40130067, 0x2862df40220047, 0x162eadf40280026, 0x51f66df40600027, 0x52b6edf40610026, 0x12a2dfc00a0048, 0x318eedfc0af0026, 0xe26e040160047, 0x1916e0401e0048, 0x27562e040ae0026, 0x329dae040450027, 0xaee0c00f0088, 0x16ee0c0150088, 0x1b2e0c0100088, 0x2200ae0c0460026, 0x26e3ee0c0370026, 0x4867ee0c0840026]
private def p191 : Array ℕ := #[0x2332e1401b0047, 0x9deae1400c0027, 0x49c92e140610027, 0xc6ae1c02d0047, 0x149ee1c0280047, 0xa012e1c0100027, 0x1634ee1c0360026, 0x4352ee1c0700026, 0x1ee2400c00c9, 0xa2ae2c0160047, 0x18eee2c0090048, 0x2316e2c02a0047, 0x4dad2e2c05a0026, 0x58b76e2c0720026, 0xc386e3400a0027, 0x21a6ae340720026, 0x462cae340540026, 0x182e3c01b0088, 0xaa6e3c00a0047, 0x13f2e3c0180047, 0x18dee3c02d0047, 0x21c92e3c0370026, 0x4df22e3c0780026, 0xc6e4400c0088, 0x1732e4401e0047, 0x1157ee4401b0026, 0x28a76e4404f0026, 0x2b492e440330026, 0x2d8aae440e10026, 0x38a66e440780026, 0x45faee4409f0026, 0x534f6e440460027]
private def p192 : Array ℕ := #[0x20ee4c0070089, 0xbaee4c0160047, 0x1cdee4c0250047, 0x29c2e4c0180048, 0x192b2e4c01f0026, 0x1dfcee4c0330026, 0x28352e4c0930026, 0x40a56e4c0630027, 0xa8ee540280047, 0x1092e5401f0047, 0x11f46e540240026, 0x22dfae540540027, 0x265d6e540340026, 0x50426e540600026, 0xaee5c0160088, 0x130ee5c0100047, 0x1576e5c0280047, 0xc3eae5c01e0026, 0xdfcee5c0150026, 0x28d1ae5c04c0026, 0x156ee640240047, 0x1a5ae640310047, 0xdadae640100026, 0x30a4ee640840026, 0x4df86e6405b0026, 0xd32e6c0160047, 0x240ee6c0240047, 0x4f5ee6c0090048, 0x64d5ae6c05a0026, 0xae7400f00c8, 0x1cb6e7401b0047, 0xca62e7400a0037]
private def p193 : Array ℕ := #[0x17b06e740180026, 0x1d88ae7402d0026, 0x50302e7407e0026, 0x11faae7c01f0026, 0x22dd2e7c0640026, 0x13ae840150088, 0x1e0ee840150047, 0x1b4eee840640026, 0x31866e840420026, 0x55f5ee8407e0026, 0xa56e8c0130047, 0x1faae8c02d0047, 0x15f96e8c0400026, 0x322c2e8c0310027, 0x1647ae940250027, 0x3ca12e9404b0026, 0x4848ee940600026, 0x6ee9c01e0088, 0x96d2e9c0180026, 0x18bbee9c00a0049, 0x2d24ee9c0540026, 0x16ea400a0109, 0x1d62ea40360047, 0x282faea408e0026, 0x36d96ea409f0026, 0xa36eac0360047, 0x2f4b2eac0700026, 0x3183eeac0610026, 0xf1aeb40090048, 0x17b2eb40150047, 0x274b2eb404b0026, 0x2ed8eeb40600026]
private def p194 : Array ℕ := #[0x7f6ebc00f0047, 0x26d8eebc0c00026, 0x3a05aebc0340026, 0x136aec401e0047, 0xcd5aec40180027, 0x1ca02ec404b0026, 0x21836ec40450026, 0x5082aec40840026, 0x1edeecc0220047, 0x12c7aecc02a0026, 0x2ad7aecc0700026, 0x4b2d2ecc0750026, 0x6f452ecc0570027, 0x126ed400a0088, 0xa0eed401f0047, 0x2512ed40250047, 0x341e2ed40360026, 0x2eaedc0150088, 0x389ceedc0720026, 0x3ea0eedc0af0026, 0xe5eee40340047, 0xdf46ee40180026, 0x16542ee401e0026, 0x42d4aee40540026, 0x1342eec01f0047, 0x16c2eec00f0047, 0x6d7eeec0130026, 0x1f482eec0360027, 0x411eaeec0640026, 0x53a66eec07e0026, 0x1f42ef402a0047, 0x1c2b6ef40180027]
private def p195 : Array ℕ := #[0x34576ef40310026, 0x3d4a2ef405b0026, 0xeefc00c00c8, 0x14d6efc01b0047, 0x19806efc0240026, 0x6f0400f0109, 0xbaf040100088, 0x9def040180047, 0x16fef040130048, 0x182aaf040220027, 0x22d4af040330026, 0x53436f040640026, 0x26f0c00f00c9, 0xec2f0c00c0047, 0x461a2f0c0730026, 0x85f2f140130026, 0x21f02f140780026, 0x357d2f140520027, 0x4426ef140640026, 0x56d06f140870027, 0x17fef1c0280048, 0x1d76f1c0330047, 0x19f02f1c0310026, 0x217def1c0400026, 0x35cb6f1c0640026, 0x451a2f1c07e0026, 0x4897ef1c00c0027, 0x4e3baf1c0880026, 0x2a2f240100068, 0x1166f240150047, 0x14432f2401b0027, 0x1f0af2c0250048]
private def p196 : Array ℕ := #[0x34266f2c0450026, 0x5aceaf2c07e0026, 0x152af340240047, 0x20272f3409f0026, 0x3353ef340400026, 0x38976f340880027, 0x5d29ef340700026, 0x26f15ef3400c0027, 0x366af3c0250047, 0x26192f3c0810026, 0x17d6f440220047, 0x2dec6f4405a0026, 0x32cfaf440280027, 0xc642f4c00f0027, 0x31fd2f4c04b0026, 0x17c6f540340047, 0xad12f540130027, 0x23416f5409c0026, 0x2a662f5404c0026, 0x66ee6f540640027, 0x2895ef5c0310026, 0x3b3f6f5c0570026, 0x4ecc6f5c08d0026, 0xa4cef640150026, 0x27402f640400026, 0x2d442f6405a0026, 0x473e2f640700026, 0x50fbef6407e0026, 0x1dc7a2f6400c0027, 0x976f6c0150047, 0xc692f6c00c0026, 0x29cfef6c0750026]
private def p197 : Array ℕ := #[0x3577af6c0570026, 0x30222f740610026, 0x3452af7404f0026, 0x49e7af740730027, 0x110ef7c0330047, 0x1c94af7c0280026, 0x22872f7c0370026, 0x2a6c6f7c0460027, 0x4d752f7c0070049, 0x15f2f8401f0048, 0x3acb2f840520027, 0x3ba5ef840460027, 0x41756f840730026, 0x14da2f8c02a0026, 0x1b3e6f8c0280026, 0x29e82f8c0570026, 0x1cfef940250048, 0x33f6f940180048, 0x15e8ef9401f0026, 0x4b4c6f9404f0027, 0x573a2f940750026, 0x29c6f9c01b0047, 0xd916f9c0180026, 0x24206f9c0570027, 0x1afa400900c9, 0x165efa40180047, 0xddfafa40160026, 0x13836fa401f0026, 0x2248afa40250026, 0x3090efa40730026, 0x12fac00c0109, 0x272efac01e0047]
private def p198 : Array ℕ := #[0x11e7afac0250026, 0x19756fac07e0026, 0x92efb40130047, 0x127afb40180047, 0x1ba4efb40220026, 0x281eafb40730026, 0x198efbc0150047, 0xb07efbc00c0027, 0xeca6fbc0220026, 0x1890efbc0570026, 0x28412fbc0340026, 0x3ac7afbc0720026, 0x52776fbc0610027, 0x1756fc40390047, 0x2502fc40280047, 0x7806fc40160047, 0x2b4b6fc405a0026, 0x4c1b6fc406a0027, 0x1ec86fcc0340026, 0x28862fcc0310026, 0x38c26fcc08e0026, 0x448d2fcc04f0027, 0xab2fd40180047, 0x173a2fd40730026, 0x10036fdc0150026, 0x29f4afdc0540026, 0x26e0afe40400026, 0x348cafe40460026, 0x527dafe40750026, 0x172efec0130047, 0x15e36fec02a0026, 0x1d712fec0340026]
private def p199 : Array ℕ := #[0x29102fec08b0026, 0x4335efec0630026, 0x49056fec0600027, 0xf06ff40100047, 0x6c76ff400c0026, 0x15712ff404c0026, 0x549b2ff40730027, 0x1e76ffc0160047, 0x113c6ffc0130027, 0x45df6ffc0780027, 0x56caaffc0870026, 0x9f700401e0047, 0x1f9f0040070069, 0x5718f0040700026, 0x140300c00f0047, 0x281f00c0280047, 0x2dab700c0390026, 0x5816300c0750026, 0x8cf01400f0048, 0x9e1b0140070038, 0xc8370140150027, 0x273530140340026, 0x46ca301406a0026, 0x49ddb0140600026, 0x701c0150109, 0x9301c00c0067, 0x1ab01c0100088, 0x18a301c01f0048, 0xcd1b01c01b0026, 0x1ffe701c0330026, 0x29df301c0780026, 0x4718701c0840026]
private def p200 : Array ℕ := #[0x4cbc301c08d0027, 0x225702400c0047, 0x498cb02404c0026, 0xb02c0150109, 0x2f02c00c0109, 0xe702c00c0088, 0x19b02c0130068, 0x29f02c0100088, 0x3488302c0a60026, 0x3f0f302c07e0026, 0x41cc702c0780026, 0x6157702c0750026, 0x3c303400c0069, 0x1eb70340220047, 0x288303401f0047, 0x818b03401e0026, 0x3016303404b0027, 0x112b2b0340100027, 0x1bcb03c0280047, 0xc89b03c0280026, 0x13ae703c01f0026, 0x1b33703c0310026, 0x2ec0703c0610026, 0x5abdb03c0700026, 0x1a71ab03c0130027, 0x25ee1b03c00c0027, 0x170440130109, 0xa96704401e0026, 0xf04c007018a, 0x1088704c0520026, 0x307db04c0390027, 0xb9b0540130047]
private def p201 : Array ℕ := #[0x1016305401f0026, 0x167a70540220026, 0x499c70540930026, 0x5966f0540460027, 0x16b05c0160067, 0x1e305c00c0088, 0x88705c0090068, 0x196a705c01e0026, 0x27b3f05c04f0026, 0x4c11f05c0540026, 0x1306400c0109, 0x1630640180067, 0x87f06402d0047, 0x15630640130047, 0x1a8b06401b0047, 0xf31b0640360026, 0x2b15b0640460026, 0x316870640070028, 0x101f06c0150047, 0x4b2d706c0840026, 0x12470740420047, 0x120fb07401e0026, 0x26bd707404c0026, 0x2047fb07400f0027, 0x264c9b0740100027, 0x125b07c00c0047, 0x1568b07c0180026, 0x39d8307c08b0027, 0x572bb07c0730026, 0x5f71307c0640027, 0x2095708404f0026, 0x25d8f0840630026]
private def p202 : Array ℕ := #[0x3a2670840810026, 0x119db30840090028, 0x117b08c00f0047, 0x16bcf08c0340026, 0x3410708c0880026, 0x170b309401e0026, 0x232d70940370027, 0x1d0f09c0280047, 0x2482309c06a0026, 0x4070309c0570026, 0xb0a400a00c8, 0x1f370a40360047, 0x1d4b70a40240026, 0x2c29b0a40390026, 0x349af0a40460026, 0x17f5f0ac02a0026, 0x306630ac0420027, 0x82f0b40150047, 0x28370b40150048, 0x3e9db0b40700026, 0x8270bc01f0047, 0x1b4b0bc01b0047, 0x2a3e30bc0360026, 0x5e20b0bc0790026, 0x6c7bb0bc05b0027, 0x1030c401b0067, 0x2070c40130088, 0x1d730c40180047, 0x37270c40180047, 0x9d6b0c40310026, 0xeb9f0c40160026, 0x12b9b0c40280026]
private def p203 : Array ℕ := #[0x169f30c40370026, 0x1e8470c401e0027, 0x2cb3b0c40360026, 0x45d2f0c40610026, 0xb5f0cc00c0089, 0x10370cc0150047, 0x2aa0f0cc0280026, 0x2fbdf0cc06a0026, 0x3561b0cc0c30026, 0x39d330cc05b0026, 0x5443f0cc0570026, 0xcfb0d40160047, 0x197d30d40280026, 0x272930d40450026, 0x4c3ef0d40750026, 0xeb0dc00c0088, 0x2a270dc02a0047, 0x147f30dc01b0026, 0x51d0b0dc0880026, 0x6ecf0e400a0048, 0x219eb0e40460026, 0x256130e405a0027, 0x415f70e40630026, 0xdb0ec00f0067, 0x23630ec0250047, 0x16a570ec01b0027, 0x200bb0ec0420026, 0x26b5f0ec0360026, 0xd30f400a0068, 0xc4f0f400f0047, 0x2d82b0f409a0026, 0x17c30fc00f0047]
private def p204 : Array ℕ := #[0x20a830fc0360027, 0x2726b0fc0420026, 0x2a5330fc0400026, 0x340970fc0460026, 0x161710402d0047, 0xca8f10401f0026, 0x1e0231040370026, 0x255f10c02d0047, 0x5d2710c0150026, 0x2325f10c0450026, 0x38f4710c0390026, 0x3f58b10c0b10026, 0xb31140100088, 0x560311401b0026, 0x1dd071140840026, 0x4421311404f0026, 0x4806b1140790026, 0x1409711c01b0026, 0x1e1eb11c0250026, 0x2e2f311c04b0026, 0x5321f11c0750026, 0xdc31240100048, 0x119712401e0047, 0x487771240880026, 0x19713401b0088, 0x26db13401b0047, 0x87a713400f0027, 0x1d2831340330026, 0x1d6cf1340280026, 0x238c71340370026, 0x2ab131340870026, 0x324f13c0100026]
private def p205 : Array ℕ := #[0x3e7eb13c0720026, 0x4c75b13c0750027, 0x8314401e0088, 0x2b2b14400a0026, 0xb23f1440180026, 0xfdb71440130026, 0x1d3b314400a0038, 0x355a31440540026, 0x1ff714c01e0047, 0xf08f14c0180026, 0x295a714c0780026, 0x2efe314c09f0026, 0x3804314c04f0026, 0x52b5f14c0880027, 0x731540130088, 0x22e71540310048, 0x95bf15400f0027, 0x2f20b1540870026, 0x14b15c0130088, 0x2b1315c02a0047, 0xb22715c0160026, 0x1eaf715c0460026, 0x31dc315c0390026, 0x1531640160088, 0x1404716c01f0027, 0x1f4bf16c0310026, 0x3557b16c02d0027, 0x5b1c716c0790026, 0x531740090067, 0x1571740180088, 0xeaef1740360026, 0x1ca5f17401f0026]
private def p206 : Array ℕ := #[0x531c71740790026, 0x4b17c00700c9, 0x22bf17c0250047, 0x131ff17c0180026, 0x3156f17c0390027, 0x590e717c0840026, 0xeb184009010a, 0x173b18402d0047, 0x1c74318407e0026, 0x3351718c0360027, 0x3b1c718c0790026, 0x3d85f18c0420026, 0x1b9f1940150047, 0x331c71940790026, 0x34c0719404b0026, 0x448af19407e0027, 0x106b19c0150047, 0x12c319c0250048, 0x131df19c01b0027, 0x3870f19c0750026, 0x18831a40160047, 0x93671a40090048, 0x108471a40250026, 0x31ac009020a, 0x9a531ac00c0048, 0x2ac3f1ac0390026, 0x3fd1f1ac0450027, 0x486ef1ac05b0026, 0x4b1971ac09a0026, 0xf9ff1b40100026, 0x100031b401b0026, 0x47fcb1b406a0026]
private def p207 : Array ℕ := #[0x4d51b1b40750026, 0x1cf00b1b400f0028, 0x23b1bc0100068, 0x395271bc0450026, 0x6244f1bc0730027, 0x19c5b1c40160027, 0x22a8b1c404f0026, 0x3b18f1c408e0027, 0x7171cc0160047, 0x24131cc00f0048, 0x2aa31cc0090048, 0x2c7f1cc0220047, 0x3b0b1cc00a0049, 0x1b11b1cc02a0026, 0x2719b1cc04c0026, 0x15471d40150047, 0x470b1d401f0047, 0x3a94b1d40570026, 0x3ea5f1d406a0026, 0x771dc0150088, 0x9c31dc00c0047, 0xb671dc0100047, 0x15cb1dc0240047, 0x1c5b1dc0100047, 0x12a831dc01e0026, 0x1a2d31dc01f0027, 0x246e31dc0330027, 0x2b1871dc0750026, 0x106ef1e40220026, 0x201f31e405a0026, 0x34ccf1e40570027, 0x401471e40600026]
private def p208 : Array ℕ := #[0x431671e40870026, 0x2084f71e40100027, 0xdf1ec0130088, 0x4aa3b1ec0610026, 0x5a5cb1ec0600026, 0x6ef1f40180047, 0x109eb1f40130026, 0x1b17f1f40780026, 0xe3d71fc0240026, 0x31f531fc0a90026, 0x3fa771fc0600026, 0xb320400f0088, 0x414d72040640027, 0x4aa1b20c08e0026, 0xea4f21400f0027, 0x1ab472140310026, 0x3d66f2140370026, 0x27b21c0160089, 0x6c721c0240047, 0x1ed721c02a0047, 0x284b21c0280047, 0x35be721c04b0027, 0x13303f21c0100027, 0x13532240100047, 0x6d1f2240150047, 0xfc4b2240180026, 0x186a72240280026, 0x53c072240610026, 0x108f22c0150048, 0x1c1af22c02a0026, 0x12df2340130047, 0x15732340400047]
private def p209 : Array ℕ := #[0x12a2b2340310026, 0x2c6832340460026, 0x8f23c0150088, 0xbbb23c00c0047, 0x14df23c0130048, 0x1bf6f23c0370026, 0x27fef23c0240026, 0x278cb2440450026, 0x5064f2440870026, 0x514872440840026, 0x1ea724c0250047, 0x1006f24c00c0048, 0x14c9b24c00f0048, 0x1c93724c0390026, 0x3066724c05b0026, 0x55b9724c0640026, 0x1b25400a0109, 0x20cf25401e0048, 0x3370b2540ae0026, 0x41ba32540700026, 0x1d2ff25c0280027, 0x1f11325c0400026, 0x470eb25c0630027, 0x19bbb2640720026, 0xcb726c0100047, 0x5bc726c00c0026, 0x2e9d726c04f0026, 0x25b727402a0047, 0x29fb2740220047, 0x4776327404b0027, 0x4b38b27409c0026, 0x1065727c0160026]
private def p210 : Array ℕ := #[0x170fb27c01f0026, 0x176f28400a0047, 0x2053b2840310026, 0x209872840280026, 0x269c72840420026, 0x43eff2840630026, 0x5943f2840870026, 0x16b28c0090089, 0x148f28c0340047, 0x3d19728c0600026, 0x23f2940150088, 0x90b2940100047, 0x1cb1f2940240026, 0x2a9b32940610026, 0xcf29c00f0067, 0x20329c0100067, 0x217729c0250047, 0x5263b29c0700027, 0x55c5f29c0840026, 0x18f4b2a40220026, 0x1ff032a40330026, 0x20ea72a401f0026, 0xbf2ac0180088, 0x1e1872ac0220026, 0x494272ac0720027, 0x10b2b400a0088, 0x2db572b40520026, 0x2f3672b40360026, 0x350eb2b40400026, 0x2576a32b400c0027, 0x145f2bc0310047, 0x29b32bc0100048]
private def p211 : Array ℕ := #[0x2c2272bc0390026, 0x1332c40160067, 0x7372c40090068, 0x12ab2cc0180048, 0x2c5eb2cc0340026, 0x48f1b2cc0780027, 0x69972d400c0048, 0x1d42b2d40390026, 0x457d72d40720026, 0x2f272dc0240047, 0xf8c32dc0130026, 0x3f0732dc0780026, 0x5d3e32dc0750026, 0x2b72e40160088, 0x8bb2e40150047, 0xb72f2e400f0026, 0xbb2ec0150088, 0xd9f2ec01b0048, 0x11eb2ec0100047, 0x2c8f2ec0100047, 0x85ef2ec01f0026, 0x2491b2ec0370026, 0x41b0b2ec04f0026, 0x248f2f40250047, 0x259f7b2f400c0028, 0xa1c32fc0100026, 0x19a1f2fc01f0026, 0x2e9472fc06a0026, 0xe6fab2fc00c0028, 0x1e94f3040340026, 0x293ef3040700026, 0x3667b3040b80026]
private def p212 : Array ℕ := #[0x1694f30c0280026, 0x30bab30c0340026, 0x63d3f30c0610027, 0xe331400c0088, 0xe033140180047, 0x424bb3140930026, 0xdb31c01b0088, 0x1b731c0130067, 0x18eb31c0180047, 0x1b1b31c0310047, 0xfd8331c0280026, 0x3b14f31c0610026, 0x4302f31c05a0026, 0x216b1331c0130027, 0xe45332401e0026, 0x13e8f3240240026, 0x26b573240610026, 0x2be7732405a0026, 0xcb32c0150088, 0x3d92b32c09a0026, 0x5421b32c0840026, 0x16bf3340130047, 0x1c1b33401f0047, 0x17e7b3340220026, 0x3057f3340400026, 0x30b8333404c0026, 0x635fb3340730026, 0x1352b33c01f0026, 0x2b02733c0880026, 0x2dcd733c0370026, 0x7433440160047, 0x13d73440240047]
private def p213 : Array ℕ := #[0x377bb34405a0026, 0x8d73540150047, 0xb97b35400c0026, 0x31f133540570026, 0x3d38b3540a60026, 0x11a335c0160047, 0x15ef35c0340047, 0x2d2335c0220047, 0x450bf35c06a0026, 0x5b9af35c0600027, 0xd2736401f0047, 0x307b3640250047, 0x2b9233640310026, 0x2daa73640240027, 0x328db3640730026, 0xf4f36c0240047, 0x2975b36c02d0027, 0x490ab36c0610026, 0x20a273740220026, 0x223ef37402a0026, 0x27e2b3740600027, 0x332a33740420026, 0x25b37c0160088, 0x377fb37c04b0026, 0x41f8f37c04f0026, 0x15c73840330047, 0x24b38c00f0088, 0x2efb38c01b0048, 0x2536b38c04f0026, 0x4451338c0780026, 0x5289338c0790026, 0x6710738c0600026]
private def p214 : Array ℕ := #[0x2afcf3940420027, 0x418bf3940880026, 0x43def39404b0026, 0x1ac0339c0280026, 0x1be9b39c01e0026, 0x1efd339c0310026, 0x4c0eb39c05b0026, 0x51a4b39c08b0026, 0xbcf3a40160047, 0x20433a40240047, 0x434933a404f0026, 0x5a3873a405a0026, 0xf33ac00c0088, 0x13473ac0180047, 0x1535b3ac01b0026, 0x29a633ac0540026, 0x393c33ac0450026, 0x46f9b3ac0930026, 0x1a833b40180048, 0x37f73b40240047, 0xd35b3b400f0026, 0x15a6f3b40600026, 0x1c5133b402a0026, 0x32fa73b40b40026, 0x3932f3b40420027, 0x1715f3bc01f0026, 0x4131f3bc0700027, 0x4a8633c40570026, 0x1073cc00f0088, 0x175f3cc0150047, 0x228833cc0360027, 0x2b3f73cc0790026]
private def p215 : Array ℕ := #[0x3af873cc0520026, 0x44d073cc06a0026, 0xd1973d40130026, 0x5d2eb3d40730026, 0xf73dc0150088, 0x10c9f3dc01b0026, 0x372373dc0600026, 0x603a33dc0730026, 0xed73e40180047, 0x1d0f3e401e0047, 0x118133e40130026, 0x46f633e40780026, 0x4e83f3e40420027, 0x1c533ec0220047, 0xda3f3ec0240026, 0x2fdab3ec0a90026, 0x204cf3f40390026, 0xd1fb3fc0160027, 0x23da73fc0240027, 0x2ef633fc0e80026, 0x4eeb73fc0090028, 0x105b4040160047, 0x3a774040180048, 0x113074040220026, 0x384a74040930026, 0x3d9f74040520026, 0x68eb40c0160048, 0x1654340c0220026, 0x2c90b40c0330026, 0x3ada340c0c70026, 0xe1b4140390047, 0x1a234140130047]
private def p216 : Array ℕ := #[0x1a84341402a0026, 0x2d9f74140570026, 0x40cc341404c0027, 0xacb41c0130047, 0xef6341c01f0026, 0x2b59b41c02d0026, 0x2d2d341c0420026, 0x390bf41c0400026, 0x4059f41c0520026, 0x190f4240150047, 0x144ab42405a0026, 0xa742c0100088, 0x149342c0130048, 0xef5342c0370026, 0x159f742c0220027, 0x2b27f42c0330027, 0x3a31f42c04b0026, 0x4a7fb42c0640026, 0x5845f42c0870027, 0x2bfb43401e0047, 0x1418f4340250026, 0x18a9b4340370026, 0xf43c00f0109, 0x11b5743c00a0048, 0x5445343c0610027, 0x49874440100026, 0x1160f4440160026, 0x40c074440460027, 0x168f44c00c0048, 0x1d3344c02a0047, 0x282344c0130048, 0x418744c0100048]
private def p217 : Array ℕ := #[0xd2c344c02a0026, 0x2a7fb44c0d20026, 0x30e3f44c0310026, 0x4dd745400a0048, 0x3252f4540640026, 0x1fd4b45c0310027, 0x299b345c0930026, 0x12346400f0088, 0xc4734640130026, 0x37d2b4640520026, 0x4f82746407e0026, 0x151e9b46400a0027, 0x3495746c0600026, 0x23474009010a, 0x9b47401e0088, 0xd3274740180026, 0x1e7df4740330026, 0x284474740c70026, 0x3f33b4740540026, 0x4997b4740610026, 0x5441b4740420027, 0x24ab47c01e0048, 0x1733f47c0160026, 0x1b69f47c01b0027, 0x27d2347c04c0026, 0x4e2bb47c0750026, 0x1874840130088, 0x166b4840240047, 0x19b34840220047, 0x342874840600027, 0x6629b4840700026, 0x1348c0100109]
private def p218 : Array ℕ := #[0x94348c01b0047, 0x128f48c0130047, 0x1843f48c02a0027, 0x128749401f0048, 0x12ee74940540026, 0x267b74940880026, 0x3d24b4940af0026, 0x21544749400a0028, 0x183349c01e0047, 0x613f49c0150026, 0xd98f49c01b0026, 0x3e79749c08e0026, 0xc05f4a40220026, 0x2596f4a40370026, 0x12b4ac0150088, 0x126f4ac0160047, 0x18874ac00c0047, 0x1b2f4ac01e0047, 0x6edb4ac0090048, 0x11f7f4ac0180027, 0x2eeb34ac0450026, 0x33ce74ac0e50026, 0x1f4b400f00c8, 0x67b74b40130026, 0x3daeb4b40640026, 0x125f4bc0250047, 0x1a1974bc0250026, 0x1ddbf4bc02d0026, 0x292374bc0630027, 0xd3ef4c40100027, 0x11cab4c40150026, 0x23cdf4c40b10026]
private def p219 : Array ℕ := #[0x11374cc0150047, 0x124f4cc0450047, 0x196b4cc0330047, 0x241c34cc0330026, 0x1034d40160088, 0x6174d40090089, 0x1acf4d401e0047, 0x361634d40450026, 0x4685b4d404f0026, 0x24b8b4dc02d0026, 0x2fb4e40130089, 0x511b4e40180048, 0x994b4e40130026, 0x214474e40370027, 0x4139b4e40540026, 0x5b2af4e40640026, 0x194b4ec01e0047, 0x12e8f4ec01b0026, 0x17cc34ec0130027, 0x2192b4ec0a60026, 0x330774ec0450026, 0x3821b4ec04f0026, 0x4187f4ec0720026, 0x12b34f40360047, 0x19434f40240047, 0x1d874f40130047, 0x34774fc0280047, 0x3ee534fc0b40026, 0x47c834fc0720026, 0xa6f50400f0048, 0x24375040280047, 0x1675750401e0026]
private def p220 : Array ℕ := #[0x1af875040250027, 0x203bf5040720026, 0x5780b5040600026, 0x14350c0150088, 0x178750c01b0048, 0xe75750c01f0026, 0x2ba8750c0420026, 0x4bc6f50c07e0026, 0xf751400c0088, 0x12075140180047, 0x116075140130026, 0x1590f51401b0026, 0x26e535140420026, 0x311d75140400026, 0x467175140780026, 0x83bf51c0180026, 0xbb8751c0130026, 0x5629f51c0790026, 0x6b98351c0600026, 0x81f52400c0089, 0xb4635240090038, 0x174e352402a0026, 0x1319752c0150027, 0x143a352c0220026, 0x3240752c0360026, 0x3fb4352c0520026, 0x4037752c0730026, 0xbe2b5340180026, 0x183975340250026, 0x2271b53407e0026, 0x1b7b53c0220047, 0xe12353c0160026]
private def p221 : Array ℕ := #[0x4519b53c0600026, 0x18f354400c0048, 0x10cb354401f0026, 0x518a35440780026, 0x666c75440730026, 0x90af54c01f0026, 0x1c37b54c0360026, 0x21db754c0280026, 0x526d354c0630026, 0x1eb55400c0089, 0x14ab55401f0047, 0x355675540810026, 0x15755c0150089, 0x51bb55c0100048, 0x198c355c0220026, 0x2a6eb55c0570026, 0x6587755c0720026, 0x2f35640150068, 0x14ff56400f0047, 0x4c81f5640540026, 0x4da2b56409a0026, 0x5d59f5640570026, 0x158b756c04f0026, 0x119f57c0240047, 0xd19357c0150026, 0x2117f57c0310026, 0x3147b57c05a0026, 0x18b35840360047, 0x20d358402a0047, 0x100435840160026, 0x1434b58401e0026, 0x1a38b5840310026]
private def p222 : Array ℕ := #[0x32a8f58404c0026, 0x4515358408b0026, 0x7ad8f5840600027, 0x19f58c0130088, 0x1d1f58c0240047, 0x6dfb58c00f0026, 0x3115f58c0d90026, 0x3f5f758c05a0026, 0x63bd758c0700026, 0x75940160109, 0x3ef5940100089, 0x83b59401e0047, 0xc54b5940130026, 0x47f335940700026, 0x266af59c0450026, 0x4197359c04f0026, 0x4c2fb59c0630026, 0xc8b5a40160047, 0xa8675a40240026, 0x3985b5a409c0026, 0x452d75a404c0026, 0x116f5ac0150048, 0x1ceb5ac0310047, 0xf5b40130109, 0x251435b40610026, 0x14635c400c0048, 0x1e8bf5c40390026, 0x2c2f35c40310026, 0x33bcf5c405b0026, 0x551035c40870026, 0x1375cc0100088, 0x54fe35cc07e0026]
private def p223 : Array ℕ := #[0x197b5d40150048, 0x2e3275d40600026, 0x22335dc0250047, 0xb77f5dc0130026, 0x142f35dc0640026, 0x342475dc0520026, 0x1475e401b0088, 0x150b5e402d0047, 0x1b0f5e40220048, 0xed9b5e40420026, 0x13bcf5e40460026, 0x390ff5e40390027, 0xb2b5ec0130047, 0x98435ec00f0027, 0xbbcf5ec0220026, 0x2cdbb5ec02d0026, 0x400875ec08e0026, 0x410ef5ec04b0027, 0xaacf75ec0070028, 0x173a675ec0100027, 0xb75fc0130088, 0x2fb9b5fc0d30026, 0x382af5fc0730026, 0x3e6375fc0310027, 0x4bec75fc0840026, 0x155b6040180047, 0x242bb6040370026, 0x3a2eb6040400026, 0x13360c00c0088, 0x49760c00f0089, 0x7bb360c0100026, 0x3ed4360c04f0026]
private def p224 : Array ℕ := #[0x205761401f0047, 0x2d776140100048, 0x1773b6140390026, 0x439cb6140570026, 0x12361c0100068, 0x1c7b61c01b0048, 0x3575b61c04c0026, 0x5e5f761c06a0026, 0x18136240310047, 0x206762c0280047, 0x22e5762c0360026, 0x2828f62c0400026, 0x4dc1f62c0790026, 0x2eb63400c0089, 0x1363c00a0109, 0x176f63c01e0048, 0xed4363c0160026, 0x21cb6440240047, 0x357bf6440a90026, 0x4425b6440600026, 0x47e836440720026, 0xd4b64c00f0047, 0x217cb64c06a0026, 0x5979364c0780026, 0x19eb6540160047, 0x1de76540100048, 0x397ab65404c0026, 0xa2f65c0250047, 0x3b6765c0130048, 0x1bb4f65c0360026, 0x67b0365c0570027, 0x28db6640280047]
private def p225 : Array ℕ := #[0x16d1366401e0026, 0x2f2ff6640340026, 0x27766c00f0068, 0xdf366c01e0047, 0x1f53766c0250027, 0x2e5d766c0cd0026, 0x3979366c0880026, 0x10a76740330047, 0x1acff6740220026, 0x5c21367406a0027, 0x220b67c02a0047, 0x31fb67c01f0047, 0x14a8767c0340026, 0x180ab67c0240026, 0x23b2767c0610026, 0x2b37767c0600026, 0x17df8b67c0090028, 0x10976840280047, 0xacff6840150026, 0x36cd36840540027, 0x511eb68408d0026, 0xdb68c0160088, 0x52768c0090089, 0x108f68c0180047, 0xa5db68c0250026, 0x2df9f68c0540026, 0x4262f68c0a60026, 0x4e59768c0930026, 0xab69401e0088, 0xe9176940180026, 0x1ecdb69401f0027, 0x21a8f6940330026]
private def p226 : Array ℕ := #[0x45c4b6940540026, 0x179b69c0220047, 0xe5c769c02a0026, 0x42ff769c08b0026, 0xf6a401500c8, 0x1436a400c0088, 0x3ab6a40100088, 0x17936a40180047, 0x25cb6a40220048, 0x36336a401f0048, 0x906f6a402d0026, 0x76ac0100109, 0xef8f6ac0330026, 0x3fadb6ac0540026, 0x590176ac0640026, 0x47acb6b40930026, 0x498df6b40790027, 0x4c1e36b40400027, 0x1e0b6bc01f0047, 0x10d1b6bc00a0048, 0x202076bc0370026, 0x274536bc02d0026, 0x2805b6bc0310026, 0x33ad76bc0400026, 0x11b6c40180088, 0xd9b6c40370047, 0x1a7f6c40220047, 0xc2136c40360026, 0x243136c40280026, 0x43abf6c405a0026, 0x581c76c40630026, 0x6cbb6cc0220026]
private def p227 : Array ℕ := #[0x3babf6cc0420026, 0xb5b6d40130047, 0xcbdb6d40240026, 0x14136dc01f0047, 0x503b6dc0160048, 0x2d0136dc0c70026, 0x46fb36dc0730026, 0x2086f6e40240026, 0x310936e40390026, 0x3a7836e40600026, 0x401bf6e409a0027, 0x5227f6e40520026, 0x502b6ec00a0026, 0x3e88f6ec0730027, 0x50fdf6ec0880026, 0xb8bf6f40100026, 0x2485b6f404c0026, 0x565276f40610026, 0x11c36fc01e0047, 0x26776fc0240047, 0x41e36fc00f0026, 0x1100f6fc0180026, 0x174af6fc01e0026, 0x158f70401e0047, 0x342c37040610026, 0x1b8b70c0100048, 0x1a54b70c0250027, 0x556d770c0600026, 0x64fab70c04f0027, 0x12c677140160027, 0x1970b71402d0026, 0x50fb771408b0027]
private def p228 : Array ℕ := #[0x1c771c0150068, 0x255371c00c0026, 0x1bf72401b0067, 0x277b7240240048, 0x10fe77240310026, 0xe4b72c00c0048, 0x1120f72c0150026, 0x300fb72c04f0026, 0x1e8373401e0047, 0x142b37340180027, 0x2cfbb73404b0026, 0x35a177340600026, 0xfdf73c01e0047, 0x1cff73c0240047, 0x20d373c0340047, 0x158837440180026, 0xbfdf75401b0026, 0x17a5b75404b0026, 0x2bf337540420026, 0x428237540840026, 0x81775c0100047, 0x3a6775c00c0026, 0xa2fb7640130026, 0x1ba477640390026, 0x3abef76408b0026, 0x60edf7640640026, 0x31b76c0130088, 0x2015776c0540026, 0x3faa776c04b0027, 0x16bb1f76c0100027, 0x29b7740160088, 0x23c5f7740420027]
private def p229 : Array ℕ := #[0x2e4cf7740790026, 0x4cf5b7740640026, 0x63d2f77c06a0026, 0x1618f7840090038, 0x2fa9f78404b0026, 0x42d6b78406a0026, 0x50f4778405b0026, 0x28f378c0220047, 0x12bef78c0360026, 0x21aeb78c02d0026, 0xc37940160088, 0x4977940090089, 0xfa237940150026, 0x28f5f7940540026, 0x3529b79404f0026, 0x4a14b7940780026, 0x1379c0130109, 0x4e48779c0720026, 0x500f779c05a0026, 0x3477a400c0089, 0xf777a40220047, 0x413b7a401e0048, 0x968b7a402a0026, 0x3c1037a405b0026, 0xbf7ac0100088, 0x8f677ac0130026, 0x18c0f7ac0220027, 0x29ac37ac0330026, 0x524737ac0600026, 0x554937ac0640026, 0x16837b40370047, 0x136b77b40420026]
private def p230 : Array ℕ := #[0x2f9e37b40ae0026, 0x58f9b7b40600027, 0x27bf7bc01e0047, 0x1b3eb7bc02d0026, 0x2a48b7bc0bb0026, 0x3fb6f7bc09a0026, 0x42b8f7bc06a0026, 0x1407f7c40160027, 0x339cf7c40540026, 0x4125f7c40790026, 0x5d58b7c40780026, 0x8b7cc01b0088, 0x1177cc0130067, 0x17b877cc0220026, 0x2a16f7cc0390026, 0x48f937cc0700026, 0x10f7d40180088, 0x20f277d40460026, 0x2b3377d40390027, 0xff7e400c0068, 0x21437e40240047, 0x280d77e40450027, 0x371777e409a0026, 0x3fbd37e40720026, 0x4b6db7e40610026, 0x4d6077e40570026, 0x58edf7e40880027, 0xe177ec0330047, 0x16aff7ec0220026, 0x179c37ec0280026, 0x4df4b7ec06a0027, 0xef7f40070068]
private def p231 : Array ℕ := #[0x12fb7f40180048, 0x97537f400f0026, 0x40a877f404b0026, 0x1037fc00f0088, 0x180cf7fc0460026, 0x2ddb77fc0360026, 0xf178040180047, 0x14c478040220026, 0x21c178040280027, 0x300af8040520026, 0x457938040810026, 0x1a6f80c0160047, 0xb9af80c0100026, 0x4f01f80c0540026, 0x80c78140240026, 0x11b778140090049, 0x249f781402a0026, 0x26b81c00f0089, 0xd5b81c0360047, 0x151781c0130047, 0x8ef781c0150048, 0x17a9781c0240026, 0x40c0381c0610026, 0x123f8240240048, 0x16138240280047, 0x1f98382402a0026, 0x2a7f78240340026, 0x48eaf8240540027, 0xb782c01e0088, 0xf98b82c0180026, 0x2409382c0330026, 0x28ec782c00a0027]
private def p232 : Array ℕ := #[0x415cb82c09d0027, 0x4ab1782c0540026, 0x24c783401e0047, 0x14ed38340240026, 0x184f78340180027, 0x36b238340700026, 0x4c31f8340610026, 0xa783c00f0088, 0x1797383c01f0026, 0x2bca783c06a0026, 0x455b783c0840026, 0xdbf8440130047, 0x43e38440160048, 0x1008f8440180026, 0x9784c0100067, 0xecf84c01b0047, 0x1396784c0220027, 0x2c06b84c04f0026, 0x3cf1f84c0790026, 0x5803f84c0810026, 0x8f85400a0067, 0x195cb8540360026, 0x8785c01f0088, 0x8eb785c00c0027, 0x1070785c0160027, 0x163ff85c0400026, 0x3c04b85c08e0026, 0x48e7785c0520026, 0x7f8640150088, 0x38b86400f0088, 0xa7386400c0047, 0x1662786404c0026]
private def p233 : Array ℕ := #[0x3657b8640640027, 0x27f86c0100089, 0x263386c0130047, 0x36a5f86c0540026, 0x224678740600026, 0x6ef978740630026, 0x18c787c0280047, 0xc05b87c0100027, 0x1aaf787c0360026, 0x21d4387c0520026, 0x3403387c0340027, 0x50e4f87c08e0026, 0x5f8840160088, 0x31b88400a0069, 0x16cb88402a0047, 0x6b0388401e0026, 0x170ef88c01e0026, 0x8236388c00a0028, 0x8838940100047, 0x11cf89401e0047, 0xd50b89401b0026, 0x49d8f8940840026, 0x4c5178940730026, 0x26ab89c0150047, 0x2790389c0af0026, 0x478e389c0790026, 0x38a400f018a, 0x1578a400c0088, 0x24578a40330048, 0x29bfb8a40390027, 0x3f8e38a40790026, 0x45f278a40520027]
private def p234 : Array ℕ := #[0x463878a404f0026, 0xb278ac0100048, 0xefb8ac0150047, 0x1801f8ac01e0026, 0x1ce538ac0540026, 0x63fd38ac0730027, 0x15838b40220047, 0xe5f8bc0070069, 0x12338bc0150048, 0x4ccb8bc006008a, 0x123a38bc0180027, 0x54e0b8bc0840027, 0xb8c40160109, 0x180078c40450026, 0x2ebb38c40750026, 0x32a978c40420026, 0xe4f8cc0310047, 0x2c638cc01e0048, 0x1fff78cc0570026, 0x26faf8cc02a0026, 0x9d38d400f0047, 0x186f8d40100047, 0x1aa9f8d40370026, 0x106f8dc0100047, 0x155b8dc0360047, 0x1e3778dc0390026, 0x23fe38dc0460026, 0x2fa5f8dc0630026, 0x5aa578dc0640026, 0x226b38e40450026, 0x2ce0b8e404f0026, 0x2fc878e40330026]
private def p235 : Array ℕ := #[0x1b94b8ec0330027, 0x2ec178ec02a0026, 0x41ee38ec0540026, 0x438978ec04c0026, 0x553f8f40180026, 0x4ea4b8f40870027, 0xde7b8fc0220026, 0x1b8af8fc02a0026, 0x23fc38fc0280026, 0x4d11b8fc04b0027, 0x68baf8fc0700026, 0x1b84338fc0100027, 0x42a4790404b0026, 0x12a6f90c00f0027, 0x2633f90c0a90026, 0x2cf8790c05a0026, 0x335cb90c0720026, 0x49ebb90c0570027, 0x186b91401b0047, 0x1234b9140250026, 0x2c25f9140360026, 0x49ecf9140450026, 0x1d3b91c0250047, 0xcdf391c0220026, 0x197bf91c01f0026, 0x1b88f91c0240027, 0x1ffa791c0360026, 0x33f9391c08d0026, 0x47f7f91c0700027, 0xd792401b0088, 0x185b9240360047, 0x234b92402a0048]
private def p236 : Array ℕ := #[0x3d4d792405a0026, 0x4532b92405b0027, 0xdef92c0130047, 0x1681b92c02d0026, 0x24cb392c0250026, 0x255ff92c0280026, 0x14779340160047, 0xc48f93400c0048, 0x112c39340240026, 0x110d639340090028, 0xbf93c01e0088, 0x8f393c01b0047, 0x11ef93c0130047, 0x1ea3393c0280027, 0x259eb93c0330026, 0x13a9f9440150027, 0x25394c0150068, 0x1aa2794c01f0027, 0x14e395402a0047, 0xa3139540160026, 0xd8fb95400c0048, 0x1dacb95402a0026, 0x28f4395405b0026, 0x2bf6395408b0026, 0x10cb95c0100047, 0x4dbb95c01b0048, 0xe30795c0180026, 0x17f6f95c04c0026, 0x262ef95c0330026, 0x3a2db95c0640027, 0x4212f95c0840026, 0x43f4395c0540026]
private def p237 : Array ℕ := #[0x2fd79640220047, 0x3f7b96400a0027, 0x229539640240026, 0xdaf96c02a0047, 0xdac396c0100048, 0x1ad4f96c05b0026, 0x3aca396c0450027, 0x218f9740180047, 0x31b239740460026, 0x33f3b9740630026, 0x1a6b97c0130047, 0x3e2b797c0460026, 0x524d397c0630026, 0x1039840100089, 0x3bb4f9840540026, 0x5545f9840780026, 0x15c398c0250047, 0x162cf98c01b0026, 0x1a2cb98c0360026, 0x2cf9398c0370026, 0x48d4798c0600026, 0x1b81799404f0026, 0x3d4679940450026, 0x1799c007018a, 0xd7f99c0330047, 0xe00b99c0130026, 0xf81b99c0390026, 0x27f1f99c0340027, 0x429af99c08d0026, 0xa2c39a40100027, 0xda9f9a40150026, 0x1547f9a401e0027]
private def p238 : Array ℕ := #[0x2c02b9a40340027, 0x314639a40ae0026, 0x4472f9a408e0026, 0x4fba79a40700026, 0x13f9ac01b0088, 0x148b9ac02d0047, 0x1c339ac0240048, 0x28dcb9b40280027, 0x2b7e79b40400026, 0x3a2839b40520026, 0x541979b40810026, 0x59bd39b407e0026, 0x637af9b40630027, 0xcb9bc0130088, 0xd5f9bc0220047, 0x41b79bc0220048, 0x177f39bc0310026, 0x2410b9bc0420026, 0x2fef79bc0460026, 0x3e9939bc07e0026, 0x536139bc0870026, 0x1c5079c40600026, 0x3698b9cc0600026, 0x29b79d400c0026, 0x39dc00c020a, 0x1f9dc01300c9, 0x1978b9dc0400026, 0x254379dc0340026, 0x3a9779dc0420026, 0x142339e402d0026, 0x1a2739e40330026, 0x269839e40360027]
private def p239 : Array ℕ := #[0x3055f9e40790026, 0x22839ec0310047, 0x237b79ec09d0026, 0x3a0a79ec0570026, 0xd279f401b0047, 0x1e25f9f40520026, 0x3333f9f404f0026, 0x3b7979f40630026, 0x8b9fc0160088, 0x3479fc0090089, 0x1d41f9fc0540026, 0x2296f9fc0330026, 0x25f939fc04f0026, 0x3140b9fc0400027, 0x173a040130088, 0x16efa040310047, 0x6267a0400f0026, 0x2beb3a040d90026, 0x3378fa040390026, 0x38b3ba0405a0026, 0x593dba040700026, 0x254d9ba0400c0027, 0xd0fa0c0160048, 0x729fa0c0150048, 0x14cfba0c01f0026, 0x2695ba0c0700026, 0x38cd7a0c0400026, 0x15383a1400c0037, 0x1da97a140240026, 0x37cf3a1409c0026, 0x4014ba1405b0026, 0x2c157a1c04f0026]
private def p240 : Array ℕ := #[0x393e3a1c02d0027, 0x4251fa1c0640026, 0x4eac7a1c0810026, 0x50edfa1c0780026, 0x63a2401b0088, 0xc7a240130088, 0x1a2ba240330047, 0x10f17a240220026, 0x66903a240720027, 0x803a2c004008a, 0x9baba2c0160026, 0x113fba2c01e0027, 0x1a947a2c0240026, 0x1e10fa2c0310026, 0x27ceba2c02a0027, 0x2004d7a2c00c0027, 0x170fa3402d0047, 0x264ba340280047, 0xfacba340150027, 0x12947a340100027, 0x5be53a340790026, 0x13a3c0090109, 0x11cba3c01f0047, 0x213dba3c0340027, 0x31d17a3c0630026, 0x37753a3c0070028, 0x321fba440880026, 0xccfa4c01f0047, 0x2223a4c02d0047, 0x181c7a4c0280027, 0x27e6fa4c08d0026, 0x453a7a4c08e0026]
private def p241 : Array ℕ := #[0x59e83a4c0610027, 0x10d7a5400a0048, 0x376fa540150047, 0x16897a5401f0027, 0x2774ba540c30026, 0x93d3a5c00c0048, 0x1edffa5c0280026, 0x3a8f7a5c04c0027, 0x61493a5c0720026, 0xdbba6401b0047, 0x171ba640160048, 0x1f4fa6402d0047, 0x24e3a640180047, 0xe1ffa6402d0026, 0x13637a640240027, 0x1774ba640280026, 0x4443fa640700026, 0x2fe47a6c0af0026, 0x13a7400c00c9, 0xa9fa740150047, 0x1f477a7406a0026, 0x32743a7404b0026, 0x6824ba740610026, 0xba7c01000c8, 0x123a7c01b0088, 0x181ba7c0220048, 0x168fba7c0250026, 0x25397a7c0b80026, 0x2e9fba7c0390026, 0x5d9efa7c05b0027, 0xbcbe3a7c00c0027, 0x12afa840100047]
private def p242 : Array ℕ := #[0xfd7a8c0220047, 0x28ffa8c0280047, 0x2ab93a8c0420026, 0x4b6efa8c0870026, 0x13a3a940250047, 0x41363a9406a0026, 0x4fdffa940880026, 0x1435efa9400c0028, 0x139ba9c0280047, 0x21583a9c0240026, 0x3be0ba9c0460026, 0x40c3fa9c0540027, 0x4f6dba9c0810026, 0x57273a9c0700026, 0x14baa400a0068, 0xa8dfaa401f0026, 0x5a88faa407e0027, 0x14f7aac00a0047, 0x2597aac0250047, 0x21267aac02d0026, 0x228bfaac0420026, 0x3135baac0520026, 0x4fde7aac0870026, 0x542cfaac0630027, 0x21bbab400c0048, 0x328a7ab40390026, 0x1e8b3abc0250026, 0x29353abc0370026, 0x2b6dfabc07e0026, 0x27ac4007010a, 0x7f7ac40100048, 0xab3ac40150047]
private def p243 : Array ℕ := #[0xa8bfac40160026, 0x1f53fac40240026, 0x34c23ac405a0026, 0x3e88bac40700026, 0xcdbacc0340047, 0x13fa7acc01e0026, 0x36313acc0610026, 0x63183acc06a0026, 0x219bad40220047, 0x7e07ad40150026, 0x11353ad40160026, 0x2f6c3ad40460026, 0xfadc00a0109, 0x371c7adc0400026, 0x1353ae40420047, 0x212a7ae40360026, 0x30c07ae40370026, 0xc2faec01e0047, 0x1c1faec02a0047, 0x1895baec0450026, 0x3286faec0840026, 0x40be7af40a90026, 0xc1fafc0400047, 0x76c3afc00c0027, 0x126dbafc0160026, 0x19323afc0340026, 0x2fdb7afc0360026, 0x446efafc05a0027, 0x4a12bafc0600027, 0x95bb040100047, 0x1333b040130047, 0x2f17b0401b0048]
private def p244 : Array ℕ := #[0x44bd3b0408d0026, 0x3fb0c006010a, 0x8bfb140130047, 0x1acbb1402d0047, 0x931bb140220026, 0x1cbebb140370026, 0x2322fb1402d0026, 0xd3b1c00f0088, 0x12cbb1c0150047, 0x1285fb1c0160026, 0x212fbb1c0450026, 0x4d2cfb1c0640027, 0x57a63b1c0840026, 0x9a403b1c00a0028, 0x7bb240180088, 0x1287b240130047, 0x2b37b2401f0047, 0x2f673b240720027, 0x2cbb2c0150068, 0x1e87b2c02a0047, 0x1b67fb2c0610026, 0x2e117b2c0340026, 0x5fd57b2c04b0027, 0xbe7b3400a0068, 0x2627b340240048, 0xe2d3b340280026, 0x22837b340630026, 0x24bc3b340420026, 0x1f66bb3c08b0026, 0x37d6fb3c0600027, 0x253bb440250047, 0x1a113b440810026]
private def p245 : Array ℕ := #[0x22c87b4402d0026, 0x28bafb440360026, 0x2d2c7b440330026, 0x33a23b440520026, 0x3643fb440400027, 0x1e17b4c01e0047, 0x27883b4c0360027, 0x2f64bb4c0420026, 0xf663b5402d0026, 0x192cbb540250026, 0x25f53b540460027, 0xfcfb5c0100047, 0x12dbb5c01b0047, 0x42bafb5c0450026, 0xf8bb640250047, 0x233bb640160047, 0xfd6fb6401b0026, 0x12cbb6c0090048, 0x146fb6c00c0048, 0x1a73b6c02a0047, 0x240fb6c01e0047, 0x35297b6c04b0026, 0x3f61bb6c0600026, 0xfb7400a0109, 0xba7b740280047, 0x2b627b740310026, 0x3dbd3b740610026, 0x122fb7c01f0047, 0x23b9fb7c0790026, 0x30b6fb7c0520026, 0x404cfb7c0730026, 0x567bbb7c0700027]
private def p246 : Array ℕ := #[0x227e7b840280027, 0x2528fb8404b0026, 0x29abfb840370027, 0x5b0fbb840750026, 0x153b8c00c0089, 0x5cbbfb8c07e0027, 0x1d1fbb9402d0026, 0x5a083b9400a0027, 0x1a7b9c00c0068, 0x15287b9c04b0026, 0x1a0bbb9c0250026, 0x3b81fb9c0840026, 0x61693ba40720027, 0x13083fba400c0027, 0x18af83ba400f0027, 0x1d49a3ba40100027, 0x1777bac00f0047, 0x1d7bbac0250048, 0x367abbac0c70026, 0x58b17bac0750026, 0xa4fbb401e0047, 0x18b4fbb40330026, 0x5a207bb40700026, 0x135f7bbc0600026, 0x19c3bbbc0280026, 0x5cb03bbc0780027, 0x138bbc40220047, 0x14b43bc40150027, 0x19517bc401e0027, 0x22577bc40310026, 0x460f3bc40460026, 0x15b3bcc01e0047]
private def p247 : Array ℕ := #[0xe583bcc0180027, 0x10397bcc01b0026, 0x2124bbcc0330027, 0x2607fbcc04f0026, 0x1208bbd40400026, 0x25357bd407e0026, 0x27ce7bd402d0026, 0xb323bdc0150027, 0x1d753bdc0360026, 0xbbe40130109, 0x13bbec00a0067, 0x1534fbec0150027, 0x46bbbbec0520026, 0x14fbf40180067, 0xd57bf40280047, 0x1f63bf40220047, 0x2e27bf402a0048, 0x6793bf40100027, 0x8b1fbf40150026, 0x4fc9fbf409c0026, 0xb1fbfc00f0047, 0x183fbfc0280047, 0x50183bfc0540027, 0xb17c0402a0047, 0x3fdb7c0404b0026, 0x451efc040a60027, 0x122bc0c00f0047, 0x1c03c0c0370048, 0x34adbc0c0630026, 0x44acbc0c0750026, 0xb07c140150047, 0x5d0fc1400f0026]
private def p248 : Array ℕ := #[0x30ad7c140390026, 0x52727c1405b0026, 0x54653c140700026, 0x13bfc1c0390047, 0x251f7c1c02a0026, 0x351e7c1c09a0026, 0x4065fc1c06a0027, 0x478abc1c0400026, 0xc9bc240330047, 0x151ffc240280026, 0x338b7c240810026, 0x1bc9bc2c0250026, 0x140bc340130047, 0x4683c3400a0048, 0x1bc93c3401f0026, 0x411bbc3c09a0026, 0x4b53fc3c0720026, 0xbc93c4402a0026, 0x3222bc4402d0026, 0x4790fc4408e0026, 0x4fc4fc4406a0026, 0x11ebc4c01e0048, 0xb56fc4c0160026, 0x23557c4c0280026, 0x5809fc4c0700026, 0xefc5401f0088, 0x1148fc5401b0026, 0x275d7c540400026, 0x123c5c0130088, 0xa727c5c0340026, 0x116dfc5c0070049, 0xab7c6400a0048]
private def p249 : Array ℕ := #[0xa003c6400f0026, 0x4e6dbc640780027, 0x5ed5bc640720026, 0xcdfc6c00f0048, 0x1bb57c6c01e0026, 0x27c4fc6c0720026, 0x30a7fc6c0750027, 0x27c7400c0109, 0x15bc740130068, 0x11c3c7402d0047, 0x1fc4fc740360026, 0x2b527c740450026, 0x43c2bc7408b0026, 0xfdfc7c0090089, 0x8a97c7c01f0026, 0x223a7c7c0360026, 0xb23c840150047, 0x11b3c840180047, 0xe9b7c840130026, 0x282c7c840880026, 0x197c8c00f0088, 0x1007c8c01e0047, 0x1b51fc8c0790026, 0x2e1e7c8c0810026, 0x1d913fc8c00a0027, 0x163c9401e0088, 0x109fc9401b0047, 0x11193c9402d0026, 0x15fc7c940220027, 0x20a67c940250026, 0x2e6cbc9407e0026, 0x4bc03c940640026]
private def p250 : Array ℕ := #[0x7c9c00f0109, 0x908fc9c00a0048, 0x15187c9c02d0026, 0x1f50bc9c0520026, 0x5d757c9c0640026, 0x9fca40090068, 0x1193ca40150047, 0x148bca400f0047, 0x33c0bca406a0026, 0x4da6bca40750026, 0x2c7cac0090069, 0x16b3cac0220047, 0x5fbfcac01e0026, 0xb9fbcac0160026, 0x1fc17cac0240026, 0x2bc0bcac0250027, 0x39153cac0600026, 0x3bbfbcac09c0026, 0x58297cac05b0026, 0xa67cb40370047, 0x227cfcb40390027, 0x3a69fcb405b0027, 0x58a0fcb40810026, 0x394bcbc0250047, 0x11dffcbc0280026, 0x3243cc40130048, 0x17d1fcc40240026, 0x367ffcc40330026, 0x4912bcc40930026, 0x1dc3fccc0370027, 0x19bcd40150088, 0x3c0bcd40130026]
private def p251 : Array ℕ := #[0x126a7cd401f0026, 0x23b5fcd40640026, 0x3e67bcd40790026, 0x23a3cdc02d0047, 0x1df77cdc0220026, 0x29a7fcdc08d0026, 0x3a933cdc05a0026, 0xe83fce40150026, 0x1a68fce40250026, 0x40853ce404c0027, 0x42667ce40b40026, 0x9f7bcec0180026, 0xff2fcec01e0026, 0x2fbc7cec0540026, 0x162fcf400c0048, 0x15e4fcf40180027, 0x46653cf40570026, 0x4b487cf406a0026, 0x9133cfc0130026, 0x19f5bcfc0730026, 0x2a31fcfc0330026, 0x565afcfc0640026, 0x23d040100109, 0x276cbd040520026, 0x4dc63d040630026, 0x548abd0408b0027, 0xfbc7d0c01b0026, 0x2a76fd0c0450026, 0x408b7d0c09c0026, 0x57463d0c0840026, 0x1f5bd1402d0047, 0x2a997d140370026]
private def p252 : Array ℕ := #[0xefd1c0180088, 0x20f7d1c02a0048, 0x2f47bd1c0390026, 0x3942bd1c05a0026, 0x4a8e3d1c0630026, 0x1fd2400a00c9, 0x1f4bd240250047, 0x17ba7d240310026, 0x1b487d2401f0026, 0x2120bd240420026, 0x2c07fd240460026, 0x489afd2408e0026, 0x4bfd3d240750026, 0x110bd2c01f0047, 0x2e52fd2c0460026, 0x2fb87d2c0630026, 0x76bbd340130026, 0x1c9cbd340360026, 0x42617d3409d0026, 0x10fbd3c0340047, 0x7b9fd3c0130027, 0x1a637d3c01e0026, 0x1e48fd3c04c0026, 0x389a7d3c05a0026, 0x4985bd3c0640027, 0x15f17d440240026, 0x147d4c0100088, 0x154bd4c0250047, 0xbb8bd4c0180026, 0x12017d4c0070049, 0x36953d4c0840026, 0x465fbd4c0a90027]
private def p253 : Array ℕ := #[0x9c7d5400c0048, 0x11fbd540280047, 0xbb83d540150026, 0x150cfd5401e0026, 0x21efbd5402d0026, 0x32607d540520026, 0x137d5c00f0088, 0x16dfd5c02d0048, 0x325fd5c0250047, 0x8f2fd5c0130026, 0x23447d5c0810026, 0x28e83d5c0360027, 0x310abd5c0420026, 0x45db7d5c0520026, 0x169c3fd5c00a0027, 0x187bd640220047, 0x2627d6402d0047, 0xee4fd6402a0026, 0x1deefd640570026, 0x2c98bd6408d0026, 0x4206fd640420026, 0x1aa3d6c0310047, 0x3687d6c0100048, 0x25c23d6c0250027, 0x3fb37d6c06a0026, 0xa33d740100047, 0x137fd740240047, 0x49a3d7400f0026, 0x1a087d7401e0026, 0x20987d740330027, 0x15a7d7c0180047, 0x3ad7d7c01f0048]
private def p254 : Array ℕ := #[0x549d7d7c0780026, 0x10fd8400c0088, 0x158bd840180047, 0x1743d840250047, 0x17b47d8401b0026, 0x21093d840390027, 0x10abd8c0390047, 0x55bbd8c0160047, 0xc14fd8c00c0048, 0xfabbd8c00f0048, 0x113a7d8c0150026, 0x987d9400a0047, 0x165e3d940520026, 0x1e5d3d9c02d0026, 0x36a1bd9c05a0027, 0x850fda40160048, 0xbb33da401b0026, 0x2d067da40810026, 0xbe49fda400f0027, 0x14fdac0130088, 0xfffdac01b0047, 0x1cecbdac0360026, 0x1e6dbdac0240026, 0x29e9bdac02a0027, 0x373e3dac0630026, 0x1e5bbdb40340026, 0x31e8bdb40780027, 0x1567dbc01b0048, 0x162bdbc0090089, 0x1eb3dbc00a0048, 0x2a5a7dbc0310027, 0x2c933dbc0790026]
private def p255 : Array ℕ := #[0x45037dbc0870026, 0x504afdbc07e0026, 0x59023dbc0630027, 0x137dc400900c9, 0x19e93dc40220026, 0x20937dc40370026, 0x297f3dc40420026, 0x34667dc40400026, 0x1321bfdc400a0027, 0x94fdcc0130047, 0x21ebdcc01f0048, 0xd3a7dcc0150026, 0x15057dcc0180026, 0x22a8bdcc0540026, 0x2565fdcc02d0026, 0x2d2fbdcc0310027, 0x59c43dcc0790026, 0x5ffdd40160047, 0x1063dd40240047, 0x2413dd40090048, 0x13afbdd401f0027, 0x105bddc00f0048, 0x1f17de40340047, 0xb3d7de401b0026, 0xe253de40130027, 0x2a57fde404c0026, 0x2e1a7de409c0026, 0x3e56bde40840026, 0xc923dec0160027, 0x2f7bbdec0390026, 0x388f7dec0460026, 0x783df40160047]
private def p256 : Array ℕ := #[0x2550bdf40330027, 0x1383dfc0150047, 0x133b7dfc0160026, 0x16d9bdfc02a0026, 0x35007dfc0460026, 0x3ff07dfc04b0027, 0x3697e0400f0047, 0xf197e040100026, 0x3e0c00a020a, 0x102be0c0070048, 0x2f73e0c0160047, 0xfac7e0c0240026, 0x35457e0c04b0026, 0x39917e0c0450026, 0x408cfe0c0af0026, 0x4ab3be0c06a0026, 0x33e14009010a, 0x907e140160047, 0x12567e140150026, 0x107e1c00900c9, 0x8ffe1c01f0047, 0x212be1c0250047, 0x15ecbe1c0220026, 0x1b907e1c0370026, 0x171be240100047, 0x3057e2401e0047, 0x54b7be2404f0026, 0x5806be240870026, 0x25933e2c0460026, 0xf77e340180047, 0x3c707e340780026, 0x1afe3c0160088]
private def p257 : Array ℕ := #[0x1612be3c0180026, 0x248bbe3c04b0026, 0x4926fe3c05b0026, 0x534dbe3c0750026, 0x108c7e440130026, 0x1592be440280027, 0x3bbe4c0130088, 0x118fe4c0160047, 0xebc3e4c0240026, 0x15e0fe4c0610026, 0x34fb7e4c0450026, 0x41de3e4c0600026, 0x108b7e5401e0026, 0x1a51fe540450026, 0x248a3e540330026, 0x3b07be5405b0026, 0x10f3e5c0310047, 0x2043e5c0280047, 0xfa77e5c0100027, 0x28897e5c06a0026, 0x2fe6400700c9, 0x13093e6401e0026, 0x31ddbe640420026, 0x38f9be640540026, 0x4fa2fe640640026, 0x13577e6c0220026, 0x18fb3e6c0280026, 0x38877e6c04c0026, 0x4cddbe6c0720026, 0x2e3be740220047, 0x13a5be7402d0026, 0x30877e7408b0026]
private def p258 : Array ℕ := #[0x564c3e740600027, 0x6be7c0150088, 0x2ffe7c00f0088, 0xfbbe7c0130048, 0x30a9fe7c04f0026, 0x1b3e840100088, 0x8fabe840160027, 0x43a1be8404f0026, 0xe7e8c01e0088, 0x2dfe8c00700ca, 0x4c5fe8c00c0026, 0x2fa27e8c0600026, 0x61e87e8c0750026, 0x11abe940100047, 0x1b1fe940250047, 0x24f7e9401e0047, 0x31117e940a60026, 0xc2cbfe9400a0027, 0xf9be9c00c0047, 0x2cc97e9c02a0026, 0x424afe9c0880026, 0x55d7fe9c0780026, 0x877ea40150047, 0xcf87ea40100026, 0x19d0beac01b0026, 0x4649beac0630026, 0xb5f3feac00a0027, 0xb73eb400a0047, 0xf533eb401f0026, 0x24537eb40370026, 0x360cfeb40420026, 0x2187ebc0280047]
private def p259 : Array ℕ := #[0x26d7ebc0310047, 0x1484bebc05b0026, 0x2cf4febc0450027, 0xdd9fec40130026, 0x279f7ec40730026, 0x2e63fec40450026, 0xa7ecc00900c9, 0x1f47ecc01e0047, 0x1762becc01b0026, 0x2b9ebecc0370026, 0x532a7ecc0840026, 0xc1bed40310047, 0x170bed40280047, 0xb2e7ed40100027, 0xe4abed401e0026, 0x1cf47ed406a0026, 0x2f77edc0220047, 0xc833edc01e0026, 0x179efedc0360026, 0x19e07edc0340026, 0xe96a7edc00c0027, 0x17ee400f0109, 0x2f2b3ee40640026, 0xa497eec0100026, 0x38f13eec0c90026, 0x3dd47eec0790026, 0x21bfef40160047, 0x27dfef401b0048, 0x28f1bef40450026, 0x13bdbefc01b0026, 0x2e463efc04f0026, 0x1a46ff0401f0026]
private def p260 : Array ℕ := #[0x55d17f040720026, 0x174bf0c0160047, 0x2623f0c0310047, 0x138bff0c0240026, 0xf23f1401f0047, 0x1527f140220047, 0x1c7ebf140280027, 0x437e7f140540026, 0xfea3f1c0180026, 0x5638ff1c0810026, 0x77f24009010a, 0xf13f240250047, 0x1f283f240370026, 0x2727bf2404f0026, 0x35d17f240be0026, 0x75bbff2400a0027, 0x79a7f340100026, 0x33c37f340540026, 0x52407f340730026, 0x983f3c0100047, 0x181ff3c01f0047, 0xee1bf3c01b0026, 0x347abf3c0640026, 0x3e413f3c0810026, 0x4b23ff3c08d0026, 0x554bff3c0730026, 0x20fff440220047, 0x14133f4402a0026, 0x1503f4c0220047, 0x1bb7f4c01f0047, 0x24ec7f4c0310026, 0x4a3f7f4c0520026]
private def p261 : Array ℕ := #[0x5b21ff4c0780026, 0x1b667f5401f0026, 0x2b963f540520026, 0x2dceff540400027, 0x39883f540730026, 0x41cdbf540870026, 0x7bff5c0180047, 0xb07f5c0130047, 0x412bf5c0240048, 0xb97bf5c0220026, 0x1c82ff5c0250026, 0x25e93f5c0390026, 0x9e7f640240047, 0x2323ff640340026, 0x27957f640540026, 0x33603f6404f0026, 0x50767f640880026, 0x13dff6c0150047, 0x13963f6c0160026, 0x17243f6c01b0027, 0x2ce9ff6c08e0026, 0x31cd3f6c0f60026, 0xaa13f7401b0026, 0x18eabf7404f0026, 0x2c77bf740810026, 0x4aebff7400a0027, 0x187f7c00a0089, 0x16dbf7c00f0047, 0x20c7f7c01f0048, 0x4eb7f7c0100026, 0x1dbbff7c0340026, 0x217e7f7c0540026]
private def p262 : Array ℕ := #[0x44157f7c0880026, 0x5bc53f7c0630027, 0x61c93f7c0720026, 0x1322ff840280026, 0x21ccbf840340027, 0x385bbf8408d0026, 0x3a3cff840720026, 0x893f8c0130047, 0x2a17f8c01f0047, 0x299fff8c0310027, 0x16ff940100067, 0x20e83f940370026, 0xeff9c01e0088, 0x23eff9c0330047, 0x11cc3f9c04f0026, 0x14653f9c0180026, 0x3583ff9c00a0027, 0x12f3fa402d0047, 0x1efbfa40250047, 0x21e4ffa40360026, 0x4ce47fa40870026, 0xe8bfac00f0047, 0x14aa3fac0150026, 0x35c8ffac09a0026, 0x19fffb40280047, 0x39a7bfb40570026, 0x40f5bfb409d0026, 0x54e2ffb40700026, 0x14e67fbc0390026, 0x163bbfbc0220026, 0x2cf67fbc0400026, 0x36ebfc40250048]
private def p263 : Array ℕ := #[0x1e3abfc40180027, 0x17fcc00f0109, 0x19457fcc0280026, 0x2c723fcc09d0026, 0x3652ffcc0460026, 0x17fd4009018a, 0x1fe3fd40220047, 0xdc8ffd400c0027, 0x178bffd400a0048, 0x506f7fd40700027, 0x1c93fdc02d0047, 0x5343fdc00f0026, 0x1ce3ffdc0240026, 0x3070ffdc0b10026, 0x4b82ffdc0700026, 0x1f906ffdc00c0027, 0x15bfe40100088, 0xefbffe400a0048, 0x36ba7fe40420026, 0x474e3fe40610027, 0x50e03fe405a0027, 0x184bfec01b0047, 0xf8e7fec0160026, 0x18fd7fec02d0026, 0x20223fec0220027, 0x20e2bfec0400026, 0x39c4bfec05a0027, 0x43197fec08b0026, 0x43d9ffec07e0026, 0x213ff400f0088, 0x2f3f3ffc0310026, 0x338b3ffc0520026]
private def p264 : Array ℕ := #[0x386e7ffc0420026, 0x4b013ffc0460026, 0x634afffc0630026]
def atRow (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 132 then (if j < 66 then (if j < 33 then (if j < 16 then (if j < 8 then (if j < 4 then (if j < 2 then (if j < 1 then p0 else p1) else (if j < 3 then p2 else p3)) else (if j < 6 then (if j < 5 then p4 else p5) else (if j < 7 then p6 else p7))) else (if j < 12 then (if j < 10 then (if j < 9 then p8 else p9) else (if j < 11 then p10 else p11)) else (if j < 14 then (if j < 13 then p12 else p13) else (if j < 15 then p14 else p15)))) else (if j < 24 then (if j < 20 then (if j < 18 then (if j < 17 then p16 else p17) else (if j < 19 then p18 else p19)) else (if j < 22 then (if j < 21 then p20 else p21) else (if j < 23 then p22 else p23))) else (if j < 28 then (if j < 26 then (if j < 25 then p24 else p25) else (if j < 27 then p26 else p27)) else (if j < 30 then (if j < 29 then p28 else p29) else (if j < 31 then p30 else (if j < 32 then p31 else p32)))))) else (if j < 49 then (if j < 41 then (if j < 37 then (if j < 35 then (if j < 34 then p33 else p34) else (if j < 36 then p35 else p36)) else (if j < 39 then (if j < 38 then p37 else p38) else (if j < 40 then p39 else p40))) else (if j < 45 then (if j < 43 then (if j < 42 then p41 else p42) else (if j < 44 then p43 else p44)) else (if j < 47 then (if j < 46 then p45 else p46) else (if j < 48 then p47 else p48)))) else (if j < 57 then (if j < 53 then (if j < 51 then (if j < 50 then p49 else p50) else (if j < 52 then p51 else p52)) else (if j < 55 then (if j < 54 then p53 else p54) else (if j < 56 then p55 else p56))) else (if j < 61 then (if j < 59 then (if j < 58 then p57 else p58) else (if j < 60 then p59 else p60)) else (if j < 63 then (if j < 62 then p61 else p62) else (if j < 64 then p63 else (if j < 65 then p64 else p65))))))) else (if j < 99 then (if j < 82 then (if j < 74 then (if j < 70 then (if j < 68 then (if j < 67 then p66 else p67) else (if j < 69 then p68 else p69)) else (if j < 72 then (if j < 71 then p70 else p71) else (if j < 73 then p72 else p73))) else (if j < 78 then (if j < 76 then (if j < 75 then p74 else p75) else (if j < 77 then p76 else p77)) else (if j < 80 then (if j < 79 then p78 else p79) else (if j < 81 then p80 else p81)))) else (if j < 90 then (if j < 86 then (if j < 84 then (if j < 83 then p82 else p83) else (if j < 85 then p84 else p85)) else (if j < 88 then (if j < 87 then p86 else p87) else (if j < 89 then p88 else p89))) else (if j < 94 then (if j < 92 then (if j < 91 then p90 else p91) else (if j < 93 then p92 else p93)) else (if j < 96 then (if j < 95 then p94 else p95) else (if j < 97 then p96 else (if j < 98 then p97 else p98)))))) else (if j < 115 then (if j < 107 then (if j < 103 then (if j < 101 then (if j < 100 then p99 else p100) else (if j < 102 then p101 else p102)) else (if j < 105 then (if j < 104 then p103 else p104) else (if j < 106 then p105 else p106))) else (if j < 111 then (if j < 109 then (if j < 108 then p107 else p108) else (if j < 110 then p109 else p110)) else (if j < 113 then (if j < 112 then p111 else p112) else (if j < 114 then p113 else p114)))) else (if j < 123 then (if j < 119 then (if j < 117 then (if j < 116 then p115 else p116) else (if j < 118 then p117 else p118)) else (if j < 121 then (if j < 120 then p119 else p120) else (if j < 122 then p121 else p122))) else (if j < 127 then (if j < 125 then (if j < 124 then p123 else p124) else (if j < 126 then p125 else p126)) else (if j < 129 then (if j < 128 then p127 else p128) else (if j < 130 then p129 else (if j < 131 then p130 else p131)))))))) else (if j < 198 then (if j < 165 then (if j < 148 then (if j < 140 then (if j < 136 then (if j < 134 then (if j < 133 then p132 else p133) else (if j < 135 then p134 else p135)) else (if j < 138 then (if j < 137 then p136 else p137) else (if j < 139 then p138 else p139))) else (if j < 144 then (if j < 142 then (if j < 141 then p140 else p141) else (if j < 143 then p142 else p143)) else (if j < 146 then (if j < 145 then p144 else p145) else (if j < 147 then p146 else p147)))) else (if j < 156 then (if j < 152 then (if j < 150 then (if j < 149 then p148 else p149) else (if j < 151 then p150 else p151)) else (if j < 154 then (if j < 153 then p152 else p153) else (if j < 155 then p154 else p155))) else (if j < 160 then (if j < 158 then (if j < 157 then p156 else p157) else (if j < 159 then p158 else p159)) else (if j < 162 then (if j < 161 then p160 else p161) else (if j < 163 then p162 else (if j < 164 then p163 else p164)))))) else (if j < 181 then (if j < 173 then (if j < 169 then (if j < 167 then (if j < 166 then p165 else p166) else (if j < 168 then p167 else p168)) else (if j < 171 then (if j < 170 then p169 else p170) else (if j < 172 then p171 else p172))) else (if j < 177 then (if j < 175 then (if j < 174 then p173 else p174) else (if j < 176 then p175 else p176)) else (if j < 179 then (if j < 178 then p177 else p178) else (if j < 180 then p179 else p180)))) else (if j < 189 then (if j < 185 then (if j < 183 then (if j < 182 then p181 else p182) else (if j < 184 then p183 else p184)) else (if j < 187 then (if j < 186 then p185 else p186) else (if j < 188 then p187 else p188))) else (if j < 193 then (if j < 191 then (if j < 190 then p189 else p190) else (if j < 192 then p191 else p192)) else (if j < 195 then (if j < 194 then p193 else p194) else (if j < 196 then p195 else (if j < 197 then p196 else p197))))))) else (if j < 231 then (if j < 214 then (if j < 206 then (if j < 202 then (if j < 200 then (if j < 199 then p198 else p199) else (if j < 201 then p200 else p201)) else (if j < 204 then (if j < 203 then p202 else p203) else (if j < 205 then p204 else p205))) else (if j < 210 then (if j < 208 then (if j < 207 then p206 else p207) else (if j < 209 then p208 else p209)) else (if j < 212 then (if j < 211 then p210 else p211) else (if j < 213 then p212 else p213)))) else (if j < 222 then (if j < 218 then (if j < 216 then (if j < 215 then p214 else p215) else (if j < 217 then p216 else p217)) else (if j < 220 then (if j < 219 then p218 else p219) else (if j < 221 then p220 else p221))) else (if j < 226 then (if j < 224 then (if j < 223 then p222 else p223) else (if j < 225 then p224 else p225)) else (if j < 228 then (if j < 227 then p226 else p227) else (if j < 229 then p228 else (if j < 230 then p229 else p230)))))) else (if j < 248 then (if j < 239 then (if j < 235 then (if j < 233 then (if j < 232 then p231 else p232) else (if j < 234 then p233 else p234)) else (if j < 237 then (if j < 236 then p235 else p236) else (if j < 238 then p237 else p238))) else (if j < 243 then (if j < 241 then (if j < 240 then p239 else p240) else (if j < 242 then p241 else p242)) else (if j < 245 then (if j < 244 then p243 else p244) else (if j < 246 then p245 else (if j < 247 then p246 else p247))))) else (if j < 256 then (if j < 252 then (if j < 250 then (if j < 249 then p248 else p249) else (if j < 251 then p250 else p251)) else (if j < 254 then (if j < 253 then p252 else p253) else (if j < 255 then p254 else p255))) else (if j < 260 then (if j < 258 then (if j < 257 then p256 else p257) else (if j < 259 then p258 else p259)) else (if j < 262 then (if j < 261 then p260 else p261) else (if j < 263 then p262 else (if j < 264 then p263 else p264))))))))))[i%32]?.getD 0
private def offset0 : Array ℕ := #[0xb000b000700070004000400000000, 0x1b001b001900190017001700110011, 0x2e002e002a002a00240024001d001d, 0x400040003d003d00350035002f002f, 0x530053004e004e0048004800440044, 0x5c005c005800580056005600560056, 0x6a006a0064006400610061005d005d, 0x7900790074007400730073006f006f, 0x8d008d0087008700820082007d007d, 0x9c009c009600960094009400910091, 0xb000b000a900a900a500a500a200a2, 0xbf00bf00bc00bc00b800b800b500b5, 0xd400d400cf00cf00cc00cc00c600c6, 0xe400e400df00df00db00db00d900d9, 0xf600f600f000f000ec00ec00e700e7, 0x10d010d010701070101010100fc00fc, 0x11f011f011601160113011301100110, 0x1310131012e012e0128012801260126, 0x1400140013b013b0138013801330133, 0x14d014d014901490148014801420142, 0x1620162015e015e015c015c01510151, 0x176017601740174016b016b01650165, 0x1840184017f017f017b017b01770177, 0x1940194018c018c0187018701860186, 0x1a901a901a301a301a001a0019b019b, 0x1b801b801b301b301ae01ae01ab01ab, 0x1cb01cb01c801c801c101c101bc01bc, 0x1df01df01dd01dd01d801d801d001d0, 0x1f301f301ef01ef01e901e901e301e3, 0x20a020a0204020401fd01fd01f701f7, 0x21602160213021302120212020e020e, 0x22c022c0227022702200220021a021a]
private def offset1 : Array ℕ := #[0x2420242023c023c0239023902310231, 0x2510251024d024d0249024902450245, 0x25d025d025a025a0258025802560256, 0x26f026f026c026c0267026702620262, 0x2810281027b027b0277027702740274, 0x2900290028b028b0289028902840284, 0x2a602a602a002a00299029902940294, 0x2bb02bb02b802b802b102b102aa02aa, 0x2ce02ce02ca02ca02c702c702c202c2, 0x2e802e802e102e102db02db02d402d4, 0x2f402f402f302f302f002f002ea02ea, 0x301030102fd02fd02f802f802f502f5, 0x317031703100310030d030d03060306, 0x326032603240324031e031e03190319, 0x33903390336033603320332032a032a, 0x34703470344034403400340033d033d, 0x358035803540354034f034f034a034a, 0x367036703620362035e035e035b035b, 0x37b037b03750375036f036f036b036b, 0x386038603820382037e037e037b037b, 0x397039703910391038e038e03890389, 0x3ae03ae03aa03aa03a303a3039e039e, 0x3b803b803b503b503b403b403b103b1, 0x3cc03cc03c803c803c303c303be03be, 0x3d803d803d503d503d303d303d003d0, 0x3e603e603e503e503e303e303dd03dd, 0x3f603f603f103f103ee03ee03ea03ea, 0x40a040a040704070400040003fb03fb, 0x41e041e04160416040f040f040c040c, 0x42d042d042904290426042604230423, 0x4400440043804380433043304320432, 0x4530453044d044d0448044804450445]
private def offset2 : Array ℕ := #[0x461046104600460045b045b04570457, 0x476047604740474046d046d04650465, 0x486048604820482047f047f047a047a, 0x492049204900490048c048c048c048c, 0x4a404a404a204a2049c049c04960496, 0x4b204b204ae04ae04a904a904a604a6, 0x4c304c304bf04bf04ba04ba04b604b6, 0x4d304d304ce04ce04cb04cb04c804c8, 0x4e404e404dd04dd04db04db04d604d6, 0x4f004f004eb04eb04e804e804e504e5, 0x4f904f904f704f704f404f404f304f3, 0x5070507050405040500050004fe04fe, 0x51305130510051005100510050d050d, 0x5230523051f051f051a051a05170517, 0x535053505310531052d052d05290529, 0x53f053f053b053b053a053a05390539, 0x54d054d054c054c054a054a05440544, 0x55d055d055a055a0559055905520552, 0x56d056d056a056a0566056605630563, 0x5800580057d057d0579057905740574, 0x58e058e058d058d058c058c05880588, 0x59f059f059c059c0599059905950595, 0x5ae05ae05ac05ac05a805a805a305a3, 0x5b905b905b605b605b405b405af05af, 0x5ca05ca05c605c605c305c305bd05bd, 0x5dc05dc05d405d405d105d105ce05ce, 0x5e905e905e405e405e205e205df05df, 0x5fc05fc05f905f905f205f205ec05ec, 0x60c060c060906090602060205fe05fe, 0x61706170615061506100610060e060e, 0x6210621061f061f061d061d06170617, 0x6340634063006300629062906280628]
private def offset3 : Array ℕ := #[0x648064806430643063c063c06370637, 0x655065506510651064e064e064b064b, 0x664066406620662065f065f065b065b, 0x676067606720672066d066d06670667, 0x684068406800680067d067d06790679, 0x6940694068e068e068a068a06870687, 0x6a306a3069c069c0698069806960696, 0x6b606b606b106b106ac06ac06a706a7, 0x6c406c406bf06bf06bc06bc06ba06ba, 0x6d406d406d206d206ce06ce06c806c8, 0x6eb06eb06e806e806e106e106da06da, 0x6f906f906f506f506f206f206ef06ef, 0x70607060700070006fd06fd06fb06fb, 0x71507150712071207100710070c070c, 0x726072607210721071d071d07180718, 0x735073507310731072e072e072b072b, 0x74d074d0749074907430743073d073d, 0x75f075f075c075c07550755074f074f, 0x76d076d076907690765076507610761, 0x7790779077707770774077407700770, 0x785078507820782077f077f077c077c, 0x7940794078e078e078e078e078b078b, 0x79f079f079c079c079b079b07990799, 0x7b107b107ab07ab07a607a607a307a3, 0x7bf07bf07be07be07b907b907b607b6, 0x7d307d307cd07cd07c907c907c407c4, 0x7e007e007df07df07da07da07d607d6, 0x7f107f107ed07ed07e907e907e307e3, 0x80408040802080207ff07ff07f707f7, 0x8150815080f080f0809080908060806, 0x825082508200820081d081d08190819, 0x83b083b0836083608310831082c082c]
private def offset4 : Array ℕ := #[0x84608460845084508420842083d083d, 0x85d085d0856085608500850084d084d, 0x879087908750875086d086d08630863, 0x88908890887088708800880087c087c, 0x89d089d089c089c0892089208900890, 0x8ac08ac08a908a908a708a708a308a3, 0x8bf08bf08bb08bb08b608b608b108b1, 0x8d008d008cc08cc08c808c808c508c5, 0x8dc08dc08da08da08d408d408d208d2, 0x8ee08ee08ea08ea08e308e308e008e0, 0x8fe08fe08fb08fb08f508f508ef08ef, 0x90c090c090809080905090509000900, 0x91c091c0916091609120912090e090e, 0x9280928092609260923092309210921, 0x93e093e093a093a09330933092c092c, 0x94c094c094a094a0945094509440944, 0x95e095e0958095809500950094f094f, 0x96d096d096909690965096509610961, 0x97c097c097909790975097509700970, 0x9870987098409840980098009800980, 0x99809980994099409900990098b098b, 0x9a709a709a209a209a009a0099a099a, 0x9b909b909b309b309af09af09ac09ac, 0x9cd09cd09c809c809c309c309be09be, 0x9e309e309e009e009db09db09d309d3, 0x9f709f709f209f209ed09ed09e809e8, 0xa0a0a0a0a050a050a010a0109fd09fd, 0xa1d0a1d0a150a150a110a110a0e0a0e, 0xa320a320a2a0a2a0a250a250a230a23, 0xa480a480a440a440a3d0a3d0a360a36, 0xa580a580a540a540a500a500a4b0a4b, 0xa680a680a660a660a640a640a5f0a5f]
private def offset5 : Array ℕ := #[0xa740a740a720a720a6f0a6f0a6b0a6b, 0xa810a810a7e0a7e0a7b0a7b0a770a77, 0xa900a900a8d0a8d0a880a880a830a83, 0xa9f0a9f0a9a0a9a0a950a950a940a94, 0xaad0aad0aab0aab0aa90aa90aa20aa2, 0xac10ac10aba0aba0ab60ab60ab00ab0, 0xad20ad20ad00ad00acb0acb0ac40ac4, 0xae10ae10adf0adf0ada0ada0ad70ad7, 0xaf40af40af10af10aec0aec0ae70ae7, 0xb090b090b040b040b000b000afb0afb, 0xb190b190b160b160b120b120b0b0b0b, 0xb2c0b2c0b250b250b200b200b1d0b1d, 0xb460b460b3f0b3f0b370b370b320b32, 0xb510b510b4c0b4c0b4a0b4a0b470b47, 0xb610b610b5b0b5b0b590b590b530b53, 0xb700b700b6b0b6b0b680b680b670b67, 0xb850b850b7e0b7e0b790b790b760b76, 0xb980b980b920b920b8c0b8c0b880b88, 0xba80ba80ba40ba40b9f0b9f0b9b0b9b, 0xbb60bb60bb30bb30bb10bb10bab0bab, 0xbca0bca0bc40bc40bbe0bbe0bb90bb9, 0xbd80bd80bd50bd50bd00bd00bcd0bcd, 0xbe60be60be40be40bde0bde0bdb0bdb, 0xbfa0bfa0bf20bf20bf10bf10beb0beb, 0xc0b0c0b0c050c050c010c010bfd0bfd, 0xc190c190c150c150c0f0c0f0c0b0c0b, 0xc280c280c240c240c210c210c1c0c1c, 0xc3c0c3c0c370c370c340c340c2d0c2d, 0xc4a0c4a0c470c470c450c450c410c41, 0xc590c590c550c550c520c520c4f0c4f, 0xc680c680c650c650c610c610c5e0c5e, 0xc760c760c730c730c6f0c6f0c6a0c6a]
private def offset6 : Array ℕ := #[0xc880c880c830c830c7d0c7d0c7a0c7a, 0xc960c960c910c910c8d0c8d0c890c89, 0xc9c0c9c0c9b0c9b0c980c980c980c98, 0xcb10cb10ca90ca90ca60ca60ca00ca0, 0xcc30cc30cbc0cbc0cba0cba0cb40cb4, 0xcd50cd50cd00cd00ccb0ccb0cc80cc8, 0xce30ce30ce10ce10cdd0cdd0cd90cd9, 0xcf50cf50cef0cef0ce90ce90ce60ce6, 0xd0b0d0b0d050d050d000d000cf90cf9, 0xd1a0d1a0d150d150d120d120d0f0d0f, 0xd2e0d2e0d2c0d2c0d250d250d1f0d1f, 0xd440d440d400d400d390d390d340d34, 0xd520d520d4d0d4d0d4a0d4a0d460d46, 0xd5f0d5f0d5e0d5e0d590d590d560d56, 0xd6f0d6f0d6a0d6a0d680d680d620d62, 0xd7d0d7d0d760d760d730d730d710d71, 0xd910d910d8c0d8c0d850d850d810d81, 0xda40da40d9c0d9c0d970d970d940d94, 0xdb60db60db10db10dac0dac0da60da6, 0xdc50dc50dc20dc20dbd0dbd0dba0dba, 0xdd60dd60dd00dd00dca0dca0dc60dc6, 0xde80de80de50de50ddd0ddd0dd80dd8, 0xdf90df90df30df30dee0dee0deb0deb, 0xe050e050e000e000dfd0dfd0dfb0dfb, 0xe150e150e120e120e0e0e0e0e090e09, 0xe240e240e220e220e1f0e1f0e190e19, 0xe390e390e330e330e2f0e2f0e2b0e2b, 0xe470e470e430e430e3d0e3d0e3c0e3c, 0xe4f0e4f0e4e0e4e0e4b0e4b0e4a0e4a, 0xe620e620e5e0e5e0e560e560e540e54, 0xe740e740e720e720e700e700e680e68, 0xe850e850e830e830e7d0e7d0e770e77]
private def offset7 : Array ℕ := #[0xe950e950e8f0e8f0e8d0e8d0e8b0e8b, 0xea60ea60ea10ea10e9d0e9d0e990e99, 0xeb30eb30eb10eb10eae0eae0eab0eab, 0xec50ec50ec10ec10ebe0ebe0eb90eb9, 0xed00ed00ecf0ecf0ecb0ecb0ec80ec8, 0xed80ed80ed60ed60ed50ed50ed30ed3, 0xee00ee00edd0edd0edd0edd0edb0edb, 0xeef0eef0ee80ee80ee50ee50ee20ee2, 0xefd0efd0efa0efa0ef50ef50ef30ef3, 0xf110f110f0a0f0a0f050f050f000f00, 0xf210f210f1c0f1c0f180f180f150f15, 0xf360f360f300f300f280f280f240f24, 0xf400f400f3d0f3d0f3a0f3a0f380f38, 0xf500f500f4c0f4c0f480f480f440f44, 0xf5b0f5b0f570f570f550f550f510f51, 0xf700f700f6a0f6a0f650f650f610f61, 0xf860f860f7c0f7c0f780f780f730f73, 0xf970f970f930f930f8f0f8f0f890f89, 0xfaf0faf0fa70fa70fa30fa30f9b0f9b, 0xfbf0fbf0fbb0fbb0fb80fb80fb60fb6, 0xfcb0fcb0fc80fc80fc20fc20fc20fc2, 0xfdd0fdd0fd60fd60fd30fd30fce0fce, 0xfea0fea0fe60fe60fe40fe40fe00fe0, 0xffe0ffe0ff70ff70ff30ff30fef0fef, 0x100b100b100710071005100510001000, 0x101a101a1017101710121012100d100d, 0x102b102b1026102610231023101f101f, 0x10401040103a103a10351035102e102e, 0x1056105610521052104b104b10451045, 0x106d106d10661066105f105f105a105a, 0x107f107f107c107c1077107710741074, 0x108e108e108a108a1089108910841084]
private def offset8 : Array ℕ := #[0x10a010a0109a109a1095109510911091, 0x10b210b210ab10ab10a810a810a310a3, 0x10cb10cb10c310c310be10be10b710b7, 0x10d810d810d610d610d310d310cf10cf, 0x10ea10ea10e710e710e210e210db10db, 0x10fb10fb10f610f610f010f010ec10ec, 0x110b110b110711071105110511011101, 0x111e111e1119111911151115110e110e, 0x112c112c112711271123112311211121, 0x114211421138113811341134112f112f, 0x114c114c114911491147114711451145, 0x115611561155115511541154114f114f, 0x1169116911651165115f115f11591159, 0x117e117e117911791176117611701170, 0x11931193118b118b1187118711821182, 0x11a311a3119e119e1198119811971197, 0x11ad11ad11aa11aa11a711a711a611a6, 0x11bf11bf11bc11bc11b811b811b311b3, 0x11cd11cd11ca11ca11c611c611c311c3, 0x11e811e811e111e111db11db11d511d5, 0x11f811f811f211f211f011f011ed11ed, 0x120d120d120812081201120111fb11fb, 0x12231223121e121e1216121612121212, 0x12351235123212321230123012291229, 0x1249124912441244123e123e12391239, 0x125a125a1254125412521252124d124d, 0x126a126a1264126412601260125f125f, 0x127e127e127b127b1277127712721272, 0x12901290128b128b1289128912811281, 0x12a212a2129e129e129a129a12961296, 0x12b012b012ae12ae12ac12ac12a812a8, 0x12bd12bd12b912b912b612b612b312b3]
private def offset9 : Array ℕ := #[0x12cb12cb12c912c912c412c412c212c2, 0x12d912d912d312d312d212d212d012d0, 0x12eb12eb12e812e812e212e212dd12dd, 0x12f812f812f512f512f212f212ef12ef, 0x13091309130613061303130312fd12fd, 0x131b131b1315131513121312130d130d, 0x132b132b132613261324132413211321, 0x133d133d133813381334133413301330, 0x13501350134c134c1348134813401340, 0x135d135d135c135c1358135813541354, 0x13711371137013701369136913631363, 0x137e137e137c137c1379137913751375, 0x138b138b138913891385138513821382, 0x139a139a1398139813921392138d138d, 0x13a813a813a413a413a013a0139e139e, 0x13b213b213b013b013af13af13ab13ab, 0x13c213c213be13be13ba13ba13b413b4, 0x13cf13cf13cc13cc13c913c913c813c8, 0x13e113e113dd13dd13da13da13d513d5, 0x13f213f213ee13ee13ea13ea13e413e4, 0x13ff13ff13fe13fe13fa13fa13f513f5, 0x140c140c140714071404140414021402, 0x141a141a141514151413141314101410, 0x142814281421142114201420141f141f, 0x143a143a1435143514311431142d142d, 0x144c144c144a144a14451445143f143f, 0x145d145d145914591457145714511451, 0x146d146d146a146a1465146514611461, 0x147d147d147914791476147614721472, 0x148e148e148c148c1486148614821482, 0x149d149d149614961494149414911491, 0x14b014b014ad14ad14a914a914a114a1]
private def offset10 : Array ℕ := #[0x14be14be14bd14bd14b814b814b514b5, 0x14cf14cf14c914c914c414c414c114c1, 0x14e214e214da14da14d614d614d214d2, 0x14f114f114ec14ec14eb14eb14e614e6, 0x150415041501150114fa14fa14f614f6, 0x151715171512151215101510150b150b, 0x1529152915241524151f151f151c151c, 0x153a153a1536153615311531152b152b, 0x154815481546154615431543153f153f, 0x1558155815511551154d154d15491549, 0x156b156b1565156515611561155c155c, 0x157b157b1578157815741574156e156e, 0x158d158d1586158615801580157e157e, 0x15a115a1159d159d1599159915951595, 0x15b315b315ad15ad15ab15ab15a615a6, 0x15bf15bf15be15be15ba15ba15b615b6, 0x15d315d315cf15cf15c915c915c515c5, 0x15e515e515de15de15dc15dc15d615d6, 0x15fd15fd15f915f915f515f515ed15ed, 0x16131613160d160d160a160a16001600, 0x16231623161f161f161d161d16171617, 0x1639163916371637162f162f16281628, 0x164f164f1649164916461646163e163e, 0x16641664165f165f165a165a16551655, 0x1678167816731673166e166e166b166b, 0x168816881684168416811681167e167e, 0x1694169416901690168c168c16891689, 0x16a916a916a316a3169c169c16971697, 0x16b316b316af16af16aa16aa16a916a9, 0x16c616c616c216c216bb16bb16b616b6, 0x16dd16dd16d516d516cf16cf16ce16ce, 0x16ec16ec16e716e716e116e116e116e1]
private def offset11 : Array ℕ := #[0x16fd16fd16f716f716f116f116ee16ee, 0x170c170c170817081705170517001700, 0x171a171a171717171713171317111711, 0x172d172d1725172517211721171e171e, 0x173c173c173917391737173717331733, 0x174a174a1745174517421742173f173f, 0x1758175817541754174f174f174d174d, 0x1763176317601760175e175e175b175b, 0x17721772176f176f176b176b17681768, 0x17801780177f177f177a177a17771777, 0x17891789178517851785178517821782, 0x179a179a17921792178e178e178a178a, 0x17a717a717a217a217a017a0179c179c, 0x17b217b217af17af17ae17ae17ab17ab, 0x17c617c617c217c217bd17bd17b717b7, 0x17d417d417cf17cf17cd17cd17c917c9, 0x17e317e317e017e017da17da17d617d6, 0x17f117f117ee17ee17e917e917e817e8, 0x180e180e180818081800180017f717f7, 0x18231823181d181d1819181918141814, 0x18311831182e182e182a182a18251825, 0x18401840183c183c1839183918351835, 0x18511851184d184d1848184818431843, 0x18621862185e185e1858185818541854, 0x18741874186f186f186c186c18651865, 0x1888188818821882187f187f187c187c, 0x18941894188f188f188d188d188a188a, 0x18a418a418a118a1189d189d18971897, 0x18b518b518b018b018ad18ad18a918a9, 0x18c618c618c218c218be18be18b818b8, 0x18d818d818d618d618d218d218cd18cd, 0x18e718e718e318e318dd18dd18da18da]
private def offset12 : Array ℕ := #[0x18f818f818f218f218ee18ee18eb18eb, 0x19121912190c190c1903190319011901, 0x19241924191f191f191c191c191a191a, 0x193919391934193419321932192a192a, 0x194719471945194519421942193e193e, 0x1954195419511951194f194f194a194a, 0x196f196f196b196b1964196419591959, 0x197f197f197c197c1977197719731973, 0x19911991198c198c1987198719841984, 0x199f199f199819981998199819951995, 0x19b219b219ae19ae19a819a819a219a2, 0x19c119c119bc19bc19b819b819b719b7, 0x19d019d019cc19cc19c919c919c619c6, 0x19e219e219dd19dd19d719d719d419d4, 0x19f319f319ef19ef19e819e819e519e5, 0x1a081a081a051a051a021a0219fc19fc, 0x1a111a111a0e1a0e1a0d1a0d1a0b1a0b, 0x1a221a221a1e1a1e1a1c1a1c1a171a17, 0x1a341a341a301a301a2a1a2a1a271a27, 0x1a3f1a3f1a3b1a3b1a381a381a371a37, 0x1a4e1a4e1a4a1a4a1a471a471a411a41, 0x1a5e1a5e1a591a591a561a561a531a53, 0x1a691a691a661a661a631a631a611a61, 0x1a791a791a771a771a701a701a6d1a6d, 0x1a861a861a831a831a801a801a7d1a7d, 0x1a9b1a9b1a951a951a921a921a8e1a8e, 0x1aa51aa51aa11aa11aa11aa11a9e1a9e, 0x1ab61ab61ab21ab21aaf1aaf1aaa1aaa, 0x1ac31ac31ac01ac01aba1aba1ab91ab9, 0x1ad91ad91ad21ad21acc1acc1ac81ac8, 0x1ae41ae41ae21ae21adc1adc1adb1adb, 0x1af11af11af01af01aed1aed1ae81ae8]
private def offset13 : Array ℕ := #[0x1b031b031afe1afe1afa1afa1af51af5, 0x1b161b161b131b131b0b1b0b1b091b09, 0x1b251b251b231b231b1c1b1c1b191b19, 0x1b351b351b2d1b2d1b2c1b2c1b271b27, 0x1b481b481b431b431b3f1b3f1b3a1b3a, 0x1b591b591b561b561b4e1b4e1b4c1b4c, 0x1b691b691b641b641b601b601b5d1b5d, 0x1b7a1b7a1b771b771b701b701b6a1b6a, 0x1b8f1b8f1b881b881b831b831b7d1b7d, 0x1b9e1b9e1b9b1b9b1b961b961b931b93, 0x1bac1bac1ba91ba91ba51ba51ba11ba1, 0x1bb71bb71bb71bb71bb61bb61bb11bb1, 0x1bce1bce1bc91bc91bc31bc31bbb1bbb, 0x1bd91bd91bd71bd71bd51bd51bd11bd1, 0x1be21be21be01be01bde1bde1bd91bd9, 0x1bf41bf41bf41bf41bec1bec1be61be6, 0x1c041c041c001c001bfc1bfc1bf91bf9, 0x1c0e1c0e1c0d1c0d1c091c091c081c08, 0x1c1b1c1b1c181c181c151c151c111c11, 0x1c2a1c2a1c271c271c221c221c1f1c1f, 0x1c411c411c3c1c3c1c351c351c311c31, 0x1c521c521c4f1c4f1c4b1c4b1c441c44, 0x1c631c631c611c611c5f1c5f1c581c58, 0x1c721c721c6f1c6f1c6c1c6c1c671c67, 0x1c801c801c7d1c7d1c791c791c771c77, 0x1c8c1c8c1c881c881c851c851c821c82, 0x1c941c941c901c901c901c901c8f1c8f, 0x1ca21ca21c9e1c9e1c9a1c9a1c961c96, 0x1cb01cb01caa1caa1ca71ca71ca31ca3, 0x1cc21cc21cbe1cbe1cb81cb81cb31cb3, 0x1cd31cd31cd01cd01ccb1ccb1cc71cc7, 0x1ce31ce31cdf1cdf1cdb1cdb1cd31cd3]
private def offset14 : Array ℕ := #[0x1cf11cf11cee1cee1ceb1ceb1ce61ce6, 0x1d071d071d021d021cfc1cfc1cf71cf7, 0x1d161d161d141d141d0e1d0e1d0b1d0b, 0x1d261d261d241d241d211d211d1c1d1c, 0x1d371d371d321d321d301d301d2c1d2c, 0x1d471d471d461d461d411d411d3a1d3a, 0x1d571d571d541d541d501d501d4c1d4c, 0x1d661d661d641d641d601d601d5d1d5d, 0x1d761d761d721d721d6d1d6d1d6c1d6c, 0x1d8a1d8a1d861d861d821d821d7d1d7d, 0x1d981d981d921d921d901d901d8f1d8f, 0x1daa1daa1da71da71da31da31da01da0, 0x1db71db71db51db51db01db01dad1dad, 0x1dcd1dcd1dc71dc71dc41dc41dbd1dbd, 0x1dd81dd81dd71dd71dd61dd61dd51dd5, 0x1de81de81de41de41de11de11ddd1ddd, 0x1dff1dff1dfb1dfb1df61df61dee1dee, 0x1e151e151e101e101e091e091e041e04, 0x1e251e251e211e211e1b1e1b1e1a1e1a, 0x1e371e371e321e321e311e311e291e29, 0x1e481e481e441e441e401e401e3f1e3f, 0x1e5a1e5a1e581e581e511e511e4e1e4e, 0x1e6c1e6c1e681e681e641e641e5d1e5d, 0x1e761e761e751e751e711e711e6e1e6e, 0x1e871e871e821e821e811e811e7d1e7d, 0x1e9c1e9c1e971e971e921e921e8e1e8e, 0x1eab1eab1ea81ea81ea51ea51e9e1e9e, 0x1ebb1ebb1eb71eb71eb11eb11eae1eae, 0x1ec81ec81ec61ec61ec41ec41ec01ec0, 0x1ed71ed71ed41ed41ed01ed01ecc1ecc, 0x1ee71ee71ee41ee41edf1edf1eda1eda, 0x1ef41ef41eed1eed1eea1eea1ee91ee9]
private def offset15 : Array ℕ := #[0x1f031f031efe1efe1efa1efa1ef71ef7, 0x1f0f1f0f1f0c1f0c1f0b1f0b1f081f08, 0x1f1c1f1c1f191f191f151f151f111f11, 0x1f2d1f2d1f271f271f231f231f1f1f1f, 0x1f401f401f391f391f341f341f301f30, 0x1f571f571f531f531f4a1f4a1f451f45, 0x1f631f631f5e1f5e1f5d1f5d1f591f59, 0x1f721f721f6e1f6e1f6b1f6b1f671f67, 0x1f801f801f7e1f7e1f7a1f7a1f761f76, 0x1f931f931f901f901f8d1f8d1f851f85, 0x1fa61fa61fa01fa01f9a1f9a1f991f99, 0x1fbe1fbe1fb91fb91fb51fb51faf1faf, 0x1fcd1fcd1fcb1fcb1fc61fc61fc11fc1, 0x1fdb1fdb1fd91fd91fd31fd31fcf1fcf, 0x1ff51ff51ff11ff11fe91fe91fe31fe3, 0x200120011fff1fff1ffc1ffc1ff61ff6, 0x20132013201020102008200820062006, 0x201f201f201d201d201c201c20182018, 0x20302030202c202c2026202620242024, 0x20412041203d203d2039203920342034, 0x20522052204d204d2048204820452045, 0x205f205f205b205b2058205820562056, 0x20702070206b206b2066206620632063, 0x207d207d207a207a2077207720752075, 0x208820882084208420812081207f207f, 0x209320932090209020902090208a208a, 0x20a620a620a120a1209c209c209a209a, 0x20ba20ba20b620b620b120b120ac20ac, 0x20cc20cc20ca20ca20c720c720c320c3, 0x20dc20dc20d820d820d520d520d120d1, 0x20ea20ea20e520e520e120e120df20df, 0x20fe20fe20fd20fd20f520f520f020f0]
private def offset16 : Array ℕ := #[0x2103]
private def offsetWord (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 8 then (if j < 4 then (if j < 2 then (if j < 1 then offset0 else offset1) else (if j < 3 then offset2 else offset3)) else (if j < 6 then (if j < 5 then offset4 else offset5) else (if j < 7 then offset6 else offset7))) else (if j < 12 then (if j < 10 then (if j < 9 then offset8 else offset9) else (if j < 11 then offset10 else offset11)) else (if j < 14 then (if j < 13 then offset12 else offset13) else (if j < 15 then offset14 else (if j < 16 then offset15 else offset16))))))[i%32]?.getD 0
private def offsetAt (x : ℕ) := (offsetWord (x/8) >>> (16*(x%8)))%65536
private def seek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 8451
  | fuel+1, i => if atRow i/1073741824 = b then i else seek b fuel (i+1)
def index (b : ℕ) : ℕ :=
  let k := b%4096
  seek b (offsetAt (k+1)-offsetAt k) (offsetAt k)
def rowOK (i : ℕ) := packedCheck .half 6 PrimeScan.empty (atRow i)
def known := hit atRow index 8451
def b0 := checkedBlock rowOK 0 7
def b1 := checkedBlock rowOK 7 7
def b2 := checkedBlock rowOK 14 11
def b3 := checkedBlock rowOK 25 7
def b4 := checkedBlock rowOK 32 5
def b5 := checkedBlock rowOK 37 1
def b6 := checkedBlock rowOK 38 10
def b7 := checkedBlock rowOK 48 6
def b8 := checkedBlock rowOK 54 13
def b9 := checkedBlock rowOK 67 12
def b10 := checkedBlock rowOK 79 9
def b11 := checkedBlock rowOK 88 1
def b12 := checkedBlock rowOK 89 4
def b13 := checkedBlock rowOK 93 1
def b14 := checkedBlock rowOK 94 5
def b15 := checkedBlock rowOK 99 1
def b16 := checkedBlock rowOK 100 1
def b17 := checkedBlock rowOK 101 14
def b18 := checkedBlock rowOK 115 3
def b19 := checkedBlock rowOK 118 3
def b20 := checkedBlock rowOK 121 1
def b21 := checkedBlock rowOK 122 8
def b22 := checkedBlock rowOK 130 1
def b23 := checkedBlock rowOK 131 19
def b24 := checkedBlock rowOK 150 3
def b25 := checkedBlock rowOK 153 13
def b26 := checkedBlock rowOK 166 10
def b27 := checkedBlock rowOK 176 10
def b28 := checkedBlock rowOK 186 14
def b29 := checkedBlock rowOK 200 7
def b30 := checkedBlock rowOK 207 3
def b31 := checkedBlock rowOK 210 13
def b32 := checkedBlock rowOK 223 1
def b33 := checkedBlock rowOK 224 4
def b34 := checkedBlock rowOK 228 11
def b35 := checkedBlock rowOK 239 1
def b36 := checkedBlock rowOK 240 1
def b37 := checkedBlock rowOK 241 11
def b38 := checkedBlock rowOK 252 1
def b39 := checkedBlock rowOK 253 7
def b40 := checkedBlock rowOK 260 12
def b41 := checkedBlock rowOK 272 7
def b42 := checkedBlock rowOK 279 3
def b43 := checkedBlock rowOK 282 20
def b44 := checkedBlock rowOK 302 3
def b45 := checkedBlock rowOK 305 2
def b46 := checkedBlock rowOK 307 1
def b47 := checkedBlock rowOK 308 7
def b48 := checkedBlock rowOK 315 5
def b49 := checkedBlock rowOK 320 3
def b50 := checkedBlock rowOK 323 6
def b51 := checkedBlock rowOK 329 1
def b52 := checkedBlock rowOK 330 12
def b53 := checkedBlock rowOK 342 17
def b54 := checkedBlock rowOK 359 13
theorem group0 : RowSpan rowOK 0 372 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b0.checked (PrimePower.RowSpan.join b1.checked b2.checked)) (PrimePower.RowSpan.join b3.checked (PrimePower.RowSpan.join b4.checked b5.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b6.checked (PrimePower.RowSpan.join b7.checked b8.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b9.checked b10.checked) (PrimePower.RowSpan.join b11.checked b12.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b13.checked (PrimePower.RowSpan.join b14.checked b15.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b16.checked b17.checked) (PrimePower.RowSpan.join b18.checked b19.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b20.checked (PrimePower.RowSpan.join b21.checked b22.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b23.checked b24.checked) (PrimePower.RowSpan.join b25.checked b26.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b27.checked (PrimePower.RowSpan.join b28.checked b29.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b30.checked b31.checked) (PrimePower.RowSpan.join b32.checked b33.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b34.checked (PrimePower.RowSpan.join b35.checked b36.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b37.checked b38.checked) (PrimePower.RowSpan.join b39.checked b40.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b41.checked (PrimePower.RowSpan.join b42.checked b43.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b44.checked b45.checked) (PrimePower.RowSpan.join b46.checked b47.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b48.checked (PrimePower.RowSpan.join b49.checked b50.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b51.checked b52.checked) (PrimePower.RowSpan.join b53.checked b54.checked))))))
def b55 := checkedBlock rowOK 372 3
def b56 := checkedBlock rowOK 375 9
def b57 := checkedBlock rowOK 384 13
def b58 := checkedBlock rowOK 397 15
def b59 := checkedBlock rowOK 412 15
def b60 := checkedBlock rowOK 427 3
def b61 := checkedBlock rowOK 430 1
def b62 := checkedBlock rowOK 431 6
def b63 := checkedBlock rowOK 437 8
def b64 := checkedBlock rowOK 445 4
def b65 := checkedBlock rowOK 449 1
def b66 := checkedBlock rowOK 450 7
def b67 := checkedBlock rowOK 457 7
def b68 := checkedBlock rowOK 464 3
def b69 := checkedBlock rowOK 467 5
def b70 := checkedBlock rowOK 472 3
def b71 := checkedBlock rowOK 475 9
def b72 := checkedBlock rowOK 484 6
def b73 := checkedBlock rowOK 490 1
def b74 := checkedBlock rowOK 491 8
def b75 := checkedBlock rowOK 499 1
def b76 := checkedBlock rowOK 500 4
def b77 := checkedBlock rowOK 504 5
def b78 := checkedBlock rowOK 509 17
def b79 := checkedBlock rowOK 526 1
def b80 := checkedBlock rowOK 527 7
def b81 := checkedBlock rowOK 534 10
def b82 := checkedBlock rowOK 544 14
def b83 := checkedBlock rowOK 558 11
def b84 := checkedBlock rowOK 569 5
def b85 := checkedBlock rowOK 574 12
def b86 := checkedBlock rowOK 586 10
def b87 := checkedBlock rowOK 596 2
def b88 := checkedBlock rowOK 598 1
def b89 := checkedBlock rowOK 599 6
def b90 := checkedBlock rowOK 605 1
def b91 := checkedBlock rowOK 606 12
def b92 := checkedBlock rowOK 618 11
def b93 := checkedBlock rowOK 629 1
def b94 := checkedBlock rowOK 630 2
def b95 := checkedBlock rowOK 632 9
def b96 := checkedBlock rowOK 641 5
def b97 := checkedBlock rowOK 646 11
def b98 := checkedBlock rowOK 657 8
def b99 := checkedBlock rowOK 665 7
def b100 := checkedBlock rowOK 672 2
def b101 := checkedBlock rowOK 674 24
def b102 := checkedBlock rowOK 698 8
def b103 := checkedBlock rowOK 706 5
def b104 := checkedBlock rowOK 711 2
def b105 := checkedBlock rowOK 713 5
def b106 := checkedBlock rowOK 718 3
def b107 := checkedBlock rowOK 721 5
def b108 := checkedBlock rowOK 726 5
def b109 := checkedBlock rowOK 731 1
theorem group1 : RowSpan rowOK 372 732 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b55.checked (PrimePower.RowSpan.join b56.checked b57.checked)) (PrimePower.RowSpan.join b58.checked (PrimePower.RowSpan.join b59.checked b60.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b61.checked (PrimePower.RowSpan.join b62.checked b63.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b64.checked b65.checked) (PrimePower.RowSpan.join b66.checked b67.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b68.checked (PrimePower.RowSpan.join b69.checked b70.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b71.checked b72.checked) (PrimePower.RowSpan.join b73.checked b74.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b75.checked (PrimePower.RowSpan.join b76.checked b77.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b78.checked b79.checked) (PrimePower.RowSpan.join b80.checked b81.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b82.checked (PrimePower.RowSpan.join b83.checked b84.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b85.checked b86.checked) (PrimePower.RowSpan.join b87.checked b88.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b89.checked (PrimePower.RowSpan.join b90.checked b91.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b92.checked b93.checked) (PrimePower.RowSpan.join b94.checked b95.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b96.checked (PrimePower.RowSpan.join b97.checked b98.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b99.checked b100.checked) (PrimePower.RowSpan.join b101.checked b102.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b103.checked (PrimePower.RowSpan.join b104.checked b105.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b106.checked b107.checked) (PrimePower.RowSpan.join b108.checked b109.checked))))))
def b110 := checkedBlock rowOK 732 6
def b111 := checkedBlock rowOK 738 8
def b112 := checkedBlock rowOK 746 7
def b113 := checkedBlock rowOK 753 7
def b114 := checkedBlock rowOK 760 1
def b115 := checkedBlock rowOK 761 9
def b116 := checkedBlock rowOK 770 5
def b117 := checkedBlock rowOK 775 1
def b118 := checkedBlock rowOK 776 9
def b119 := checkedBlock rowOK 785 2
def b120 := checkedBlock rowOK 787 4
def b121 := checkedBlock rowOK 791 1
def b122 := checkedBlock rowOK 792 7
def b123 := checkedBlock rowOK 799 1
def b124 := checkedBlock rowOK 800 21
def b125 := checkedBlock rowOK 821 19
def b126 := checkedBlock rowOK 840 8
def b127 := checkedBlock rowOK 848 9
def b128 := checkedBlock rowOK 857 9
def b129 := checkedBlock rowOK 866 1
def b130 := checkedBlock rowOK 867 8
def b131 := checkedBlock rowOK 875 6
def b132 := checkedBlock rowOK 881 5
def b133 := checkedBlock rowOK 886 5
def b134 := checkedBlock rowOK 891 3
def b135 := checkedBlock rowOK 894 1
def b136 := checkedBlock rowOK 895 11
def b137 := checkedBlock rowOK 906 7
def b138 := checkedBlock rowOK 913 1
def b139 := checkedBlock rowOK 914 14
def b140 := checkedBlock rowOK 928 4
def b141 := checkedBlock rowOK 932 3
def b142 := checkedBlock rowOK 935 4
def b143 := checkedBlock rowOK 939 11
def b144 := checkedBlock rowOK 950 8
def b145 := checkedBlock rowOK 958 1
def b146 := checkedBlock rowOK 959 14
def b147 := checkedBlock rowOK 973 16
def b148 := checkedBlock rowOK 989 8
def b149 := checkedBlock rowOK 997 1
def b150 := checkedBlock rowOK 998 11
def b151 := checkedBlock rowOK 1009 1
def b152 := checkedBlock rowOK 1010 9
def b153 := checkedBlock rowOK 1019 5
def b154 := checkedBlock rowOK 1024 1
def b155 := checkedBlock rowOK 1025 6
def b156 := checkedBlock rowOK 1031 5
def b157 := checkedBlock rowOK 1036 3
def b158 := checkedBlock rowOK 1039 1
def b159 := checkedBlock rowOK 1040 1
def b160 := checkedBlock rowOK 1041 13
def b161 := checkedBlock rowOK 1054 11
def b162 := checkedBlock rowOK 1065 5
def b163 := checkedBlock rowOK 1070 11
def b164 := checkedBlock rowOK 1081 3
theorem group2 : RowSpan rowOK 732 1084 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b110.checked (PrimePower.RowSpan.join b111.checked b112.checked)) (PrimePower.RowSpan.join b113.checked (PrimePower.RowSpan.join b114.checked b115.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b116.checked (PrimePower.RowSpan.join b117.checked b118.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b119.checked b120.checked) (PrimePower.RowSpan.join b121.checked b122.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b123.checked (PrimePower.RowSpan.join b124.checked b125.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b126.checked b127.checked) (PrimePower.RowSpan.join b128.checked b129.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b130.checked (PrimePower.RowSpan.join b131.checked b132.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b133.checked b134.checked) (PrimePower.RowSpan.join b135.checked b136.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b137.checked (PrimePower.RowSpan.join b138.checked b139.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b140.checked b141.checked) (PrimePower.RowSpan.join b142.checked b143.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b144.checked (PrimePower.RowSpan.join b145.checked b146.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b147.checked b148.checked) (PrimePower.RowSpan.join b149.checked b150.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b151.checked (PrimePower.RowSpan.join b152.checked b153.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b154.checked b155.checked) (PrimePower.RowSpan.join b156.checked b157.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b158.checked (PrimePower.RowSpan.join b159.checked b160.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b161.checked b162.checked) (PrimePower.RowSpan.join b163.checked b164.checked))))))
def b165 := checkedBlock rowOK 1084 5
def b166 := checkedBlock rowOK 1089 8
def b167 := checkedBlock rowOK 1097 6
def b168 := checkedBlock rowOK 1103 12
def b169 := checkedBlock rowOK 1115 2
def b170 := checkedBlock rowOK 1117 10
def b171 := checkedBlock rowOK 1127 9
def b172 := checkedBlock rowOK 1136 10
def b173 := checkedBlock rowOK 1146 14
def b174 := checkedBlock rowOK 1160 8
def b175 := checkedBlock rowOK 1168 6
def b176 := checkedBlock rowOK 1174 12
def b177 := checkedBlock rowOK 1186 9
def b178 := checkedBlock rowOK 1195 11
def b179 := checkedBlock rowOK 1206 4
def b180 := checkedBlock rowOK 1210 1
def b181 := checkedBlock rowOK 1211 19
def b182 := checkedBlock rowOK 1230 8
def b183 := checkedBlock rowOK 1238 15
def b184 := checkedBlock rowOK 1253 3
def b185 := checkedBlock rowOK 1256 8
def b186 := checkedBlock rowOK 1264 7
def b187 := checkedBlock rowOK 1271 17
def b188 := checkedBlock rowOK 1288 11
def b189 := checkedBlock rowOK 1299 4
def b190 := checkedBlock rowOK 1303 4
def b191 := checkedBlock rowOK 1307 9
def b192 := checkedBlock rowOK 1316 10
def b193 := checkedBlock rowOK 1326 11
def b194 := checkedBlock rowOK 1337 13
def b195 := checkedBlock rowOK 1350 15
def b196 := checkedBlock rowOK 1365 5
def b197 := checkedBlock rowOK 1370 1
def b198 := checkedBlock rowOK 1371 2
def b199 := checkedBlock rowOK 1373 1
def b200 := checkedBlock rowOK 1374 15
def b201 := checkedBlock rowOK 1389 1
def b202 := checkedBlock rowOK 1390 7
def b203 := checkedBlock rowOK 1397 11
def b204 := checkedBlock rowOK 1408 8
def b205 := checkedBlock rowOK 1416 13
def b206 := checkedBlock rowOK 1429 12
def b207 := checkedBlock rowOK 1441 10
def b208 := checkedBlock rowOK 1451 11
def b209 := checkedBlock rowOK 1462 1
def b210 := checkedBlock rowOK 1463 2
def b211 := checkedBlock rowOK 1465 2
def b212 := checkedBlock rowOK 1467 4
def b213 := checkedBlock rowOK 1471 11
def b214 := checkedBlock rowOK 1482 12
def b215 := checkedBlock rowOK 1494 15
def b216 := checkedBlock rowOK 1509 13
def b217 := checkedBlock rowOK 1522 16
def b218 := checkedBlock rowOK 1538 4
def b219 := checkedBlock rowOK 1542 10
theorem group3 : RowSpan rowOK 1084 1552 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b165.checked (PrimePower.RowSpan.join b166.checked b167.checked)) (PrimePower.RowSpan.join b168.checked (PrimePower.RowSpan.join b169.checked b170.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b171.checked (PrimePower.RowSpan.join b172.checked b173.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b174.checked b175.checked) (PrimePower.RowSpan.join b176.checked b177.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b178.checked (PrimePower.RowSpan.join b179.checked b180.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b181.checked b182.checked) (PrimePower.RowSpan.join b183.checked b184.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b185.checked (PrimePower.RowSpan.join b186.checked b187.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b188.checked b189.checked) (PrimePower.RowSpan.join b190.checked b191.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b192.checked (PrimePower.RowSpan.join b193.checked b194.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b195.checked b196.checked) (PrimePower.RowSpan.join b197.checked b198.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b199.checked (PrimePower.RowSpan.join b200.checked b201.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b202.checked b203.checked) (PrimePower.RowSpan.join b204.checked b205.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b206.checked (PrimePower.RowSpan.join b207.checked b208.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b209.checked b210.checked) (PrimePower.RowSpan.join b211.checked b212.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b213.checked (PrimePower.RowSpan.join b214.checked b215.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b216.checked b217.checked) (PrimePower.RowSpan.join b218.checked b219.checked))))))
def b220 := checkedBlock rowOK 1552 1
def b221 := checkedBlock rowOK 1553 5
def b222 := checkedBlock rowOK 1558 12
def b223 := checkedBlock rowOK 1570 14
def b224 := checkedBlock rowOK 1584 12
def b225 := checkedBlock rowOK 1596 10
def b226 := checkedBlock rowOK 1606 15
def b227 := checkedBlock rowOK 1621 7
def b228 := checkedBlock rowOK 1628 6
def b229 := checkedBlock rowOK 1634 5
def b230 := checkedBlock rowOK 1639 1
def b231 := checkedBlock rowOK 1640 17
def b232 := checkedBlock rowOK 1657 4
def b233 := checkedBlock rowOK 1661 1
def b234 := checkedBlock rowOK 1662 3
def b235 := checkedBlock rowOK 1665 6
def b236 := checkedBlock rowOK 1671 7
def b237 := checkedBlock rowOK 1678 10
def b238 := checkedBlock rowOK 1688 4
def b239 := checkedBlock rowOK 1692 12
def b240 := checkedBlock rowOK 1704 4
def b241 := checkedBlock rowOK 1708 6
def b242 := checkedBlock rowOK 1714 1
def b243 := checkedBlock rowOK 1715 7
def b244 := checkedBlock rowOK 1722 1
def b245 := checkedBlock rowOK 1723 12
def b246 := checkedBlock rowOK 1735 13
def b247 := checkedBlock rowOK 1748 7
def b248 := checkedBlock rowOK 1755 7
def b249 := checkedBlock rowOK 1762 7
def b250 := checkedBlock rowOK 1769 6
def b251 := checkedBlock rowOK 1775 3
def b252 := checkedBlock rowOK 1778 7
def b253 := checkedBlock rowOK 1785 7
def b254 := checkedBlock rowOK 1792 11
def b255 := checkedBlock rowOK 1803 3
def b256 := checkedBlock rowOK 1806 1
def b257 := checkedBlock rowOK 1807 1
def b258 := checkedBlock rowOK 1808 1
def b259 := checkedBlock rowOK 1809 12
def b260 := checkedBlock rowOK 1821 4
def b261 := checkedBlock rowOK 1825 6
def b262 := checkedBlock rowOK 1831 2
def b263 := checkedBlock rowOK 1833 13
def b264 := checkedBlock rowOK 1846 11
def b265 := checkedBlock rowOK 1857 10
def b266 := checkedBlock rowOK 1867 14
def b267 := checkedBlock rowOK 1881 8
def b268 := checkedBlock rowOK 1889 4
def b269 := checkedBlock rowOK 1893 5
def b270 := checkedBlock rowOK 1898 7
def b271 := checkedBlock rowOK 1905 11
def b272 := checkedBlock rowOK 1916 9
def b273 := checkedBlock rowOK 1925 11
def b274 := checkedBlock rowOK 1936 9
theorem group4 : RowSpan rowOK 1552 1945 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b220.checked (PrimePower.RowSpan.join b221.checked b222.checked)) (PrimePower.RowSpan.join b223.checked (PrimePower.RowSpan.join b224.checked b225.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b226.checked (PrimePower.RowSpan.join b227.checked b228.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b229.checked b230.checked) (PrimePower.RowSpan.join b231.checked b232.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b233.checked (PrimePower.RowSpan.join b234.checked b235.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b236.checked b237.checked) (PrimePower.RowSpan.join b238.checked b239.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b240.checked (PrimePower.RowSpan.join b241.checked b242.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b243.checked b244.checked) (PrimePower.RowSpan.join b245.checked b246.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b247.checked (PrimePower.RowSpan.join b248.checked b249.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b250.checked b251.checked) (PrimePower.RowSpan.join b252.checked b253.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b254.checked (PrimePower.RowSpan.join b255.checked b256.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b257.checked b258.checked) (PrimePower.RowSpan.join b259.checked b260.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b261.checked (PrimePower.RowSpan.join b262.checked b263.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b264.checked b265.checked) (PrimePower.RowSpan.join b266.checked b267.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b268.checked (PrimePower.RowSpan.join b269.checked b270.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b271.checked b272.checked) (PrimePower.RowSpan.join b273.checked b274.checked))))))
def b275 := checkedBlock rowOK 1945 1
def b276 := checkedBlock rowOK 1946 1
def b277 := checkedBlock rowOK 1947 1
def b278 := checkedBlock rowOK 1948 4
def b279 := checkedBlock rowOK 1952 7
def b280 := checkedBlock rowOK 1959 7
def b281 := checkedBlock rowOK 1966 12
def b282 := checkedBlock rowOK 1978 5
def b283 := checkedBlock rowOK 1983 1
def b284 := checkedBlock rowOK 1984 14
def b285 := checkedBlock rowOK 1998 12
def b286 := checkedBlock rowOK 2010 11
def b287 := checkedBlock rowOK 2021 20
def b288 := checkedBlock rowOK 2041 13
def b289 := checkedBlock rowOK 2054 9
def b290 := checkedBlock rowOK 2063 6
def b291 := checkedBlock rowOK 2069 5
def b292 := checkedBlock rowOK 2074 10
def b293 := checkedBlock rowOK 2084 18
def b294 := checkedBlock rowOK 2102 12
def b295 := checkedBlock rowOK 2114 4
def b296 := checkedBlock rowOK 2118 3
def b297 := checkedBlock rowOK 2121 14
def b298 := checkedBlock rowOK 2135 7
def b299 := checkedBlock rowOK 2142 7
def b300 := checkedBlock rowOK 2149 3
def b301 := checkedBlock rowOK 2152 6
def b302 := checkedBlock rowOK 2158 7
def b303 := checkedBlock rowOK 2165 4
def b304 := checkedBlock rowOK 2169 1
def b305 := checkedBlock rowOK 2170 15
def b306 := checkedBlock rowOK 2185 11
def b307 := checkedBlock rowOK 2196 9
def b308 := checkedBlock rowOK 2205 1
def b309 := checkedBlock rowOK 2206 9
def b310 := checkedBlock rowOK 2215 1
def b311 := checkedBlock rowOK 2216 5
def b312 := checkedBlock rowOK 2221 16
def b313 := checkedBlock rowOK 2237 8
def b314 := checkedBlock rowOK 2245 1
def b315 := checkedBlock rowOK 2246 10
def b316 := checkedBlock rowOK 2256 2
def b317 := checkedBlock rowOK 2258 5
def b318 := checkedBlock rowOK 2263 6
def b319 := checkedBlock rowOK 2269 3
def b320 := checkedBlock rowOK 2272 3
def b321 := checkedBlock rowOK 2275 1
def b322 := checkedBlock rowOK 2276 6
def b323 := checkedBlock rowOK 2282 1
def b324 := checkedBlock rowOK 2283 7
def b325 := checkedBlock rowOK 2290 14
def b326 := checkedBlock rowOK 2304 8
def b327 := checkedBlock rowOK 2312 4
def b328 := checkedBlock rowOK 2316 7
def b329 := checkedBlock rowOK 2323 10
theorem group5 : RowSpan rowOK 1945 2333 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b275.checked (PrimePower.RowSpan.join b276.checked b277.checked)) (PrimePower.RowSpan.join b278.checked (PrimePower.RowSpan.join b279.checked b280.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b281.checked (PrimePower.RowSpan.join b282.checked b283.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b284.checked b285.checked) (PrimePower.RowSpan.join b286.checked b287.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b288.checked (PrimePower.RowSpan.join b289.checked b290.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b291.checked b292.checked) (PrimePower.RowSpan.join b293.checked b294.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b295.checked (PrimePower.RowSpan.join b296.checked b297.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b298.checked b299.checked) (PrimePower.RowSpan.join b300.checked b301.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b302.checked (PrimePower.RowSpan.join b303.checked b304.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b305.checked b306.checked) (PrimePower.RowSpan.join b307.checked b308.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b309.checked (PrimePower.RowSpan.join b310.checked b311.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b312.checked b313.checked) (PrimePower.RowSpan.join b314.checked b315.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b316.checked (PrimePower.RowSpan.join b317.checked b318.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b319.checked b320.checked) (PrimePower.RowSpan.join b321.checked b322.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b323.checked (PrimePower.RowSpan.join b324.checked b325.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b326.checked b327.checked) (PrimePower.RowSpan.join b328.checked b329.checked))))))
def b330 := checkedBlock rowOK 2333 15
def b331 := checkedBlock rowOK 2348 7
def b332 := checkedBlock rowOK 2355 3
def b333 := checkedBlock rowOK 2358 4
def b334 := checkedBlock rowOK 2362 1
def b335 := checkedBlock rowOK 2363 9
def b336 := checkedBlock rowOK 2372 8
def b337 := checkedBlock rowOK 2380 5
def b338 := checkedBlock rowOK 2385 1
def b339 := checkedBlock rowOK 2386 7
def b340 := checkedBlock rowOK 2393 1
def b341 := checkedBlock rowOK 2394 11
def b342 := checkedBlock rowOK 2405 11
def b343 := checkedBlock rowOK 2416 1
def b344 := checkedBlock rowOK 2417 2
def b345 := checkedBlock rowOK 2419 10
def b346 := checkedBlock rowOK 2429 14
def b347 := checkedBlock rowOK 2443 1
def b348 := checkedBlock rowOK 2444 1
def b349 := checkedBlock rowOK 2445 1
def b350 := checkedBlock rowOK 2446 10
def b351 := checkedBlock rowOK 2456 3
def b352 := checkedBlock rowOK 2459 7
def b353 := checkedBlock rowOK 2466 1
def b354 := checkedBlock rowOK 2467 5
def b355 := checkedBlock rowOK 2472 2
def b356 := checkedBlock rowOK 2474 5
def b357 := checkedBlock rowOK 2479 1
def b358 := checkedBlock rowOK 2480 14
def b359 := checkedBlock rowOK 2494 5
def b360 := checkedBlock rowOK 2499 5
def b361 := checkedBlock rowOK 2504 5
def b362 := checkedBlock rowOK 2509 6
def b363 := checkedBlock rowOK 2515 1
def b364 := checkedBlock rowOK 2516 1
def b365 := checkedBlock rowOK 2517 11
def b366 := checkedBlock rowOK 2528 9
def b367 := checkedBlock rowOK 2537 1
def b368 := checkedBlock rowOK 2538 8
def b369 := checkedBlock rowOK 2546 1
def b370 := checkedBlock rowOK 2547 6
def b371 := checkedBlock rowOK 2553 5
def b372 := checkedBlock rowOK 2558 2
def b373 := checkedBlock rowOK 2560 1
def b374 := checkedBlock rowOK 2561 9
def b375 := checkedBlock rowOK 2570 9
def b376 := checkedBlock rowOK 2579 4
def b377 := checkedBlock rowOK 2583 6
def b378 := checkedBlock rowOK 2589 13
def b379 := checkedBlock rowOK 2602 4
def b380 := checkedBlock rowOK 2606 6
def b381 := checkedBlock rowOK 2612 17
def b382 := checkedBlock rowOK 2629 3
def b383 := checkedBlock rowOK 2632 1
def b384 := checkedBlock rowOK 2633 9
theorem group6 : RowSpan rowOK 2333 2642 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b330.checked (PrimePower.RowSpan.join b331.checked b332.checked)) (PrimePower.RowSpan.join b333.checked (PrimePower.RowSpan.join b334.checked b335.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b336.checked (PrimePower.RowSpan.join b337.checked b338.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b339.checked b340.checked) (PrimePower.RowSpan.join b341.checked b342.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b343.checked (PrimePower.RowSpan.join b344.checked b345.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b346.checked b347.checked) (PrimePower.RowSpan.join b348.checked b349.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b350.checked (PrimePower.RowSpan.join b351.checked b352.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b353.checked b354.checked) (PrimePower.RowSpan.join b355.checked b356.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b357.checked (PrimePower.RowSpan.join b358.checked b359.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b360.checked b361.checked) (PrimePower.RowSpan.join b362.checked b363.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b364.checked (PrimePower.RowSpan.join b365.checked b366.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b367.checked b368.checked) (PrimePower.RowSpan.join b369.checked b370.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b371.checked (PrimePower.RowSpan.join b372.checked b373.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b374.checked b375.checked) (PrimePower.RowSpan.join b376.checked b377.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b378.checked (PrimePower.RowSpan.join b379.checked b380.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b381.checked b382.checked) (PrimePower.RowSpan.join b383.checked b384.checked))))))
def b385 := checkedBlock rowOK 2642 6
def b386 := checkedBlock rowOK 2648 1
def b387 := checkedBlock rowOK 2649 12
def b388 := checkedBlock rowOK 2661 10
def b389 := checkedBlock rowOK 2671 5
def b390 := checkedBlock rowOK 2676 3
def b391 := checkedBlock rowOK 2679 12
def b392 := checkedBlock rowOK 2691 1
def b393 := checkedBlock rowOK 2692 17
def b394 := checkedBlock rowOK 2709 5
def b395 := checkedBlock rowOK 2714 1
def b396 := checkedBlock rowOK 2715 15
def b397 := checkedBlock rowOK 2730 6
def b398 := checkedBlock rowOK 2736 1
def b399 := checkedBlock rowOK 2737 5
def b400 := checkedBlock rowOK 2742 1
def b401 := checkedBlock rowOK 2743 11
def b402 := checkedBlock rowOK 2754 2
def b403 := checkedBlock rowOK 2756 1
def b404 := checkedBlock rowOK 2757 13
def b405 := checkedBlock rowOK 2770 9
def b406 := checkedBlock rowOK 2779 13
def b407 := checkedBlock rowOK 2792 5
def b408 := checkedBlock rowOK 2797 10
def b409 := checkedBlock rowOK 2807 5
def b410 := checkedBlock rowOK 2812 15
def b411 := checkedBlock rowOK 2827 7
def b412 := checkedBlock rowOK 2834 2
def b413 := checkedBlock rowOK 2836 5
def b414 := checkedBlock rowOK 2841 1
def b415 := checkedBlock rowOK 2842 6
def b416 := checkedBlock rowOK 2848 12
def b417 := checkedBlock rowOK 2860 4
def b418 := checkedBlock rowOK 2864 15
def b419 := checkedBlock rowOK 2879 2
def b420 := checkedBlock rowOK 2881 11
def b421 := checkedBlock rowOK 2892 5
def b422 := checkedBlock rowOK 2897 3
def b423 := checkedBlock rowOK 2900 7
def b424 := checkedBlock rowOK 2907 2
def b425 := checkedBlock rowOK 2909 11
def b426 := checkedBlock rowOK 2920 5
def b427 := checkedBlock rowOK 2925 4
def b428 := checkedBlock rowOK 2929 8
def b429 := checkedBlock rowOK 2937 1
def b430 := checkedBlock rowOK 2938 5
def b431 := checkedBlock rowOK 2943 6
def b432 := checkedBlock rowOK 2949 2
def b433 := checkedBlock rowOK 2951 14
def b434 := checkedBlock rowOK 2965 10
def b435 := checkedBlock rowOK 2975 9
def b436 := checkedBlock rowOK 2984 6
def b437 := checkedBlock rowOK 2990 8
def b438 := checkedBlock rowOK 2998 4
def b439 := checkedBlock rowOK 3002 10
theorem group7 : RowSpan rowOK 2642 3012 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b385.checked (PrimePower.RowSpan.join b386.checked b387.checked)) (PrimePower.RowSpan.join b388.checked (PrimePower.RowSpan.join b389.checked b390.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b391.checked (PrimePower.RowSpan.join b392.checked b393.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b394.checked b395.checked) (PrimePower.RowSpan.join b396.checked b397.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b398.checked (PrimePower.RowSpan.join b399.checked b400.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b401.checked b402.checked) (PrimePower.RowSpan.join b403.checked b404.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b405.checked (PrimePower.RowSpan.join b406.checked b407.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b408.checked b409.checked) (PrimePower.RowSpan.join b410.checked b411.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b412.checked (PrimePower.RowSpan.join b413.checked b414.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b415.checked b416.checked) (PrimePower.RowSpan.join b417.checked b418.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b419.checked (PrimePower.RowSpan.join b420.checked b421.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b422.checked b423.checked) (PrimePower.RowSpan.join b424.checked b425.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b426.checked (PrimePower.RowSpan.join b427.checked b428.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b429.checked b430.checked) (PrimePower.RowSpan.join b431.checked b432.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b433.checked (PrimePower.RowSpan.join b434.checked b435.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b436.checked b437.checked) (PrimePower.RowSpan.join b438.checked b439.checked))))))
def b440 := checkedBlock rowOK 3012 1
def b441 := checkedBlock rowOK 3013 1
def b442 := checkedBlock rowOK 3014 13
def b443 := checkedBlock rowOK 3027 11
def b444 := checkedBlock rowOK 3038 2
def b445 := checkedBlock rowOK 3040 11
def b446 := checkedBlock rowOK 3051 7
def b447 := checkedBlock rowOK 3058 2
def b448 := checkedBlock rowOK 3060 9
def b449 := checkedBlock rowOK 3069 4
def b450 := checkedBlock rowOK 3073 6
def b451 := checkedBlock rowOK 3079 17
def b452 := checkedBlock rowOK 3096 17
def b453 := checkedBlock rowOK 3113 4
def b454 := checkedBlock rowOK 3117 1
def b455 := checkedBlock rowOK 3118 1
def b456 := checkedBlock rowOK 3119 13
def b457 := checkedBlock rowOK 3132 10
def b458 := checkedBlock rowOK 3142 6
def b459 := checkedBlock rowOK 3148 3
def b460 := checkedBlock rowOK 3151 7
def b461 := checkedBlock rowOK 3158 7
def b462 := checkedBlock rowOK 3165 4
def b463 := checkedBlock rowOK 3169 4
def b464 := checkedBlock rowOK 3173 5
def b465 := checkedBlock rowOK 3178 1
def b466 := checkedBlock rowOK 3179 8
def b467 := checkedBlock rowOK 3187 4
def b468 := checkedBlock rowOK 3191 3
def b469 := checkedBlock rowOK 3194 1
def b470 := checkedBlock rowOK 3195 14
def b471 := checkedBlock rowOK 3209 4
def b472 := checkedBlock rowOK 3213 1
def b473 := checkedBlock rowOK 3214 5
def b474 := checkedBlock rowOK 3219 8
def b475 := checkedBlock rowOK 3227 1
def b476 := checkedBlock rowOK 3228 4
def b477 := checkedBlock rowOK 3232 7
def b478 := checkedBlock rowOK 3239 2
def b479 := checkedBlock rowOK 3241 1
def b480 := checkedBlock rowOK 3242 10
def b481 := checkedBlock rowOK 3252 15
def b482 := checkedBlock rowOK 3267 7
def b483 := checkedBlock rowOK 3274 6
def b484 := checkedBlock rowOK 3280 5
def b485 := checkedBlock rowOK 3285 1
def b486 := checkedBlock rowOK 3286 16
def b487 := checkedBlock rowOK 3302 9
def b488 := checkedBlock rowOK 3311 6
def b489 := checkedBlock rowOK 3317 6
def b490 := checkedBlock rowOK 3323 10
def b491 := checkedBlock rowOK 3333 7
def b492 := checkedBlock rowOK 3340 9
def b493 := checkedBlock rowOK 3349 5
def b494 := checkedBlock rowOK 3354 1
theorem group8 : RowSpan rowOK 3012 3355 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b440.checked (PrimePower.RowSpan.join b441.checked b442.checked)) (PrimePower.RowSpan.join b443.checked (PrimePower.RowSpan.join b444.checked b445.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b446.checked (PrimePower.RowSpan.join b447.checked b448.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b449.checked b450.checked) (PrimePower.RowSpan.join b451.checked b452.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b453.checked (PrimePower.RowSpan.join b454.checked b455.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b456.checked b457.checked) (PrimePower.RowSpan.join b458.checked b459.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b460.checked (PrimePower.RowSpan.join b461.checked b462.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b463.checked b464.checked) (PrimePower.RowSpan.join b465.checked b466.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b467.checked (PrimePower.RowSpan.join b468.checked b469.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b470.checked b471.checked) (PrimePower.RowSpan.join b472.checked b473.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b474.checked (PrimePower.RowSpan.join b475.checked b476.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b477.checked b478.checked) (PrimePower.RowSpan.join b479.checked b480.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b481.checked (PrimePower.RowSpan.join b482.checked b483.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b484.checked b485.checked) (PrimePower.RowSpan.join b486.checked b487.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b488.checked (PrimePower.RowSpan.join b489.checked b490.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b491.checked b492.checked) (PrimePower.RowSpan.join b493.checked b494.checked))))))
def b495 := checkedBlock rowOK 3355 14
def b496 := checkedBlock rowOK 3369 16
def b497 := checkedBlock rowOK 3385 3
def b498 := checkedBlock rowOK 3388 5
def b499 := checkedBlock rowOK 3393 1
def b500 := checkedBlock rowOK 3394 12
def b501 := checkedBlock rowOK 3406 6
def b502 := checkedBlock rowOK 3412 5
def b503 := checkedBlock rowOK 3417 6
def b504 := checkedBlock rowOK 3423 4
def b505 := checkedBlock rowOK 3427 5
def b506 := checkedBlock rowOK 3432 7
def b507 := checkedBlock rowOK 3439 4
def b508 := checkedBlock rowOK 3443 6
def b509 := checkedBlock rowOK 3449 4
def b510 := checkedBlock rowOK 3453 1
def b511 := checkedBlock rowOK 3454 7
def b512 := checkedBlock rowOK 3461 1
def b513 := checkedBlock rowOK 3462 1
def b514 := checkedBlock rowOK 3463 10
def b515 := checkedBlock rowOK 3473 2
def b516 := checkedBlock rowOK 3475 4
def b517 := checkedBlock rowOK 3479 1
def b518 := checkedBlock rowOK 3480 4
def b519 := checkedBlock rowOK 3484 1
def b520 := checkedBlock rowOK 3485 1
def b521 := checkedBlock rowOK 3486 15
def b522 := checkedBlock rowOK 3501 9
def b523 := checkedBlock rowOK 3510 4
def b524 := checkedBlock rowOK 3514 1
def b525 := checkedBlock rowOK 3515 2
def b526 := checkedBlock rowOK 3517 1
def b527 := checkedBlock rowOK 3518 5
def b528 := checkedBlock rowOK 3523 14
def b529 := checkedBlock rowOK 3537 12
def b530 := checkedBlock rowOK 3549 1
def b531 := checkedBlock rowOK 3550 5
def b532 := checkedBlock rowOK 3555 14
def b533 := checkedBlock rowOK 3569 10
def b534 := checkedBlock rowOK 3579 1
def b535 := checkedBlock rowOK 3580 4
def b536 := checkedBlock rowOK 3584 6
def b537 := checkedBlock rowOK 3590 3
def b538 := checkedBlock rowOK 3593 9
def b539 := checkedBlock rowOK 3602 14
def b540 := checkedBlock rowOK 3616 11
def b541 := checkedBlock rowOK 3627 10
def b542 := checkedBlock rowOK 3637 15
def b543 := checkedBlock rowOK 3652 11
def b544 := checkedBlock rowOK 3663 10
def b545 := checkedBlock rowOK 3673 5
def b546 := checkedBlock rowOK 3678 1
def b547 := checkedBlock rowOK 3679 3
def b548 := checkedBlock rowOK 3682 1
def b549 := checkedBlock rowOK 3683 1
theorem group9 : RowSpan rowOK 3355 3684 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b495.checked (PrimePower.RowSpan.join b496.checked b497.checked)) (PrimePower.RowSpan.join b498.checked (PrimePower.RowSpan.join b499.checked b500.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b501.checked (PrimePower.RowSpan.join b502.checked b503.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b504.checked b505.checked) (PrimePower.RowSpan.join b506.checked b507.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b508.checked (PrimePower.RowSpan.join b509.checked b510.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b511.checked b512.checked) (PrimePower.RowSpan.join b513.checked b514.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b515.checked (PrimePower.RowSpan.join b516.checked b517.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b518.checked b519.checked) (PrimePower.RowSpan.join b520.checked b521.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b522.checked (PrimePower.RowSpan.join b523.checked b524.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b525.checked b526.checked) (PrimePower.RowSpan.join b527.checked b528.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b529.checked (PrimePower.RowSpan.join b530.checked b531.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b532.checked b533.checked) (PrimePower.RowSpan.join b534.checked b535.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b536.checked (PrimePower.RowSpan.join b537.checked b538.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b539.checked b540.checked) (PrimePower.RowSpan.join b541.checked b542.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b543.checked (PrimePower.RowSpan.join b544.checked b545.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b546.checked b547.checked) (PrimePower.RowSpan.join b548.checked b549.checked))))))
def b550 := checkedBlock rowOK 3684 15
def b551 := checkedBlock rowOK 3699 1
def b552 := checkedBlock rowOK 3700 1
def b553 := checkedBlock rowOK 3701 3
def b554 := checkedBlock rowOK 3704 5
def b555 := checkedBlock rowOK 3709 3
def b556 := checkedBlock rowOK 3712 6
def b557 := checkedBlock rowOK 3718 11
def b558 := checkedBlock rowOK 3729 13
def b559 := checkedBlock rowOK 3742 19
def b560 := checkedBlock rowOK 3761 9
def b561 := checkedBlock rowOK 3770 1
def b562 := checkedBlock rowOK 3771 10
def b563 := checkedBlock rowOK 3781 8
def b564 := checkedBlock rowOK 3789 3
def b565 := checkedBlock rowOK 3792 1
def b566 := checkedBlock rowOK 3793 7
def b567 := checkedBlock rowOK 3800 1
def b568 := checkedBlock rowOK 3801 8
def b569 := checkedBlock rowOK 3809 8
def b570 := checkedBlock rowOK 3817 1
def b571 := checkedBlock rowOK 3818 9
def b572 := checkedBlock rowOK 3827 2
def b573 := checkedBlock rowOK 3829 5
def b574 := checkedBlock rowOK 3834 6
def b575 := checkedBlock rowOK 3840 1
def b576 := checkedBlock rowOK 3841 10
def b577 := checkedBlock rowOK 3851 10
def b578 := checkedBlock rowOK 3861 15
def b579 := checkedBlock rowOK 3876 1
def b580 := checkedBlock rowOK 3877 1
def b581 := checkedBlock rowOK 3878 16
def b582 := checkedBlock rowOK 3894 10
def b583 := checkedBlock rowOK 3904 4
def b584 := checkedBlock rowOK 3908 14
def b585 := checkedBlock rowOK 3922 9
def b586 := checkedBlock rowOK 3931 10
def b587 := checkedBlock rowOK 3941 1
def b588 := checkedBlock rowOK 3942 15
def b589 := checkedBlock rowOK 3957 20
def b590 := checkedBlock rowOK 3977 1
def b591 := checkedBlock rowOK 3978 5
def b592 := checkedBlock rowOK 3983 13
def b593 := checkedBlock rowOK 3996 1
def b594 := checkedBlock rowOK 3997 13
def b595 := checkedBlock rowOK 4010 14
def b596 := checkedBlock rowOK 4024 11
def b597 := checkedBlock rowOK 4035 19
def b598 := checkedBlock rowOK 4054 10
def b599 := checkedBlock rowOK 4064 10
def b600 := checkedBlock rowOK 4074 7
def b601 := checkedBlock rowOK 4081 14
def b602 := checkedBlock rowOK 4095 11
def b603 := checkedBlock rowOK 4106 13
def b604 := checkedBlock rowOK 4119 8
theorem group10 : RowSpan rowOK 3684 4127 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b550.checked (PrimePower.RowSpan.join b551.checked b552.checked)) (PrimePower.RowSpan.join b553.checked (PrimePower.RowSpan.join b554.checked b555.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b556.checked (PrimePower.RowSpan.join b557.checked b558.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b559.checked b560.checked) (PrimePower.RowSpan.join b561.checked b562.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b563.checked (PrimePower.RowSpan.join b564.checked b565.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b566.checked b567.checked) (PrimePower.RowSpan.join b568.checked b569.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b570.checked (PrimePower.RowSpan.join b571.checked b572.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b573.checked b574.checked) (PrimePower.RowSpan.join b575.checked b576.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b577.checked (PrimePower.RowSpan.join b578.checked b579.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b580.checked b581.checked) (PrimePower.RowSpan.join b582.checked b583.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b584.checked (PrimePower.RowSpan.join b585.checked b586.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b587.checked b588.checked) (PrimePower.RowSpan.join b589.checked b590.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b591.checked (PrimePower.RowSpan.join b592.checked b593.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b594.checked b595.checked) (PrimePower.RowSpan.join b596.checked b597.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b598.checked (PrimePower.RowSpan.join b599.checked b600.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b601.checked b602.checked) (PrimePower.RowSpan.join b603.checked b604.checked))))))
def b605 := checkedBlock rowOK 4127 2
def b606 := checkedBlock rowOK 4129 5
def b607 := checkedBlock rowOK 4134 9
def b608 := checkedBlock rowOK 4143 11
def b609 := checkedBlock rowOK 4154 11
def b610 := checkedBlock rowOK 4165 10
def b611 := checkedBlock rowOK 4175 12
def b612 := checkedBlock rowOK 4187 12
def b613 := checkedBlock rowOK 4199 13
def b614 := checkedBlock rowOK 4212 8
def b615 := checkedBlock rowOK 4220 14
def b616 := checkedBlock rowOK 4234 12
def b617 := checkedBlock rowOK 4246 26
def b618 := checkedBlock rowOK 4272 3
def b619 := checkedBlock rowOK 4275 17
def b620 := checkedBlock rowOK 4292 1
def b621 := checkedBlock rowOK 4293 1
def b622 := checkedBlock rowOK 4294 5
def b623 := checkedBlock rowOK 4299 1
def b624 := checkedBlock rowOK 4300 7
def b625 := checkedBlock rowOK 4307 1
def b626 := checkedBlock rowOK 4308 6
def b627 := checkedBlock rowOK 4314 2
def b628 := checkedBlock rowOK 4316 6
def b629 := checkedBlock rowOK 4322 11
def b630 := checkedBlock rowOK 4333 16
def b631 := checkedBlock rowOK 4349 4
def b632 := checkedBlock rowOK 4353 4
def b633 := checkedBlock rowOK 4357 2
def b634 := checkedBlock rowOK 4359 1
def b635 := checkedBlock rowOK 4360 13
def b636 := checkedBlock rowOK 4373 14
def b637 := checkedBlock rowOK 4387 1
def b638 := checkedBlock rowOK 4388 8
def b639 := checkedBlock rowOK 4396 6
def b640 := checkedBlock rowOK 4402 10
def b641 := checkedBlock rowOK 4412 12
def b642 := checkedBlock rowOK 4424 7
def b643 := checkedBlock rowOK 4431 8
def b644 := checkedBlock rowOK 4439 14
def b645 := checkedBlock rowOK 4453 4
def b646 := checkedBlock rowOK 4457 2
def b647 := checkedBlock rowOK 4459 5
def b648 := checkedBlock rowOK 4464 1
def b649 := checkedBlock rowOK 4465 13
def b650 := checkedBlock rowOK 4478 5
def b651 := checkedBlock rowOK 4483 4
def b652 := checkedBlock rowOK 4487 12
def b653 := checkedBlock rowOK 4499 11
def b654 := checkedBlock rowOK 4510 9
def b655 := checkedBlock rowOK 4519 6
def b656 := checkedBlock rowOK 4525 1
def b657 := checkedBlock rowOK 4526 2
def b658 := checkedBlock rowOK 4528 16
def b659 := checkedBlock rowOK 4544 3
theorem group11 : RowSpan rowOK 4127 4547 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b605.checked (PrimePower.RowSpan.join b606.checked b607.checked)) (PrimePower.RowSpan.join b608.checked (PrimePower.RowSpan.join b609.checked b610.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b611.checked (PrimePower.RowSpan.join b612.checked b613.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b614.checked b615.checked) (PrimePower.RowSpan.join b616.checked b617.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b618.checked (PrimePower.RowSpan.join b619.checked b620.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b621.checked b622.checked) (PrimePower.RowSpan.join b623.checked b624.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b625.checked (PrimePower.RowSpan.join b626.checked b627.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b628.checked b629.checked) (PrimePower.RowSpan.join b630.checked b631.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b632.checked (PrimePower.RowSpan.join b633.checked b634.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b635.checked b636.checked) (PrimePower.RowSpan.join b637.checked b638.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b639.checked (PrimePower.RowSpan.join b640.checked b641.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b642.checked b643.checked) (PrimePower.RowSpan.join b644.checked b645.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b646.checked (PrimePower.RowSpan.join b647.checked b648.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b649.checked b650.checked) (PrimePower.RowSpan.join b651.checked b652.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b653.checked (PrimePower.RowSpan.join b654.checked b655.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b656.checked b657.checked) (PrimePower.RowSpan.join b658.checked b659.checked))))))
def b660 := checkedBlock rowOK 4547 4
def b661 := checkedBlock rowOK 4551 9
def b662 := checkedBlock rowOK 4560 13
def b663 := checkedBlock rowOK 4573 7
def b664 := checkedBlock rowOK 4580 15
def b665 := checkedBlock rowOK 4595 8
def b666 := checkedBlock rowOK 4603 15
def b667 := checkedBlock rowOK 4618 12
def b668 := checkedBlock rowOK 4630 9
def b669 := checkedBlock rowOK 4639 4
def b670 := checkedBlock rowOK 4643 1
def b671 := checkedBlock rowOK 4644 6
def b672 := checkedBlock rowOK 4650 1
def b673 := checkedBlock rowOK 4651 14
def b674 := checkedBlock rowOK 4665 1
def b675 := checkedBlock rowOK 4666 10
def b676 := checkedBlock rowOK 4676 1
def b677 := checkedBlock rowOK 4677 2
def b678 := checkedBlock rowOK 4679 8
def b679 := checkedBlock rowOK 4687 5
def b680 := checkedBlock rowOK 4692 1
def b681 := checkedBlock rowOK 4693 15
def b682 := checkedBlock rowOK 4708 6
def b683 := checkedBlock rowOK 4714 1
def b684 := checkedBlock rowOK 4715 8
def b685 := checkedBlock rowOK 4723 8
def b686 := checkedBlock rowOK 4731 6
def b687 := checkedBlock rowOK 4737 1
def b688 := checkedBlock rowOK 4738 16
def b689 := checkedBlock rowOK 4754 8
def b690 := checkedBlock rowOK 4762 5
def b691 := checkedBlock rowOK 4767 6
def b692 := checkedBlock rowOK 4773 10
def b693 := checkedBlock rowOK 4783 4
def b694 := checkedBlock rowOK 4787 1
def b695 := checkedBlock rowOK 4788 11
def b696 := checkedBlock rowOK 4799 8
def b697 := checkedBlock rowOK 4807 9
def b698 := checkedBlock rowOK 4816 2
def b699 := checkedBlock rowOK 4818 3
def b700 := checkedBlock rowOK 4821 9
def b701 := checkedBlock rowOK 4830 14
def b702 := checkedBlock rowOK 4844 11
def b703 := checkedBlock rowOK 4855 2
def b704 := checkedBlock rowOK 4857 5
def b705 := checkedBlock rowOK 4862 5
def b706 := checkedBlock rowOK 4867 1
def b707 := checkedBlock rowOK 4868 7
def b708 := checkedBlock rowOK 4875 2
def b709 := checkedBlock rowOK 4877 5
def b710 := checkedBlock rowOK 4882 1
def b711 := checkedBlock rowOK 4883 5
def b712 := checkedBlock rowOK 4888 9
def b713 := checkedBlock rowOK 4897 11
def b714 := checkedBlock rowOK 4908 4
theorem group12 : RowSpan rowOK 4547 4912 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b660.checked (PrimePower.RowSpan.join b661.checked b662.checked)) (PrimePower.RowSpan.join b663.checked (PrimePower.RowSpan.join b664.checked b665.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b666.checked (PrimePower.RowSpan.join b667.checked b668.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b669.checked b670.checked) (PrimePower.RowSpan.join b671.checked b672.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b673.checked (PrimePower.RowSpan.join b674.checked b675.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b676.checked b677.checked) (PrimePower.RowSpan.join b678.checked b679.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b680.checked (PrimePower.RowSpan.join b681.checked b682.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b683.checked b684.checked) (PrimePower.RowSpan.join b685.checked b686.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b687.checked (PrimePower.RowSpan.join b688.checked b689.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b690.checked b691.checked) (PrimePower.RowSpan.join b692.checked b693.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b694.checked (PrimePower.RowSpan.join b695.checked b696.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b697.checked b698.checked) (PrimePower.RowSpan.join b699.checked b700.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b701.checked (PrimePower.RowSpan.join b702.checked b703.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b704.checked b705.checked) (PrimePower.RowSpan.join b706.checked b707.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b708.checked (PrimePower.RowSpan.join b709.checked b710.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b711.checked b712.checked) (PrimePower.RowSpan.join b713.checked b714.checked))))))
def b715 := checkedBlock rowOK 4912 6
def b716 := checkedBlock rowOK 4918 13
def b717 := checkedBlock rowOK 4931 17
def b718 := checkedBlock rowOK 4948 1
def b719 := checkedBlock rowOK 4949 9
def b720 := checkedBlock rowOK 4958 1
def b721 := checkedBlock rowOK 4959 4
def b722 := checkedBlock rowOK 4963 3
def b723 := checkedBlock rowOK 4966 15
def b724 := checkedBlock rowOK 4981 9
def b725 := checkedBlock rowOK 4990 8
def b726 := checkedBlock rowOK 4998 18
def b727 := checkedBlock rowOK 5016 16
def b728 := checkedBlock rowOK 5032 6
def b729 := checkedBlock rowOK 5038 7
def b730 := checkedBlock rowOK 5045 2
def b731 := checkedBlock rowOK 5047 13
def b732 := checkedBlock rowOK 5060 1
def b733 := checkedBlock rowOK 5061 4
def b734 := checkedBlock rowOK 5065 6
def b735 := checkedBlock rowOK 5071 1
def b736 := checkedBlock rowOK 5072 11
def b737 := checkedBlock rowOK 5083 8
def b738 := checkedBlock rowOK 5091 17
def b739 := checkedBlock rowOK 5108 1
def b740 := checkedBlock rowOK 5109 1
def b741 := checkedBlock rowOK 5110 6
def b742 := checkedBlock rowOK 5116 3
def b743 := checkedBlock rowOK 5119 1
def b744 := checkedBlock rowOK 5120 16
def b745 := checkedBlock rowOK 5136 6
def b746 := checkedBlock rowOK 5142 12
def b747 := checkedBlock rowOK 5154 4
def b748 := checkedBlock rowOK 5158 2
def b749 := checkedBlock rowOK 5160 1
def b750 := checkedBlock rowOK 5161 8
def b751 := checkedBlock rowOK 5169 1
def b752 := checkedBlock rowOK 5170 13
def b753 := checkedBlock rowOK 5183 6
def b754 := checkedBlock rowOK 5189 1
def b755 := checkedBlock rowOK 5190 12
def b756 := checkedBlock rowOK 5202 11
def b757 := checkedBlock rowOK 5213 10
def b758 := checkedBlock rowOK 5223 12
def b759 := checkedBlock rowOK 5235 7
def b760 := checkedBlock rowOK 5242 9
def b761 := checkedBlock rowOK 5251 9
def b762 := checkedBlock rowOK 5260 5
def b763 := checkedBlock rowOK 5265 4
def b764 := checkedBlock rowOK 5269 12
def b765 := checkedBlock rowOK 5281 1
def b766 := checkedBlock rowOK 5282 10
def b767 := checkedBlock rowOK 5292 4
def b768 := checkedBlock rowOK 5296 4
def b769 := checkedBlock rowOK 5300 4
theorem group13 : RowSpan rowOK 4912 5304 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b715.checked (PrimePower.RowSpan.join b716.checked b717.checked)) (PrimePower.RowSpan.join b718.checked (PrimePower.RowSpan.join b719.checked b720.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b721.checked (PrimePower.RowSpan.join b722.checked b723.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b724.checked b725.checked) (PrimePower.RowSpan.join b726.checked b727.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b728.checked (PrimePower.RowSpan.join b729.checked b730.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b731.checked b732.checked) (PrimePower.RowSpan.join b733.checked b734.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b735.checked (PrimePower.RowSpan.join b736.checked b737.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b738.checked b739.checked) (PrimePower.RowSpan.join b740.checked b741.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b742.checked (PrimePower.RowSpan.join b743.checked b744.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b745.checked b746.checked) (PrimePower.RowSpan.join b747.checked b748.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b749.checked (PrimePower.RowSpan.join b750.checked b751.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b752.checked b753.checked) (PrimePower.RowSpan.join b754.checked b755.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b756.checked (PrimePower.RowSpan.join b757.checked b758.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b759.checked b760.checked) (PrimePower.RowSpan.join b761.checked b762.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b763.checked (PrimePower.RowSpan.join b764.checked b765.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b766.checked b767.checked) (PrimePower.RowSpan.join b768.checked b769.checked))))))
def b770 := checkedBlock rowOK 5304 6
def b771 := checkedBlock rowOK 5310 15
def b772 := checkedBlock rowOK 5325 13
def b773 := checkedBlock rowOK 5338 8
def b774 := checkedBlock rowOK 5346 1
def b775 := checkedBlock rowOK 5347 9
def b776 := checkedBlock rowOK 5356 14
def b777 := checkedBlock rowOK 5370 2
def b778 := checkedBlock rowOK 5372 8
def b779 := checkedBlock rowOK 5380 1
def b780 := checkedBlock rowOK 5381 6
def b781 := checkedBlock rowOK 5387 1
def b782 := checkedBlock rowOK 5388 13
def b783 := checkedBlock rowOK 5401 6
def b784 := checkedBlock rowOK 5407 5
def b785 := checkedBlock rowOK 5412 5
def b786 := checkedBlock rowOK 5417 13
def b787 := checkedBlock rowOK 5430 1
def b788 := checkedBlock rowOK 5431 6
def b789 := checkedBlock rowOK 5437 9
def b790 := checkedBlock rowOK 5446 4
def b791 := checkedBlock rowOK 5450 7
def b792 := checkedBlock rowOK 5457 8
def b793 := checkedBlock rowOK 5465 1
def b794 := checkedBlock rowOK 5466 17
def b795 := checkedBlock rowOK 5483 9
def b796 := checkedBlock rowOK 5492 4
def b797 := checkedBlock rowOK 5496 1
def b798 := checkedBlock rowOK 5497 8
def b799 := checkedBlock rowOK 5505 5
def b800 := checkedBlock rowOK 5510 2
def b801 := checkedBlock rowOK 5512 17
def b802 := checkedBlock rowOK 5529 1
def b803 := checkedBlock rowOK 5530 8
def b804 := checkedBlock rowOK 5538 9
def b805 := checkedBlock rowOK 5547 2
def b806 := checkedBlock rowOK 5549 9
def b807 := checkedBlock rowOK 5558 1
def b808 := checkedBlock rowOK 5559 5
def b809 := checkedBlock rowOK 5564 16
def b810 := checkedBlock rowOK 5580 18
def b811 := checkedBlock rowOK 5598 7
def b812 := checkedBlock rowOK 5605 8
def b813 := checkedBlock rowOK 5613 12
def b814 := checkedBlock rowOK 5625 7
def b815 := checkedBlock rowOK 5632 1
def b816 := checkedBlock rowOK 5633 9
def b817 := checkedBlock rowOK 5642 14
def b818 := checkedBlock rowOK 5656 11
def b819 := checkedBlock rowOK 5667 6
def b820 := checkedBlock rowOK 5673 20
def b821 := checkedBlock rowOK 5693 12
def b822 := checkedBlock rowOK 5705 7
def b823 := checkedBlock rowOK 5712 5
def b824 := checkedBlock rowOK 5717 5
theorem group14 : RowSpan rowOK 5304 5722 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b770.checked (PrimePower.RowSpan.join b771.checked b772.checked)) (PrimePower.RowSpan.join b773.checked (PrimePower.RowSpan.join b774.checked b775.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b776.checked (PrimePower.RowSpan.join b777.checked b778.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b779.checked b780.checked) (PrimePower.RowSpan.join b781.checked b782.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b783.checked (PrimePower.RowSpan.join b784.checked b785.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b786.checked b787.checked) (PrimePower.RowSpan.join b788.checked b789.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b790.checked (PrimePower.RowSpan.join b791.checked b792.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b793.checked b794.checked) (PrimePower.RowSpan.join b795.checked b796.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b797.checked (PrimePower.RowSpan.join b798.checked b799.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b800.checked b801.checked) (PrimePower.RowSpan.join b802.checked b803.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b804.checked (PrimePower.RowSpan.join b805.checked b806.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b807.checked b808.checked) (PrimePower.RowSpan.join b809.checked b810.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b811.checked (PrimePower.RowSpan.join b812.checked b813.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b814.checked b815.checked) (PrimePower.RowSpan.join b816.checked b817.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b818.checked (PrimePower.RowSpan.join b819.checked b820.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b821.checked b822.checked) (PrimePower.RowSpan.join b823.checked b824.checked))))))
def b825 := checkedBlock rowOK 5722 17
def b826 := checkedBlock rowOK 5739 1
def b827 := checkedBlock rowOK 5740 7
def b828 := checkedBlock rowOK 5747 1
def b829 := checkedBlock rowOK 5748 5
def b830 := checkedBlock rowOK 5753 13
def b831 := checkedBlock rowOK 5766 5
def b832 := checkedBlock rowOK 5771 5
def b833 := checkedBlock rowOK 5776 1
def b834 := checkedBlock rowOK 5777 11
def b835 := checkedBlock rowOK 5788 3
def b836 := checkedBlock rowOK 5791 4
def b837 := checkedBlock rowOK 5795 3
def b838 := checkedBlock rowOK 5798 13
def b839 := checkedBlock rowOK 5811 15
def b840 := checkedBlock rowOK 5826 6
def b841 := checkedBlock rowOK 5832 6
def b842 := checkedBlock rowOK 5838 1
def b843 := checkedBlock rowOK 5839 6
def b844 := checkedBlock rowOK 5845 1
def b845 := checkedBlock rowOK 5846 8
def b846 := checkedBlock rowOK 5854 3
def b847 := checkedBlock rowOK 5857 1
def b848 := checkedBlock rowOK 5858 5
def b849 := checkedBlock rowOK 5863 1
def b850 := checkedBlock rowOK 5864 6
def b851 := checkedBlock rowOK 5870 1
def b852 := checkedBlock rowOK 5871 2
def b853 := checkedBlock rowOK 5873 1
def b854 := checkedBlock rowOK 5874 19
def b855 := checkedBlock rowOK 5893 3
def b856 := checkedBlock rowOK 5896 1
def b857 := checkedBlock rowOK 5897 5
def b858 := checkedBlock rowOK 5902 10
def b859 := checkedBlock rowOK 5912 7
def b860 := checkedBlock rowOK 5919 6
def b861 := checkedBlock rowOK 5925 2
def b862 := checkedBlock rowOK 5927 12
def b863 := checkedBlock rowOK 5939 4
def b864 := checkedBlock rowOK 5943 8
def b865 := checkedBlock rowOK 5951 6
def b866 := checkedBlock rowOK 5957 1
def b867 := checkedBlock rowOK 5958 12
def b868 := checkedBlock rowOK 5970 6
def b869 := checkedBlock rowOK 5976 2
def b870 := checkedBlock rowOK 5978 6
def b871 := checkedBlock rowOK 5984 1
def b872 := checkedBlock rowOK 5985 14
def b873 := checkedBlock rowOK 5999 8
def b874 := checkedBlock rowOK 6007 9
def b875 := checkedBlock rowOK 6016 1
def b876 := checkedBlock rowOK 6017 9
def b877 := checkedBlock rowOK 6026 4
def b878 := checkedBlock rowOK 6030 8
def b879 := checkedBlock rowOK 6038 10
theorem group15 : RowSpan rowOK 5722 6048 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b825.checked (PrimePower.RowSpan.join b826.checked b827.checked)) (PrimePower.RowSpan.join b828.checked (PrimePower.RowSpan.join b829.checked b830.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b831.checked (PrimePower.RowSpan.join b832.checked b833.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b834.checked b835.checked) (PrimePower.RowSpan.join b836.checked b837.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b838.checked (PrimePower.RowSpan.join b839.checked b840.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b841.checked b842.checked) (PrimePower.RowSpan.join b843.checked b844.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b845.checked (PrimePower.RowSpan.join b846.checked b847.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b848.checked b849.checked) (PrimePower.RowSpan.join b850.checked b851.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b852.checked (PrimePower.RowSpan.join b853.checked b854.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b855.checked b856.checked) (PrimePower.RowSpan.join b857.checked b858.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b859.checked (PrimePower.RowSpan.join b860.checked b861.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b862.checked b863.checked) (PrimePower.RowSpan.join b864.checked b865.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b866.checked (PrimePower.RowSpan.join b867.checked b868.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b869.checked b870.checked) (PrimePower.RowSpan.join b871.checked b872.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b873.checked (PrimePower.RowSpan.join b874.checked b875.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b876.checked b877.checked) (PrimePower.RowSpan.join b878.checked b879.checked))))))
def b880 := checkedBlock rowOK 6048 5
def b881 := checkedBlock rowOK 6053 13
def b882 := checkedBlock rowOK 6066 12
def b883 := checkedBlock rowOK 6078 13
def b884 := checkedBlock rowOK 6091 11
def b885 := checkedBlock rowOK 6102 4
def b886 := checkedBlock rowOK 6106 1
def b887 := checkedBlock rowOK 6107 10
def b888 := checkedBlock rowOK 6117 4
def b889 := checkedBlock rowOK 6121 1
def b890 := checkedBlock rowOK 6122 8
def b891 := checkedBlock rowOK 6130 1
def b892 := checkedBlock rowOK 6131 4
def b893 := checkedBlock rowOK 6135 1
def b894 := checkedBlock rowOK 6136 8
def b895 := checkedBlock rowOK 6144 1
def b896 := checkedBlock rowOK 6145 7
def b897 := checkedBlock rowOK 6152 6
def b898 := checkedBlock rowOK 6158 3
def b899 := checkedBlock rowOK 6161 8
def b900 := checkedBlock rowOK 6169 4
def b901 := checkedBlock rowOK 6173 8
def b902 := checkedBlock rowOK 6181 5
def b903 := checkedBlock rowOK 6186 2
def b904 := checkedBlock rowOK 6188 9
def b905 := checkedBlock rowOK 6197 7
def b906 := checkedBlock rowOK 6204 1
def b907 := checkedBlock rowOK 6205 3
def b908 := checkedBlock rowOK 6208 1
def b909 := checkedBlock rowOK 6209 12
def b910 := checkedBlock rowOK 6221 1
def b911 := checkedBlock rowOK 6222 10
def b912 := checkedBlock rowOK 6232 7
def b913 := checkedBlock rowOK 6239 6
def b914 := checkedBlock rowOK 6245 1
def b915 := checkedBlock rowOK 6246 1
def b916 := checkedBlock rowOK 6247 1
def b917 := checkedBlock rowOK 6248 5
def b918 := checkedBlock rowOK 6253 2
def b919 := checkedBlock rowOK 6255 14
def b920 := checkedBlock rowOK 6269 15
def b921 := checkedBlock rowOK 6284 17
def b922 := checkedBlock rowOK 6301 1
def b923 := checkedBlock rowOK 6302 19
def b924 := checkedBlock rowOK 6321 7
def b925 := checkedBlock rowOK 6328 1
def b926 := checkedBlock rowOK 6329 9
def b927 := checkedBlock rowOK 6338 1
def b928 := checkedBlock rowOK 6339 6
def b929 := checkedBlock rowOK 6345 13
def b930 := checkedBlock rowOK 6358 7
def b931 := checkedBlock rowOK 6365 6
def b932 := checkedBlock rowOK 6371 4
def b933 := checkedBlock rowOK 6375 7
def b934 := checkedBlock rowOK 6382 4
theorem group16 : RowSpan rowOK 6048 6386 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b880.checked (PrimePower.RowSpan.join b881.checked b882.checked)) (PrimePower.RowSpan.join b883.checked (PrimePower.RowSpan.join b884.checked b885.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b886.checked (PrimePower.RowSpan.join b887.checked b888.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b889.checked b890.checked) (PrimePower.RowSpan.join b891.checked b892.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b893.checked (PrimePower.RowSpan.join b894.checked b895.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b896.checked b897.checked) (PrimePower.RowSpan.join b898.checked b899.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b900.checked (PrimePower.RowSpan.join b901.checked b902.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b903.checked b904.checked) (PrimePower.RowSpan.join b905.checked b906.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b907.checked (PrimePower.RowSpan.join b908.checked b909.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b910.checked b911.checked) (PrimePower.RowSpan.join b912.checked b913.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b914.checked (PrimePower.RowSpan.join b915.checked b916.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b917.checked b918.checked) (PrimePower.RowSpan.join b919.checked b920.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b921.checked (PrimePower.RowSpan.join b922.checked b923.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b924.checked b925.checked) (PrimePower.RowSpan.join b926.checked b927.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b928.checked (PrimePower.RowSpan.join b929.checked b930.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b931.checked b932.checked) (PrimePower.RowSpan.join b933.checked b934.checked))))))
def b935 := checkedBlock rowOK 6386 1
def b936 := checkedBlock rowOK 6387 8
def b937 := checkedBlock rowOK 6395 10
def b938 := checkedBlock rowOK 6405 1
def b939 := checkedBlock rowOK 6406 21
def b940 := checkedBlock rowOK 6427 4
def b941 := checkedBlock rowOK 6431 3
def b942 := checkedBlock rowOK 6434 10
def b943 := checkedBlock rowOK 6444 3
def b944 := checkedBlock rowOK 6447 10
def b945 := checkedBlock rowOK 6457 9
def b946 := checkedBlock rowOK 6466 8
def b947 := checkedBlock rowOK 6474 1
def b948 := checkedBlock rowOK 6475 6
def b949 := checkedBlock rowOK 6481 1
def b950 := checkedBlock rowOK 6482 3
def b951 := checkedBlock rowOK 6485 12
def b952 := checkedBlock rowOK 6497 10
def b953 := checkedBlock rowOK 6507 4
def b954 := checkedBlock rowOK 6511 1
def b955 := checkedBlock rowOK 6512 12
def b956 := checkedBlock rowOK 6524 1
def b957 := checkedBlock rowOK 6525 2
def b958 := checkedBlock rowOK 6527 9
def b959 := checkedBlock rowOK 6536 4
def b960 := checkedBlock rowOK 6540 1
def b961 := checkedBlock rowOK 6541 8
def b962 := checkedBlock rowOK 6549 4
def b963 := checkedBlock rowOK 6553 6
def b964 := checkedBlock rowOK 6559 4
def b965 := checkedBlock rowOK 6563 5
def b966 := checkedBlock rowOK 6568 6
def b967 := checkedBlock rowOK 6574 1
def b968 := checkedBlock rowOK 6575 13
def b969 := checkedBlock rowOK 6588 1
def b970 := checkedBlock rowOK 6589 15
def b971 := checkedBlock rowOK 6604 8
def b972 := checkedBlock rowOK 6612 18
def b973 := checkedBlock rowOK 6630 2
def b974 := checkedBlock rowOK 6632 1
def b975 := checkedBlock rowOK 6633 6
def b976 := checkedBlock rowOK 6639 4
def b977 := checkedBlock rowOK 6643 1
def b978 := checkedBlock rowOK 6644 1
def b979 := checkedBlock rowOK 6645 1
def b980 := checkedBlock rowOK 6646 12
def b981 := checkedBlock rowOK 6658 3
def b982 := checkedBlock rowOK 6661 1
def b983 := checkedBlock rowOK 6662 5
def b984 := checkedBlock rowOK 6667 1
def b985 := checkedBlock rowOK 6668 6
def b986 := checkedBlock rowOK 6674 5
def b987 := checkedBlock rowOK 6679 5
def b988 := checkedBlock rowOK 6684 4
def b989 := checkedBlock rowOK 6688 3
theorem group17 : RowSpan rowOK 6386 6691 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b935.checked (PrimePower.RowSpan.join b936.checked b937.checked)) (PrimePower.RowSpan.join b938.checked (PrimePower.RowSpan.join b939.checked b940.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b941.checked (PrimePower.RowSpan.join b942.checked b943.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b944.checked b945.checked) (PrimePower.RowSpan.join b946.checked b947.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b948.checked (PrimePower.RowSpan.join b949.checked b950.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b951.checked b952.checked) (PrimePower.RowSpan.join b953.checked b954.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b955.checked (PrimePower.RowSpan.join b956.checked b957.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b958.checked b959.checked) (PrimePower.RowSpan.join b960.checked b961.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b962.checked (PrimePower.RowSpan.join b963.checked b964.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b965.checked b966.checked) (PrimePower.RowSpan.join b967.checked b968.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b969.checked (PrimePower.RowSpan.join b970.checked b971.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b972.checked b973.checked) (PrimePower.RowSpan.join b974.checked b975.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b976.checked (PrimePower.RowSpan.join b977.checked b978.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b979.checked b980.checked) (PrimePower.RowSpan.join b981.checked b982.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b983.checked (PrimePower.RowSpan.join b984.checked b985.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b986.checked b987.checked) (PrimePower.RowSpan.join b988.checked b989.checked))))))
def b990 := checkedBlock rowOK 6691 1
def b991 := checkedBlock rowOK 6692 13
def b992 := checkedBlock rowOK 6705 7
def b993 := checkedBlock rowOK 6712 1
def b994 := checkedBlock rowOK 6713 8
def b995 := checkedBlock rowOK 6721 6
def b996 := checkedBlock rowOK 6727 1
def b997 := checkedBlock rowOK 6728 3
def b998 := checkedBlock rowOK 6731 1
def b999 := checkedBlock rowOK 6732 13
def b1000 := checkedBlock rowOK 6745 1
def b1001 := checkedBlock rowOK 6746 16
def b1002 := checkedBlock rowOK 6762 4
def b1003 := checkedBlock rowOK 6766 1
def b1004 := checkedBlock rowOK 6767 3
def b1005 := checkedBlock rowOK 6770 7
def b1006 := checkedBlock rowOK 6777 10
def b1007 := checkedBlock rowOK 6787 1
def b1008 := checkedBlock rowOK 6788 10
def b1009 := checkedBlock rowOK 6798 8
def b1010 := checkedBlock rowOK 6806 8
def b1011 := checkedBlock rowOK 6814 1
def b1012 := checkedBlock rowOK 6815 2
def b1013 := checkedBlock rowOK 6817 1
def b1014 := checkedBlock rowOK 6818 10
def b1015 := checkedBlock rowOK 6828 23
def b1016 := checkedBlock rowOK 6851 9
def b1017 := checkedBlock rowOK 6860 1
def b1018 := checkedBlock rowOK 6861 12
def b1019 := checkedBlock rowOK 6873 4
def b1020 := checkedBlock rowOK 6877 11
def b1021 := checkedBlock rowOK 6888 9
def b1022 := checkedBlock rowOK 6897 13
def b1023 := checkedBlock rowOK 6910 5
def b1024 := checkedBlock rowOK 6915 1
def b1025 := checkedBlock rowOK 6916 7
def b1026 := checkedBlock rowOK 6923 1
def b1027 := checkedBlock rowOK 6924 10
def b1028 := checkedBlock rowOK 6934 6
def b1029 := checkedBlock rowOK 6940 7
def b1030 := checkedBlock rowOK 6947 10
def b1031 := checkedBlock rowOK 6957 10
def b1032 := checkedBlock rowOK 6967 9
def b1033 := checkedBlock rowOK 6976 1
def b1034 := checkedBlock rowOK 6977 8
def b1035 := checkedBlock rowOK 6985 6
def b1036 := checkedBlock rowOK 6991 4
def b1037 := checkedBlock rowOK 6995 11
def b1038 := checkedBlock rowOK 7006 9
def b1039 := checkedBlock rowOK 7015 18
def b1040 := checkedBlock rowOK 7033 4
def b1041 := checkedBlock rowOK 7037 1
def b1042 := checkedBlock rowOK 7038 10
def b1043 := checkedBlock rowOK 7048 1
def b1044 := checkedBlock rowOK 7049 7
theorem group18 : RowSpan rowOK 6691 7056 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b990.checked (PrimePower.RowSpan.join b991.checked b992.checked)) (PrimePower.RowSpan.join b993.checked (PrimePower.RowSpan.join b994.checked b995.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b996.checked (PrimePower.RowSpan.join b997.checked b998.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b999.checked b1000.checked) (PrimePower.RowSpan.join b1001.checked b1002.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1003.checked (PrimePower.RowSpan.join b1004.checked b1005.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1006.checked b1007.checked) (PrimePower.RowSpan.join b1008.checked b1009.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1010.checked (PrimePower.RowSpan.join b1011.checked b1012.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1013.checked b1014.checked) (PrimePower.RowSpan.join b1015.checked b1016.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1017.checked (PrimePower.RowSpan.join b1018.checked b1019.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1020.checked b1021.checked) (PrimePower.RowSpan.join b1022.checked b1023.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1024.checked (PrimePower.RowSpan.join b1025.checked b1026.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1027.checked b1028.checked) (PrimePower.RowSpan.join b1029.checked b1030.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1031.checked (PrimePower.RowSpan.join b1032.checked b1033.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1034.checked b1035.checked) (PrimePower.RowSpan.join b1036.checked b1037.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1038.checked (PrimePower.RowSpan.join b1039.checked b1040.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1041.checked b1042.checked) (PrimePower.RowSpan.join b1043.checked b1044.checked))))))
def b1045 := checkedBlock rowOK 7056 15
def b1046 := checkedBlock rowOK 7071 8
def b1047 := checkedBlock rowOK 7079 11
def b1048 := checkedBlock rowOK 7090 10
def b1049 := checkedBlock rowOK 7100 15
def b1050 := checkedBlock rowOK 7115 3
def b1051 := checkedBlock rowOK 7118 7
def b1052 := checkedBlock rowOK 7125 4
def b1053 := checkedBlock rowOK 7129 7
def b1054 := checkedBlock rowOK 7136 12
def b1055 := checkedBlock rowOK 7148 1
def b1056 := checkedBlock rowOK 7149 7
def b1057 := checkedBlock rowOK 7156 8
def b1058 := checkedBlock rowOK 7164 3
def b1059 := checkedBlock rowOK 7167 15
def b1060 := checkedBlock rowOK 7182 7
def b1061 := checkedBlock rowOK 7189 3
def b1062 := checkedBlock rowOK 7192 5
def b1063 := checkedBlock rowOK 7197 15
def b1064 := checkedBlock rowOK 7212 11
def b1065 := checkedBlock rowOK 7223 10
def b1066 := checkedBlock rowOK 7233 6
def b1067 := checkedBlock rowOK 7239 5
def b1068 := checkedBlock rowOK 7244 19
def b1069 := checkedBlock rowOK 7263 2
def b1070 := checkedBlock rowOK 7265 2
def b1071 := checkedBlock rowOK 7267 15
def b1072 := checkedBlock rowOK 7282 5
def b1073 := checkedBlock rowOK 7287 10
def b1074 := checkedBlock rowOK 7297 4
def b1075 := checkedBlock rowOK 7301 2
def b1076 := checkedBlock rowOK 7303 11
def b1077 := checkedBlock rowOK 7314 2
def b1078 := checkedBlock rowOK 7316 1
def b1079 := checkedBlock rowOK 7317 17
def b1080 := checkedBlock rowOK 7334 14
def b1081 := checkedBlock rowOK 7348 4
def b1082 := checkedBlock rowOK 7352 1
def b1083 := checkedBlock rowOK 7353 18
def b1084 := checkedBlock rowOK 7371 16
def b1085 := checkedBlock rowOK 7387 5
def b1086 := checkedBlock rowOK 7392 3
def b1087 := checkedBlock rowOK 7395 3
def b1088 := checkedBlock rowOK 7398 8
def b1089 := checkedBlock rowOK 7406 9
def b1090 := checkedBlock rowOK 7415 16
def b1091 := checkedBlock rowOK 7431 1
def b1092 := checkedBlock rowOK 7432 6
def b1093 := checkedBlock rowOK 7438 6
def b1094 := checkedBlock rowOK 7444 4
def b1095 := checkedBlock rowOK 7448 4
def b1096 := checkedBlock rowOK 7452 2
def b1097 := checkedBlock rowOK 7454 1
def b1098 := checkedBlock rowOK 7455 13
def b1099 := checkedBlock rowOK 7468 1
theorem group19 : RowSpan rowOK 7056 7469 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1045.checked (PrimePower.RowSpan.join b1046.checked b1047.checked)) (PrimePower.RowSpan.join b1048.checked (PrimePower.RowSpan.join b1049.checked b1050.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1051.checked (PrimePower.RowSpan.join b1052.checked b1053.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1054.checked b1055.checked) (PrimePower.RowSpan.join b1056.checked b1057.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1058.checked (PrimePower.RowSpan.join b1059.checked b1060.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1061.checked b1062.checked) (PrimePower.RowSpan.join b1063.checked b1064.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1065.checked (PrimePower.RowSpan.join b1066.checked b1067.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1068.checked b1069.checked) (PrimePower.RowSpan.join b1070.checked b1071.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1072.checked (PrimePower.RowSpan.join b1073.checked b1074.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1075.checked b1076.checked) (PrimePower.RowSpan.join b1077.checked b1078.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1079.checked (PrimePower.RowSpan.join b1080.checked b1081.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1082.checked b1083.checked) (PrimePower.RowSpan.join b1084.checked b1085.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1086.checked (PrimePower.RowSpan.join b1087.checked b1088.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1089.checked b1090.checked) (PrimePower.RowSpan.join b1091.checked b1092.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1093.checked (PrimePower.RowSpan.join b1094.checked b1095.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1096.checked b1097.checked) (PrimePower.RowSpan.join b1098.checked b1099.checked))))))
def b1100 := checkedBlock rowOK 7469 5
def b1101 := checkedBlock rowOK 7474 1
def b1102 := checkedBlock rowOK 7475 8
def b1103 := checkedBlock rowOK 7483 6
def b1104 := checkedBlock rowOK 7489 1
def b1105 := checkedBlock rowOK 7490 6
def b1106 := checkedBlock rowOK 7496 12
def b1107 := checkedBlock rowOK 7508 1
def b1108 := checkedBlock rowOK 7509 4
def b1109 := checkedBlock rowOK 7513 15
def b1110 := checkedBlock rowOK 7528 18
def b1111 := checkedBlock rowOK 7546 11
def b1112 := checkedBlock rowOK 7557 6
def b1113 := checkedBlock rowOK 7563 1
def b1114 := checkedBlock rowOK 7564 7
def b1115 := checkedBlock rowOK 7571 7
def b1116 := checkedBlock rowOK 7578 9
def b1117 := checkedBlock rowOK 7587 10
def b1118 := checkedBlock rowOK 7597 11
def b1119 := checkedBlock rowOK 7608 13
def b1120 := checkedBlock rowOK 7621 9
def b1121 := checkedBlock rowOK 7630 9
def b1122 := checkedBlock rowOK 7639 8
def b1123 := checkedBlock rowOK 7647 9
def b1124 := checkedBlock rowOK 7656 4
def b1125 := checkedBlock rowOK 7660 10
def b1126 := checkedBlock rowOK 7670 14
def b1127 := checkedBlock rowOK 7684 1
def b1128 := checkedBlock rowOK 7685 4
def b1129 := checkedBlock rowOK 7689 9
def b1130 := checkedBlock rowOK 7698 3
def b1131 := checkedBlock rowOK 7701 1
def b1132 := checkedBlock rowOK 7702 11
def b1133 := checkedBlock rowOK 7713 5
def b1134 := checkedBlock rowOK 7718 8
def b1135 := checkedBlock rowOK 7726 5
def b1136 := checkedBlock rowOK 7731 4
def b1137 := checkedBlock rowOK 7735 9
def b1138 := checkedBlock rowOK 7744 15
def b1139 := checkedBlock rowOK 7759 9
def b1140 := checkedBlock rowOK 7768 5
def b1141 := checkedBlock rowOK 7773 1
def b1142 := checkedBlock rowOK 7774 1
def b1143 := checkedBlock rowOK 7775 2
def b1144 := checkedBlock rowOK 7777 11
def b1145 := checkedBlock rowOK 7788 3
def b1146 := checkedBlock rowOK 7791 9
def b1147 := checkedBlock rowOK 7800 5
def b1148 := checkedBlock rowOK 7805 1
def b1149 := checkedBlock rowOK 7806 3
def b1150 := checkedBlock rowOK 7809 1
def b1151 := checkedBlock rowOK 7810 1
def b1152 := checkedBlock rowOK 7811 4
def b1153 := checkedBlock rowOK 7815 1
def b1154 := checkedBlock rowOK 7816 6
theorem group20 : RowSpan rowOK 7469 7822 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1100.checked (PrimePower.RowSpan.join b1101.checked b1102.checked)) (PrimePower.RowSpan.join b1103.checked (PrimePower.RowSpan.join b1104.checked b1105.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1106.checked (PrimePower.RowSpan.join b1107.checked b1108.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1109.checked b1110.checked) (PrimePower.RowSpan.join b1111.checked b1112.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1113.checked (PrimePower.RowSpan.join b1114.checked b1115.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1116.checked b1117.checked) (PrimePower.RowSpan.join b1118.checked b1119.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1120.checked (PrimePower.RowSpan.join b1121.checked b1122.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1123.checked b1124.checked) (PrimePower.RowSpan.join b1125.checked b1126.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1127.checked (PrimePower.RowSpan.join b1128.checked b1129.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1130.checked b1131.checked) (PrimePower.RowSpan.join b1132.checked b1133.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1134.checked (PrimePower.RowSpan.join b1135.checked b1136.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1137.checked b1138.checked) (PrimePower.RowSpan.join b1139.checked b1140.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1141.checked (PrimePower.RowSpan.join b1142.checked b1143.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1144.checked b1145.checked) (PrimePower.RowSpan.join b1146.checked b1147.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1148.checked (PrimePower.RowSpan.join b1149.checked b1150.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1151.checked b1152.checked) (PrimePower.RowSpan.join b1153.checked b1154.checked))))))
def b1155 := checkedBlock rowOK 7822 6
def b1156 := checkedBlock rowOK 7828 20
def b1157 := checkedBlock rowOK 7848 4
def b1158 := checkedBlock rowOK 7852 5
def b1159 := checkedBlock rowOK 7857 1
def b1160 := checkedBlock rowOK 7858 5
def b1161 := checkedBlock rowOK 7863 1
def b1162 := checkedBlock rowOK 7864 12
def b1163 := checkedBlock rowOK 7876 6
def b1164 := checkedBlock rowOK 7882 10
def b1165 := checkedBlock rowOK 7892 7
def b1166 := checkedBlock rowOK 7899 12
def b1167 := checkedBlock rowOK 7911 10
def b1168 := checkedBlock rowOK 7921 3
def b1169 := checkedBlock rowOK 7924 1
def b1170 := checkedBlock rowOK 7925 9
def b1171 := checkedBlock rowOK 7934 1
def b1172 := checkedBlock rowOK 7935 13
def b1173 := checkedBlock rowOK 7948 9
def b1174 := checkedBlock rowOK 7957 8
def b1175 := checkedBlock rowOK 7965 2
def b1176 := checkedBlock rowOK 7967 1
def b1177 := checkedBlock rowOK 7968 3
def b1178 := checkedBlock rowOK 7971 4
def b1179 := checkedBlock rowOK 7975 9
def b1180 := checkedBlock rowOK 7984 1
def b1181 := checkedBlock rowOK 7985 4
def b1182 := checkedBlock rowOK 7989 11
def b1183 := checkedBlock rowOK 8000 2
def b1184 := checkedBlock rowOK 8002 4
def b1185 := checkedBlock rowOK 8006 4
def b1186 := checkedBlock rowOK 8010 9
def b1187 := checkedBlock rowOK 8019 12
def b1188 := checkedBlock rowOK 8031 12
def b1189 := checkedBlock rowOK 8043 7
def b1190 := checkedBlock rowOK 8050 19
def b1191 := checkedBlock rowOK 8069 11
def b1192 := checkedBlock rowOK 8080 10
def b1193 := checkedBlock rowOK 8090 6
def b1194 := checkedBlock rowOK 8096 1
def b1195 := checkedBlock rowOK 8097 8
def b1196 := checkedBlock rowOK 8105 16
def b1197 := checkedBlock rowOK 8121 1
def b1198 := checkedBlock rowOK 8122 7
def b1199 := checkedBlock rowOK 8129 1
def b1200 := checkedBlock rowOK 8130 9
def b1201 := checkedBlock rowOK 8139 1
def b1202 := checkedBlock rowOK 8140 11
def b1203 := checkedBlock rowOK 8151 15
def b1204 := checkedBlock rowOK 8166 3
def b1205 := checkedBlock rowOK 8169 1
def b1206 := checkedBlock rowOK 8170 7
def b1207 := checkedBlock rowOK 8177 1
def b1208 := checkedBlock rowOK 8178 3
def b1209 := checkedBlock rowOK 8181 5
theorem group21 : RowSpan rowOK 7822 8186 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1155.checked (PrimePower.RowSpan.join b1156.checked b1157.checked)) (PrimePower.RowSpan.join b1158.checked (PrimePower.RowSpan.join b1159.checked b1160.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1161.checked (PrimePower.RowSpan.join b1162.checked b1163.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1164.checked b1165.checked) (PrimePower.RowSpan.join b1166.checked b1167.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1168.checked (PrimePower.RowSpan.join b1169.checked b1170.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1171.checked b1172.checked) (PrimePower.RowSpan.join b1173.checked b1174.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1175.checked (PrimePower.RowSpan.join b1176.checked b1177.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1178.checked b1179.checked) (PrimePower.RowSpan.join b1180.checked b1181.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1182.checked (PrimePower.RowSpan.join b1183.checked b1184.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1185.checked b1186.checked) (PrimePower.RowSpan.join b1187.checked b1188.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1189.checked (PrimePower.RowSpan.join b1190.checked b1191.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1192.checked b1193.checked) (PrimePower.RowSpan.join b1194.checked b1195.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1196.checked (PrimePower.RowSpan.join b1197.checked b1198.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1199.checked b1200.checked) (PrimePower.RowSpan.join b1201.checked b1202.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1203.checked (PrimePower.RowSpan.join b1204.checked b1205.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1206.checked b1207.checked) (PrimePower.RowSpan.join b1208.checked b1209.checked))))))
def b1210 := checkedBlock rowOK 8186 5
def b1211 := checkedBlock rowOK 8191 1
def b1212 := checkedBlock rowOK 8192 9
def b1213 := checkedBlock rowOK 8201 1
def b1214 := checkedBlock rowOK 8202 7
def b1215 := checkedBlock rowOK 8209 1
def b1216 := checkedBlock rowOK 8210 6
def b1217 := checkedBlock rowOK 8216 9
def b1218 := checkedBlock rowOK 8225 11
def b1219 := checkedBlock rowOK 8236 8
def b1220 := checkedBlock rowOK 8244 6
def b1221 := checkedBlock rowOK 8250 7
def b1222 := checkedBlock rowOK 8257 1
def b1223 := checkedBlock rowOK 8258 5
def b1224 := checkedBlock rowOK 8263 7
def b1225 := checkedBlock rowOK 8270 8
def b1226 := checkedBlock rowOK 8278 1
def b1227 := checkedBlock rowOK 8279 4
def b1228 := checkedBlock rowOK 8283 1
def b1229 := checkedBlock rowOK 8284 16
def b1230 := checkedBlock rowOK 8300 11
def b1231 := checkedBlock rowOK 8311 12
def b1232 := checkedBlock rowOK 8323 9
def b1233 := checkedBlock rowOK 8332 7
def b1234 := checkedBlock rowOK 8339 1
def b1235 := checkedBlock rowOK 8340 18
def b1236 := checkedBlock rowOK 8358 1
def b1237 := checkedBlock rowOK 8359 2
def b1238 := checkedBlock rowOK 8361 8
def b1239 := checkedBlock rowOK 8369 9
def b1240 := checkedBlock rowOK 8378 1
def b1241 := checkedBlock rowOK 8379 8
def b1242 := checkedBlock rowOK 8387 4
def b1243 := checkedBlock rowOK 8391 1
def b1244 := checkedBlock rowOK 8392 13
def b1245 := checkedBlock rowOK 8405 7
def b1246 := checkedBlock rowOK 8412 15
def b1247 := checkedBlock rowOK 8427 11
def b1248 := checkedBlock rowOK 8438 13
theorem group22 : RowSpan rowOK 8186 8451 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1210.checked b1211.checked) (PrimePower.RowSpan.join b1212.checked b1213.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1214.checked b1215.checked) (PrimePower.RowSpan.join b1216.checked (PrimePower.RowSpan.join b1217.checked b1218.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1219.checked b1220.checked) (PrimePower.RowSpan.join b1221.checked (PrimePower.RowSpan.join b1222.checked b1223.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1224.checked b1225.checked) (PrimePower.RowSpan.join b1226.checked (PrimePower.RowSpan.join b1227.checked b1228.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1229.checked b1230.checked) (PrimePower.RowSpan.join b1231.checked (PrimePower.RowSpan.join b1232.checked b1233.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1234.checked b1235.checked) (PrimePower.RowSpan.join b1236.checked (PrimePower.RowSpan.join b1237.checked b1238.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1239.checked b1240.checked) (PrimePower.RowSpan.join b1241.checked (PrimePower.RowSpan.join b1242.checked b1243.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b1244.checked b1245.checked) (PrimePower.RowSpan.join b1246.checked (PrimePower.RowSpan.join b1247.checked b1248.checked))))))
private theorem allRows : RowSpan rowOK 0 8451 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join group0 group1) (PrimePower.RowSpan.join group2 (PrimePower.RowSpan.join group3 group4))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join group5 (PrimePower.RowSpan.join group6 group7)) (PrimePower.RowSpan.join group8 (PrimePower.RowSpan.join group9 group10)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join group11 (PrimePower.RowSpan.join group12 group13)) (PrimePower.RowSpan.join group14 (PrimePower.RowSpan.join group15 group16))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join group17 (PrimePower.RowSpan.join group18 group19)) (PrimePower.RowSpan.join group20 (PrimePower.RowSpan.join group21 group22)))))
theorem known_sound : ∀ d t l b, known d t l b = true → subtree .half 6 PrimeScan.empty d t l b = true := hit_sound _ _ atRow index 8451 allRows
def tier1At (i : ℕ) : ℕ :=
  (if i < 96 then (if i < 48 then (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x2c006060b else (if i < 2 then 0x5c00c060b else 0xdc006030a)) else (if i < 4 then 0x104007030a else (if i < 5 then 0x134006030a else 0x16c007030a))) else (if i < 9 then (if i < 7 then 0x24400f030a else (if i < 8 then 0x514007020a else 0x55c004030b)) else (if i < 10 then 0x5a400a040b else (if i < 11 then 0x6a4009020a else 0x71c0070189)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x86c006020a else (if i < 14 then 0x94c0090189 else 0x974006020a)) else (if i < 16 then 0x9f4007020a else (if i < 17 then 0xa6400a0189 else 0xd34007020a))) else (if i < 21 then (if i < 19 then 0xd3c006020a else (if i < 20 then 0x127c007020a else 0x157c006018a)) else (if i < 22 then 0x17bc010020a else (if i < 23 then 0x1964007018a else 0x1acc004018a))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 0x30d4003020b else (if i < 26 then 0x33f400a0109 else 0x3ee400c0109)) else (if i < 28 then 0x41140090109 else (if i < 29 then 0x48bc00a0109 else 0x490c0090109))) else (if i < 33 then (if i < 31 then 0x4e3400700c8 else (if i < 32 then 0x4f4c00f0109 else 0x51a400a0109)) else (if i < 34 then 0x580c00c0109 else (if i < 35 then 0x5c6c0070109 else 0x62d400c0109)))) else (if i < 42 then (if i < 39 then (if i < 37 then 0x664400900c8 else (if i < 38 then 0x724c00a00c8 else 0x966400600c9)) else (if i < 40 then 0x9e0c0090109 else (if i < 41 then 0xb1bc00700c9 else 0xe86c00900c9))) else (if i < 45 then (if i < 43 then 0xec54006010a else (if i < 44 then 0x102ac01600c8 else 0x14a14007010a)) else (if i < 46 then 0x207ec006010a else (if i < 47 then 0x29dec00400ca else 0x3319400c0088)))))) else (if i < 72 then (if i < 60 then (if i < 54 then (if i < 51 then (if i < 49 then 0x3684400f0088 else (if i < 50 then 0x3733400a0088 else 0x3a46c0100088)) else (if i < 52 then 0x3b18c00a0088 else (if i < 53 then 0x3c88400c0088 else 0x406dc00f0088))) else (if i < 57 then (if i < 55 then 0x4255400a0088 else (if i < 56 then 0x42d2400c0088 else 0x44df40100088)) else (if i < 58 then 0x458e40130088 else (if i < 59 then 0x464ec0090088 else 0x4789c00c0088)))) else (if i < 66 then (if i < 63 then (if i < 61 then 0x4c52c00f0088 else (if i < 62 then 0x4d1340150088 else 0x4e94400a0088)) else (if i < 64 then 0x504c400c0088 else (if i < 65 then 0x50d5c0160088 else 0x519640100088))) else (if i < 69 then (if i < 67 then 0x5233c0130088 else (if i < 68 then 0x5440c00f0088 else 0x5a1040100088)) else (if i < 70 then 0x5a33400f0088 else (if i < 71 then 0x5b16c0150088 else 0x5f1f400c0088))))) else (if i < 84 then (if i < 78 then (if i < 75 then (if i < 73 then 0x606bc0100088 else (if i < 74 then 0x6160c0130088 else 0x653ec00f0088)) else (if i < 76 then 0x65af40090089 else (if i < 77 then 0x6b7ec0130088 else 0x6c3a40100088))) else (if i < 81 then (if i < 79 then 0x6ca840090088 else (if i < 80 then 0x6cdcc0070089 else 0x71a5c00a0089)) else (if i < 82 then 0x77efc00f0088 else (if i < 83 then 0x803540100088 else 0x87ba400a0088)))) else (if i < 90 then (if i < 87 then (if i < 85 then 0x8992c00c0089 else (if i < 86 then 0x8e5bc0090089 else 0x9068c0070089)) else (if i < 88 then 0x9d46c006020b else (if i < 89 then 0x9f1b400a0089 else 0xa22ec0250088))) else (if i < 93 then (if i < 91 then 0xa774c00a010a else (if i < 92 then 0xc09a400c0089 else 0xe37740060089)) else (if i < 94 then 0xea70400a00c9 else (if i < 95 then 0xf6f2c0090089 else 0x13e73c0060089))))))) else (if i < 144 then (if i < 120 then (if i < 108 then (if i < 102 then (if i < 99 then (if i < 97 then 0x160e7c01e0089 else (if i < 98 then 0x17776c0070089 else 0x19f7440090047)) else (if i < 100 then 0x1bbd2c01b0089 else (if i < 101 then 0x1d054c00a0047 else 0x23215c00c0047))) else (if i < 105 then (if i < 103 then 0x245a2c0090047 else (if i < 104 then 0x257bb400900ca else 0x25f33c00a0047)) else (if i < 106 then 0x28a10400a0047 else (if i < 107 then 0x2c4b7400f0047 else 0x2cd9a400a0047)))) else (if i < 114 then (if i < 111 then (if i < 109 then 0x2df08c00c0047 else (if i < 110 then 0x2f597c0100047 else 0x312eb400c0047)) else (if i < 112 then 0x33582400c0047 else (if i < 113 then 0x35215400a0047 else 0x35758c0070048))) else (if i < 117 then (if i < 115 then 0x364ad400c0047 else (if i < 116 then 0x3883940130047 else 0x391ffc0090047)) else (if i < 118 then 0x39ec8400f0047 else (if i < 119 then 0x3cadfc00c0047 else 0x3deb2c0100047))))) else (if i < 132 then (if i < 126 then (if i < 123 then (if i < 121 then 0x3e033c00f0047 else (if i < 122 then 0x3e9fa40150047 else 0x3eca4c00a0047)) else (if i < 124 then 0x3fd87400a0047 else (if i < 125 then 0x4050c400c0047 else 0x40bd0c00f0047))) else (if i < 129 then (if i < 127 then 0x41adac0160047 else (if i < 128 then 0x424a140100047 else 0x4382e40090047)) else (if i < 130 then 0x44749c00f0047 else (if i < 131 then 0x4534040100047 else 0x45e87c0090048)))) else (if i < 138 then (if i < 135 then (if i < 133 then 0x467a9400a0047 else (if i < 134 then 0x47c9bc0180047 else 0x47e1cc00c0047)) else (if i < 136 then 0x491ccc0130089 else (if i < 137 then 0x492d340100047 else 0x49e7240130047))) else (if i < 141 then (if i < 139 then 0x4ad7c40070048 else (if i < 140 then 0x4b742c00a0047 else 0x4c025c00c0047)) else (if i < 142 then 0x4c825400f0047 else (if i < 143 then 0x4d496400c0047 else 0x4e21f400a0048)))))) else (if i < 168 then (if i < 156 then (if i < 150 then (if i < 147 then (if i < 145 then 0x4e5e1c00f0047 else (if i < 146 then 0x4f1e9c0130047 else 0x50f3d401b0047)) else (if i < 148 then 0x5117ec00f0047 else (if i < 149 then 0x51c91c0100047 else 0x51e4740150047))) else (if i < 153 then (if i < 151 then 0x5298ec0130047 else (if i < 152 then 0x529e640090048 else 0x53c5b40100047)) else (if i < 154 then 0x5401dc0070048 else (if i < 155 then 0x55510400c0047 else 0x55e31c0160047)))) else (if i < 162 then (if i < 159 then (if i < 157 then 0x56afa40100047 else (if i < 158 then 0x5756fc0130047 else 0x57ac4c0150047)) else (if i < 160 then 0x5aa24400f0047 else (if i < 161 then 0x5b56bc00c0047 else 0x5b86dc0150047))) else (if i < 165 then (if i < 163 then 0x5bf3240160047 else (if i < 164 then 0x5c56ac00a0048 else 0x5e94e400c0048)) else (if i < 166 then 0x5fd67400f0047 else (if i < 167 then 0x60c82c0150047 else 0x60e26c0100047))))) else (if i < 180 then (if i < 174 then (if i < 171 then (if i < 169 then 0x6172cc00f0047 else (if i < 170 then 0x619d740130047 else 0x61df140090048)) else (if i < 172 then 0x63fc7c0130047 else (if i < 173 then 0x66727c0100047 else 0x6776cc0130047))) else (if i < 177 then (if i < 175 then 0x682b440100047 else (if i < 176 then 0x6b92ac00f0047 else 0x6d62bc00a0048)) else (if i < 178 then 0x6ddb0c0090048 else (if i < 179 then 0x6fc73c00c0048 else 0x72fde40100047)))) else (if i < 186 then (if i < 183 then (if i < 181 then 0x732a9400f0047 else (if i < 182 then 0x77414c00f0048 else 0x7ac7a400a0048)) else (if i < 184 then 0x846a0c00c0048 else (if i < 185 then 0xcc381400c0089 else 0x3192adc0070089))) else (if i < 189 then (if i < 187 then 0x1da5f5f4c0160027 else (if i < 188 then 0x20a0301540130027 else 0x2294a48ec0130027)) else (if i < 191 then (if i < 190 then 0x2358e015c0100028 else 0x23fb25f0c0150027) else (if i < 192 then 0x267a4167c00f0028 else 0x26a6215440130027))))))))
def tier1Ix (b : ℕ) : ℕ :=
  (if b < 361375 then (if b < 55825 then (if b < 3125 then (if b < 539 then (if b < 145 then (if b < 65 then (if b < 23 then 0 else (if b < 55 then 1 else 2)) else (if b < 77 then 3 else (if b < 91 then 4 else 5))) else (if b < 361 then (if b < 325 then 6 else (if b < 343 then 7 else 8)) else (if b < 425 then 9 else (if b < 455 then 10 else 11)))) else (if b < 847 then (if b < 637 then (if b < 595 then 12 else (if b < 605 then 13 else 14)) else (if b < 665 then 15 else (if b < 845 then 16 else 17))) else (if b < 1519 then (if b < 1183 then 18 else (if b < 1375 then 19 else 20)) else (if b < 1625 then 21 else (if b < 1715 then 22 else 23))))) else (if b < 6545 then (if b < 5005 then (if b < 4165 then (if b < 3325 then 24 else (if b < 4025 then 25 else 26)) else (if b < 4655 then 27 else (if b < 4675 then 28 else 29))) else (if b < 5635 then (if b < 5075 then 30 else (if b < 5225 then 31 else 32)) else (if b < 5915 then 33 else (if b < 6325 then 34 else 35)))) else (if b < 15125 then (if b < 10115 then (if b < 7315 then 36 else (if b < 9625 then 37 else 38)) else (if b < 11375 then 39 else (if b < 14875 then 40 else 41))) else (if b < 33275 then (if b < 16555 then 42 else (if b < 21125 then 43 else 44)) else (if b < 42875 then 45 else (if b < 52325 then 46 else 47)))))) else (if b < 98735 then (if b < 78155 then (if b < 67925 then (if b < 60515 then (if b < 56525 then 48 else (if b < 59675 then 49 else 50)) else (if b < 61985 then 51 else (if b < 65975 then 52 else 53))) else (if b < 71225 then (if b < 68425 then 54 else (if b < 70525 then 55 else 56)) else (if b < 71995 then 57 else (if b < 73255 then 58 else 59)))) else (if b < 84175 then (if b < 82225 then (if b < 78925 then 60 else (if b < 80465 then 61 else 62)) else (if b < 82775 then 63 else (if b < 83545 then 64 else 65))) else (if b < 92365 then (if b < 86275 then 66 else (if b < 92225 then 67 else 68)) else (if b < 93275 then 69 else (if b < 97405 then 70 else 71))))) else (if b < 140875 then (if b < 111265 then (if b < 104125 then (if b < 99715 then 72 else (if b < 103675 then 73 else 74)) else (if b < 110075 then 75 else (if b < 110825 then 76 else 77))) else (if b < 122815 then (if b < 111475 then 78 else (if b < 116375 then 79 else 80)) else (if b < 131285 then 81 else (if b < 138985 then 82 else 83)))) else (if b < 171475 then (if b < 161051 then (if b < 145775 then 84 else (if b < 147875 then 85 else 86)) else (if b < 162925 then 87 else (if b < 166075 then 88 else 89))) else (if b < 240065 then (if b < 197225 then 90 else (if b < 232925 then 91 else 92)) else (if b < 252875 then 93 else (if b < 326095 then 94 else 95))))))) else (if b < 1283975 then (if b < 1016015 then (if b < 752675 then (if b < 595595 then (if b < 454475 then (if b < 384475 then 96 else (if b < 425425 then 97 else 98)) else (if b < 475475 then 99 else (if b < 575575 then 100 else 101))) else (if b < 665665 then (if b < 614125 then 102 else (if b < 621775 then 103 else 104)) else (if b < 725725 then 105 else (if b < 734825 then 106 else 107)))) else (if b < 889525 then (if b < 841225 then (if b < 775775 then 108 else (if b < 805805 then 109 else 110)) else (if b < 870485 then 111 else (if b < 875875 then 112 else 113))) else (if b < 949025 then (if b < 925925 then 114 else (if b < 935935 then 115 else 116)) else (if b < 994175 then 117 else (if b < 1014475 then 118 else 119))))) else (if b < 1154725 then (if b < 1076075 then (if b < 1046045 then (if b < 1026025 then 120 else (if b < 1028755 then 121 else 122)) else (if b < 1053745 then 123 else (if b < 1060675 then 124 else 125))) else (if b < 1121575 then (if b < 1086085 then 126 else (if b < 1106105 then 127 else 128)) else (if b < 1133825 then 129 else (if b < 1145375 then 130 else 131)))) else (if b < 1226225 then (if b < 1197875 then (if b < 1176175 then 132 else (if b < 1177715 then 133 else 134)) else (if b < 1198925 then 135 else (if b < 1210825 then 136 else 137))) else (if b < 1253525 then (if b < 1236235 then 138 else (if b < 1245335 then 139 else 140)) else (if b < 1266265 then 141 else (if b < 1280125 then 142 else 143)))))) else (if b < 1596595 then (if b < 1420265 then (if b < 1353275 then (if b < 1328635 then (if b < 1296295 then 144 else (if b < 1326325 then 145 else 146)) else (if b < 1339975 then 147 else (if b < 1341725 then 148 else 149))) else (if b < 1376375 then (if b < 1353625 then 150 else (if b < 1372525 then 151 else 152)) else (if b < 1397825 then 153 else (if b < 1407175 then 154 else 155)))) else (if b < 1506505 then (if b < 1484945 then (if b < 1430975 then 156 else (if b < 1436435 then 157 else 158)) else (if b < 1496495 then 159 else (if b < 1499575 then 160 else 161))) else (if b < 1570205 then (if b < 1512875 then 162 else (if b < 1549625 then 163 else 164)) else (if b < 1585675 then 165 else (if b < 1587355 then 166 else 167))))) else (if b < 1886885 then (if b < 1706705 then (if b < 1638175 then (if b < 1599325 then 168 else (if b < 1603525 then 169 else 170)) else (if b < 1678495 then 171 else (if b < 1695155 then 172 else 173))) else (if b < 1799875 then (if b < 1762475 then 174 else (if b < 1792175 then 175 else 176)) else (if b < 1831375 then 177 else (if b < 1884025 then 178 else 179)))) else (if b < 1989662675 then (if b < 2169475 then (if b < 1953875 then 180 else (if b < 2011625 then 181 else 182)) else (if b < 3345925 then 183 else (if b < 12995255 then 184 else 185))) else (if b < 2372108375 then (if b < 2189475925 then 186 else (if b < 2320667195 then 187 else 188)) else (if b < 2582185375 then (if b < 2414647235 then 189 else 190) else (if b < 2593686865 then 191 else 192))))))))
def tier1Ok (i : ℕ) := packedCheck .half 6 known (tier1At i)
def tier1Known := hit tier1At tier1Ix 193
def tier1Cert0 := checkedBlock tier1Ok 0 2
def tier1Cert2 := checkedBlock tier1Ok 2 2
def tier1Cert4 := checkedBlock tier1Ok 4 2
def tier1Cert6 := checkedBlock tier1Ok 6 2
def tier1Cert8 := checkedBlock tier1Ok 8 2
def tier1Cert10 := checkedBlock tier1Ok 10 2
def tier1Cert12 := checkedBlock tier1Ok 12 2
def tier1Cert14 := checkedBlock tier1Ok 14 2
theorem tier1Group0 : RowSpan tier1Ok 0 16 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert0.checked tier1Cert2.checked) (RowSpan.join tier1Cert4.checked tier1Cert6.checked)) (RowSpan.join (RowSpan.join tier1Cert8.checked tier1Cert10.checked) (RowSpan.join tier1Cert12.checked tier1Cert14.checked)))
def tier1Cert16 := checkedBlock tier1Ok 16 2
def tier1Cert18 := checkedBlock tier1Ok 18 2
def tier1Cert20 := checkedBlock tier1Ok 20 2
def tier1Cert22 := checkedBlock tier1Ok 22 2
def tier1Cert24 := checkedBlock tier1Ok 24 2
def tier1Cert26 := checkedBlock tier1Ok 26 2
def tier1Cert28 := checkedBlock tier1Ok 28 2
def tier1Cert30 := checkedBlock tier1Ok 30 2
theorem tier1Group1 : RowSpan tier1Ok 16 32 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert16.checked tier1Cert18.checked) (RowSpan.join tier1Cert20.checked tier1Cert22.checked)) (RowSpan.join (RowSpan.join tier1Cert24.checked tier1Cert26.checked) (RowSpan.join tier1Cert28.checked tier1Cert30.checked)))
def tier1Cert32 := checkedBlock tier1Ok 32 2
def tier1Cert34 := checkedBlock tier1Ok 34 2
def tier1Cert36 := checkedBlock tier1Ok 36 2
def tier1Cert38 := checkedBlock tier1Ok 38 2
def tier1Cert40 := checkedBlock tier1Ok 40 2
def tier1Cert42 := checkedBlock tier1Ok 42 2
def tier1Cert44 := checkedBlock tier1Ok 44 2
def tier1Cert46 := checkedBlock tier1Ok 46 2
theorem tier1Group2 : RowSpan tier1Ok 32 48 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert32.checked tier1Cert34.checked) (RowSpan.join tier1Cert36.checked tier1Cert38.checked)) (RowSpan.join (RowSpan.join tier1Cert40.checked tier1Cert42.checked) (RowSpan.join tier1Cert44.checked tier1Cert46.checked)))
def tier1Cert48 := checkedBlock tier1Ok 48 2
def tier1Cert50 := checkedBlock tier1Ok 50 2
def tier1Cert52 := checkedBlock tier1Ok 52 2
def tier1Cert54 := checkedBlock tier1Ok 54 2
def tier1Cert56 := checkedBlock tier1Ok 56 2
def tier1Cert58 := checkedBlock tier1Ok 58 2
def tier1Cert60 := checkedBlock tier1Ok 60 2
def tier1Cert62 := checkedBlock tier1Ok 62 2
theorem tier1Group3 : RowSpan tier1Ok 48 64 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert48.checked tier1Cert50.checked) (RowSpan.join tier1Cert52.checked tier1Cert54.checked)) (RowSpan.join (RowSpan.join tier1Cert56.checked tier1Cert58.checked) (RowSpan.join tier1Cert60.checked tier1Cert62.checked)))
def tier1Cert64 := checkedBlock tier1Ok 64 2
def tier1Cert66 := checkedBlock tier1Ok 66 2
def tier1Cert68 := checkedBlock tier1Ok 68 2
def tier1Cert70 := checkedBlock tier1Ok 70 2
def tier1Cert72 := checkedBlock tier1Ok 72 2
def tier1Cert74 := checkedBlock tier1Ok 74 2
def tier1Cert76 := checkedBlock tier1Ok 76 2
def tier1Cert78 := checkedBlock tier1Ok 78 2
theorem tier1Group4 : RowSpan tier1Ok 64 80 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert64.checked tier1Cert66.checked) (RowSpan.join tier1Cert68.checked tier1Cert70.checked)) (RowSpan.join (RowSpan.join tier1Cert72.checked tier1Cert74.checked) (RowSpan.join tier1Cert76.checked tier1Cert78.checked)))
def tier1Cert80 := checkedBlock tier1Ok 80 2
def tier1Cert82 := checkedBlock tier1Ok 82 2
def tier1Cert84 := checkedBlock tier1Ok 84 2
def tier1Cert86 := checkedBlock tier1Ok 86 2
def tier1Cert88 := checkedBlock tier1Ok 88 2
def tier1Cert90 := checkedBlock tier1Ok 90 2
def tier1Cert92 := checkedBlock tier1Ok 92 2
def tier1Cert94 := checkedBlock tier1Ok 94 2
theorem tier1Group5 : RowSpan tier1Ok 80 96 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert80.checked tier1Cert82.checked) (RowSpan.join tier1Cert84.checked tier1Cert86.checked)) (RowSpan.join (RowSpan.join tier1Cert88.checked tier1Cert90.checked) (RowSpan.join tier1Cert92.checked tier1Cert94.checked)))
def tier1Cert96 := checkedBlock tier1Ok 96 2
def tier1Cert98 := checkedBlock tier1Ok 98 2
def tier1Cert100 := checkedBlock tier1Ok 100 2
def tier1Cert102 := checkedBlock tier1Ok 102 2
def tier1Cert104 := checkedBlock tier1Ok 104 2
def tier1Cert106 := checkedBlock tier1Ok 106 2
def tier1Cert108 := checkedBlock tier1Ok 108 2
def tier1Cert110 := checkedBlock tier1Ok 110 2
theorem tier1Group6 : RowSpan tier1Ok 96 112 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert96.checked tier1Cert98.checked) (RowSpan.join tier1Cert100.checked tier1Cert102.checked)) (RowSpan.join (RowSpan.join tier1Cert104.checked tier1Cert106.checked) (RowSpan.join tier1Cert108.checked tier1Cert110.checked)))
def tier1Cert112 := checkedBlock tier1Ok 112 2
def tier1Cert114 := checkedBlock tier1Ok 114 2
def tier1Cert116 := checkedBlock tier1Ok 116 2
def tier1Cert118 := checkedBlock tier1Ok 118 2
def tier1Cert120 := checkedBlock tier1Ok 120 2
def tier1Cert122 := checkedBlock tier1Ok 122 2
def tier1Cert124 := checkedBlock tier1Ok 124 2
def tier1Cert126 := checkedBlock tier1Ok 126 2
theorem tier1Group7 : RowSpan tier1Ok 112 128 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert112.checked tier1Cert114.checked) (RowSpan.join tier1Cert116.checked tier1Cert118.checked)) (RowSpan.join (RowSpan.join tier1Cert120.checked tier1Cert122.checked) (RowSpan.join tier1Cert124.checked tier1Cert126.checked)))
def tier1Cert128 := checkedBlock tier1Ok 128 2
def tier1Cert130 := checkedBlock tier1Ok 130 2
def tier1Cert132 := checkedBlock tier1Ok 132 2
def tier1Cert134 := checkedBlock tier1Ok 134 2
def tier1Cert136 := checkedBlock tier1Ok 136 2
def tier1Cert138 := checkedBlock tier1Ok 138 2
def tier1Cert140 := checkedBlock tier1Ok 140 2
def tier1Cert142 := checkedBlock tier1Ok 142 2
theorem tier1Group8 : RowSpan tier1Ok 128 144 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert128.checked tier1Cert130.checked) (RowSpan.join tier1Cert132.checked tier1Cert134.checked)) (RowSpan.join (RowSpan.join tier1Cert136.checked tier1Cert138.checked) (RowSpan.join tier1Cert140.checked tier1Cert142.checked)))
def tier1Cert144 := checkedBlock tier1Ok 144 2
def tier1Cert146 := checkedBlock tier1Ok 146 2
def tier1Cert148 := checkedBlock tier1Ok 148 2
def tier1Cert150 := checkedBlock tier1Ok 150 2
def tier1Cert152 := checkedBlock tier1Ok 152 2
def tier1Cert154 := checkedBlock tier1Ok 154 2
def tier1Cert156 := checkedBlock tier1Ok 156 2
def tier1Cert158 := checkedBlock tier1Ok 158 2
theorem tier1Group9 : RowSpan tier1Ok 144 160 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert144.checked tier1Cert146.checked) (RowSpan.join tier1Cert148.checked tier1Cert150.checked)) (RowSpan.join (RowSpan.join tier1Cert152.checked tier1Cert154.checked) (RowSpan.join tier1Cert156.checked tier1Cert158.checked)))
def tier1Cert160 := checkedBlock tier1Ok 160 2
def tier1Cert162 := checkedBlock tier1Ok 162 2
def tier1Cert164 := checkedBlock tier1Ok 164 2
def tier1Cert166 := checkedBlock tier1Ok 166 2
def tier1Cert168 := checkedBlock tier1Ok 168 2
def tier1Cert170 := checkedBlock tier1Ok 170 2
def tier1Cert172 := checkedBlock tier1Ok 172 2
def tier1Cert174 := checkedBlock tier1Ok 174 2
theorem tier1Group10 : RowSpan tier1Ok 160 176 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert160.checked tier1Cert162.checked) (RowSpan.join tier1Cert164.checked tier1Cert166.checked)) (RowSpan.join (RowSpan.join tier1Cert168.checked tier1Cert170.checked) (RowSpan.join tier1Cert172.checked tier1Cert174.checked)))
def tier1Cert176 := checkedBlock tier1Ok 176 2
def tier1Cert178 := checkedBlock tier1Ok 178 2
def tier1Cert180 := checkedBlock tier1Ok 180 2
def tier1Cert182 := checkedBlock tier1Ok 182 2
def tier1Cert184 := checkedBlock tier1Ok 184 2
def tier1Cert186 := checkedBlock tier1Ok 186 2
def tier1Cert188 := checkedBlock tier1Ok 188 2
def tier1Cert190 := checkedBlock tier1Ok 190 2
theorem tier1Group11 : RowSpan tier1Ok 176 192 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert176.checked tier1Cert178.checked) (RowSpan.join tier1Cert180.checked tier1Cert182.checked)) (RowSpan.join (RowSpan.join tier1Cert184.checked tier1Cert186.checked) (RowSpan.join tier1Cert188.checked tier1Cert190.checked)))
def tier1Cert192 := checkedBlock tier1Ok 192 1
theorem tier1Group12 : RowSpan tier1Ok 192 193 := tier1Cert192.checked
theorem tier1All : RowSpan tier1Ok 0 193 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Group0 (RowSpan.join tier1Group1 tier1Group2)) (RowSpan.join tier1Group3 (RowSpan.join tier1Group4 tier1Group5))) (RowSpan.join (RowSpan.join tier1Group6 (RowSpan.join tier1Group7 tier1Group8)) (RowSpan.join (RowSpan.join tier1Group9 tier1Group10) (RowSpan.join tier1Group11 tier1Group12))))
theorem tier1Known_sound : ∀ d t l b, tier1Known d t l b = true → subtree .half 6 PrimeScan.empty d t l b = true :=
  hit_sound _ _ tier1At tier1Ix 193 (fun i h₁ h₂ => PrimeScan.expand _ _ _ known known_sound _ _ _ _ (tier1All i h₁ h₂))
def tier1Combined (d t l b : ℕ) : Bool := tier1Known d t l b || known d t l b
theorem tier1Combined_sound (d t l b : ℕ) (h : tier1Combined d t l b = true) : subtree .half 6 PrimeScan.empty d t l b = true := by
  simp only [tier1Combined,Bool.or_eq_true] at h
  exact h.elim (tier1Known_sound d t l b) (known_sound d t l b)
def tier2At (i : ℕ) : ℕ :=
  (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1c004060b else 0xc4004040b) else (if i < 3 then 0x2e7c0090109 else 0x1ff540090088)) else (if i < 6 then (if i < 5 then 0x2236c0070088 else 0x23b7c00a0088) else (if i < 7 then 0x25c4c0090088 else (if i < 8 then 0x2a36400a0088 else 0x2b3cc00c0088)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x2cbdc0090088 else 0x3201400a0088) else (if i < 12 then 0x34e040090088 else (if i < 13 then 0x35c3c0070088 else 0x3b59c0090088))) else (if i < 16 then (if i < 15 then 0x3f8a40070088 else 0x41cbc0060089) else (if i < 17 then 0x4dc240070089 else (if i < 18 then 0x5c1d40060089 else 0x6764c0060089)))))
def tier2Ix (b : ℕ) : ℕ :=
  (if b < 45815 then (if b < 35035 then (if b < 2975 then (if b < 49 then 0 else 1) else (if b < 32725 then 2 else 3)) else (if b < 38675 then (if b < 36575 then 4 else 5) else (if b < 43225 then 6 else (if b < 44275 then 7 else 8)))) else (if b < 65065 then (if b < 54145 then (if b < 51205 then 9 else 10) else (if b < 55055 then 11 else (if b < 60775 then 12 else 13))) else (if b < 79625 then (if b < 67375 then 14 else 15) else (if b < 94325 then 16 else (if b < 105875 then 17 else 18)))))
def tier2Ok (i : ℕ) := packedCheck .half 6 tier1Combined (tier2At i)
def tier2Known := hit tier2At tier2Ix 19
def tier2Cert0 := checkedBlock tier2Ok 0 2
def tier2Cert2 := checkedBlock tier2Ok 2 2
def tier2Cert4 := checkedBlock tier2Ok 4 2
def tier2Cert6 := checkedBlock tier2Ok 6 2
def tier2Cert8 := checkedBlock tier2Ok 8 2
def tier2Cert10 := checkedBlock tier2Ok 10 2
def tier2Cert12 := checkedBlock tier2Ok 12 2
def tier2Cert14 := checkedBlock tier2Ok 14 2
theorem tier2Group0 : RowSpan tier2Ok 0 16 := (RowSpan.join (RowSpan.join (RowSpan.join tier2Cert0.checked tier2Cert2.checked) (RowSpan.join tier2Cert4.checked tier2Cert6.checked)) (RowSpan.join (RowSpan.join tier2Cert8.checked tier2Cert10.checked) (RowSpan.join tier2Cert12.checked tier2Cert14.checked)))
def tier2Cert16 := checkedBlock tier2Ok 16 2
def tier2Cert18 := checkedBlock tier2Ok 18 1
theorem tier2Group1 : RowSpan tier2Ok 16 19 := (RowSpan.join tier2Cert16.checked tier2Cert18.checked)
theorem tier2All : RowSpan tier2Ok 0 19 := (RowSpan.join tier2Group0 tier2Group1)
theorem tier2Known_sound : ∀ d t l b, tier2Known d t l b = true → subtree .half 6 PrimeScan.empty d t l b = true :=
  hit_sound _ _ tier2At tier2Ix 19 (fun i h₁ h₂ => PrimeScan.expand _ _ _ tier1Combined tier1Combined_sound _ _ _ _ (tier2All i h₁ h₂))
def tier2Combined (d t l b : ℕ) : Bool := tier2Known d t l b || tier1Combined d t l b
theorem tier2Combined_sound (d t l b : ℕ) (h : tier2Combined d t l b = true) : subtree .half 6 PrimeScan.empty d t l b = true := by
  simp only [tier2Combined,Bool.or_eq_true] at h
  exact h.elim (tier2Known_sound d t l b) (tier1Combined_sound d t l b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rootCheck : subtree .half 6 tier2Combined 12 (SquarefulTrees.divisorCount .half 6) (SquarefulTrees.lower .half) 1 = true := by decide +kernel
theorem checked : search .half 6 = true := PrimeScan.expand _ _ _ tier2Combined tier2Combined_sound _ _ _ _ rootCheck
end A340230.R6Half
end

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1.H2 :=
  A340230.CompositeRuns.four_prime_lower A340230.R6Half.checked
