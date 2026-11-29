import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1
import Mathlib

/-!
# Required simple primes in the exponent-eleven branch

Credit: @TerryFYL. For each excluded pattern, strip the already required primes
out of the exact balance. Give every remaining prime a rational weight. The
product of the weights of the prime factors of an integer is monotone under
divisibility. Each simple prime consumes the factors of its successor, hence
the weights telescope in the product. The tables below are witnesses: Lean
checks the local inequality for every prime up to 8000, using trial division
only to speed evaluation. Beyond 8000 an odd divisor of the successor pays
for the local factor, except at Mersenne primes. We use the geometric tail
inequality of the imported exponent-three-power reduction for that exception.
All constants, including the final strict product bounds, are rational.
-/

open Finset
open scoped BigOperators
namespace SupportCertificate

def weight (table : ℕ → Option ℕ) (p : ℕ) : ℚ :=
  if p ≤ 2 then 1
  else if 4000 < p then (p : ℚ) / (p - 1)
  else max (4001 / 4000) (match table p with
    | some k => 1 + (k : ℚ) / 1000000000
    | none => 2 * (p : ℚ) / (p - 1))

def value (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem weight_ge (t : ℕ → Option ℕ) (p : ℕ) : 1 ≤ weight t p := by
  unfold weight
  split_ifs with h h'
  · rfl
  · have hp : (2 : ℚ) < p := by exact_mod_cast (show 2 < p by omega)
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  · exact le_trans (by norm_num : (1:ℚ) ≤ 4001/4000) (le_max_left _ _)

theorem value_ge {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) (n : ℕ) : 1 ≤ value w n := by
  unfold value
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L h =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) h

theorem value_mul (w : ℕ → ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    value w (a*b) = value w a * value w b := by
  unfold value
  rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq, List.map_append, List.prod_append]

theorem value_prime (w : ℕ → ℚ) {q : ℕ} (hq : q.Prime) : value w q = w q := by
  simp [value, Nat.primeFactorsList_prime hq]

theorem value_dvd {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) {a b : ℕ}
    (hb : b ≠ 0) (h : a ∣ b) : value w a ≤ value w b := by
  obtain ⟨c, rfl⟩ := h
  rw [value_mul w (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact le_mul_of_one_le_right (by linarith [value_ge hw a]) (value_ge hw c)

theorem value_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ T, f p ≠ 0) :
    value w (∏ p ∈ T, f p) = ∏ p ∈ T, value w (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [value]
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, value_mul]
    · rw [ih (fun q hq => hf q (mem_insert_of_mem hq))]
    · exact hf p (mem_insert_self p T)
    · exact Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (mem_insert_of_mem hq))

theorem value_two_pow (t : ℕ → Option ℕ) (k : ℕ) : value (weight t) (2^k) = 1 := by
  induction k with
  | zero => simp [value]
  | succ k h => rw [pow_succ, value_mul _ (by positivity) (by decide), h,
      value_prime _ Nat.prime_two]; norm_num [weight]

theorem large_factor (t : ℕ → Option ℕ) {p q : ℕ} (hp : 8000 < p)
    (hq : q.Prime) (ho : q ≠ 2) (hd : q ∣ p+1) (hpOdd : Odd p) :
    ((p:ℚ)+1)/(p-1) ≤ value (weight t) (p+1) := by
  have hq2 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm ho)
  have hc : 2*q ≤ p+1 := by
    have h2 : 2 ∣ p+1 := by obtain ⟨k,h⟩ := hpOdd; exact ⟨k+1,by omega⟩
    have co : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm ho)
    exact Nat.le_of_dvd (by omega) (co.mul_dvd_of_dvd_of_dvd h2 hd)
  have hpR : (8001:ℚ) ≤ p := by exact_mod_cast (show 8001 ≤ p by omega)
  have hqR : (2:ℚ) < q := by exact_mod_cast hq2
  have hcR : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast hc
  have hdiv := value_dvd (weight_ge t) (by omega : p+1 ≠ 0) hd
  rw [value_prime _ hq] at hdiv
  apply le_trans _ hdiv
  unfold weight
  rw [if_neg (by omega : ¬q≤2)]
  split_ifs with h
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · apply le_trans _ (le_max_left _ _)
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    linarith

def fee (fs : List (ℕ × ℕ)) (p : ℕ) : ℚ :=
  1 + (((fs.lookup p).getD 0 : ℕ) : ℚ) / 10000000

def feeMass (fs : List (ℕ × ℕ)) : ℚ :=
  ∏ p ∈ (fs.map Prod.fst).toFinset, fee fs p

theorem fee_ge (fs : List (ℕ × ℕ)) (p : ℕ) : 1 ≤ fee fs p := by
  unfold fee
  exact le_add_of_nonneg_right (by positivity)

theorem fee_prod (fs : List (ℕ × ℕ)) (T : Finset ℕ) :
    ∏ p ∈ T, fee fs p ≤ feeMass fs := by
  classical
  let U := (fs.map Prod.fst).toFinset
  have h : ∏ p ∈ T ∩ U, fee fs p = ∏ p ∈ T, fee fs p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hn
    have hu : p ∉ U := fun he => hn (mem_inter.mpr ⟨hp,he⟩)
    have hnone : fs.lookup p = none := List.lookup_eq_none_iff.mpr (by
      intro v hv
      have hne : p ≠ v.1 := fun he => hu (by
        apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨v,hv,he.symm⟩)
      simpa using hne)
    simp [fee, hnone]
  rw [← h]
  apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
  · intro p _; exact le_trans zero_le_one (fee_ge fs p)
  · intro p _ _; exact fee_ge fs p

def localTest (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : List ℕ) (p : ℕ) : Prop :=
  p.Prime → p ∉ deny → ((p:ℚ)+1)/p * weight t p ≤ fee fs p * value (weight t) (p+1)

instance (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : List ℕ) (p : ℕ) :
    Decidable (localTest t fs deny p) := by unfold localTest; infer_instance

theorem abundance_bound {T : Finset ℕ} {C b : ℕ} (hC : 0 < C)
    (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : List ℕ)
    (localOK : ∀ p ≤ 8000, localTest t fs deny p)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ deny)
    (hd : (∏ p ∈ T, (p+1)) ∣ 2^b*C*(∏ p ∈ T,p)) :
    (∏ p ∈ T, (((p:ℚ)+1)/p)) ≤ feeMass fs * value (weight t) C * (8001/7997) := by
  classical
  let L := T.filter (fun p => 8000 < p ∧ ∃ k : ℕ, p+1 = 2^k)
  let tail := fun p : ℕ => if p ∈ L then ((p:ℚ)+1)/(p-1) else 1
  have inL {p : ℕ} (h : p ∈ L) := (Finset.mem_filter.mp h).2
  have hT : ∏ p ∈ T, tail p ≤ (8001/7997 : ℚ) := by
    have hEq : ∏ p ∈ L, tail p = ∏ p ∈ T, tail p :=
      Finset.prod_subset (Finset.filter_subset _ _) (fun p _ hn => by simp [tail,hn])
    rw [← hEq]
    calc
      _ = ∏ p ∈ L, (((p:ℚ)+1)/(p-1)) := Finset.prod_congr rfl (fun p h => by simp [tail,h])
      _ ≤ _ := by
        rw [show (8001/7997 : ℚ) = ((↑(8000:ℕ):ℚ)+1)/((↑(8000:ℕ):ℚ)-3) by norm_num]
        apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound L.card L 8000 rfl (by decide)
        · intro p h; exact (inL h).1.le
        · intro p h q h' hpq
          obtain ⟨k,hk⟩ := (inL h).2
          obtain ⟨l,hl⟩ := (inL h').2
          have hkl : k < l := by
            by_contra! hbad
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hbad
            omega
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
          rw [pow_succ] at hpow
          omega
  have point (p : ℕ) (h : p ∈ T) :
      (((p:ℚ)+1)/p) * weight t p ≤ (fee fs p * value (weight t) (p+1)) * tail p := by
    obtain ⟨hpr,h2,hallow⟩ := hp p h
    by_cases hsmall : p ≤ 8000
    · have hn : p ∉ L := fun h => (not_lt.mpr hsmall) (inL h).1
      simpa [tail,hn] using localOK p hsmall hpr hallow
    have hbig : 8000 < p := by omega
    have pos : (8000:ℚ) < p := by exact_mod_cast hbig
    have eq : (((p:ℚ)+1)/p) * weight t p = ((p:ℚ)+1)/(p-1) := by
      simp only [weight, if_neg (by omega : ¬p≤2), if_pos (by omega : 4000<p)]
      field_simp
    rw [eq]
    by_cases hm : p ∈ L
    · have hu := one_le_mul_of_one_le_of_one_le (fee_ge fs p) (value_ge (weight_ge t) (p+1))
      simpa [tail,hm] using le_mul_of_one_le_left (show 0 ≤ ((p:ℚ)+1)/(p-1) from
        div_nonneg (by linarith) (by linarith)) hu
    · have hfactor : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p+1 := by
        by_contra! hnone
        exact hm (Finset.mem_filter.mpr ⟨h,hbig,
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime hnone⟩)
      obtain ⟨q,hq,ho,hqd⟩ := hfactor
      simp only [tail,if_neg hm,mul_one]
      exact (large_factor t hbig hq ho hqd (hpr.odd_of_ne_two h2)).trans
        (le_mul_of_one_le_left (by linarith [value_ge (weight_ge t) (p+1)]) (fee_ge fs p))
  have pp : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p h => (hp p h).1.pos)
  have sn : 0 < ∏ p ∈ T, (p+1) := Finset.prod_pos (by intros; omega)
  have vd := value_dvd (weight_ge t) (by positivity : 2^b*C*(∏ p ∈ T,p) ≠ 0) hd
  rw [value_mul _ (by positivity) pp.ne', value_mul _ (by positivity) hC.ne',
    value_two_pow, one_mul, value_prod, value_prod] at vd
  case hf => exact fun p h => (hp p h).1.ne_zero
  case hf => exact fun p _ => Nat.succ_ne_zero p
  have pw : (∏ p ∈ T, value (weight t) p) = ∏ p ∈ T, weight t p :=
    Finset.prod_congr rfl (fun p h => value_prime _ (hp p h).1)
  rw [pw] at vd
  have nonnegfee : 0 ≤ ∏ p ∈ T, fee fs p := Finset.prod_nonneg (fun p _ => (zero_le_one.trans (fee_ge _ _)))
  have nnval : 0 ≤ ∏ p ∈ T, value (weight t) (p+1) :=
    Finset.prod_nonneg (fun p _ => zero_le_one.trans (value_ge (weight_ge t) (p+1)))
  have cancelPos : 0 < ∏ p ∈ T, weight t p :=
    Finset.prod_pos (fun p _ => zero_lt_one.trans_le (weight_ge t p))
  have allprod := Finset.prod_le_prod (s:=T) (fun p h => show 0 ≤ (((p:ℚ)+1)/p)*weight t p from
    mul_nonneg (by positivity) (zero_le_one.trans (weight_ge t p))) point
  simp only [Finset.prod_mul_distrib] at allprod
  apply le_of_mul_le_mul_right _ cancelPos
  calc
    _ ≤ _ := allprod
    _ ≤ ((feeMass fs)*(value (weight t) C*(∏ p ∈ T, weight t p)))*(8001/7997) :=
      mul_le_mul (mul_le_mul (fee_prod fs T) vd nnval (nonnegfee.trans (fee_prod fs T)))
        hT (Finset.prod_nonneg (fun p _ => by
          dsimp [tail]; split_ifs with h
          · have hb : (8000:ℚ) < p := by exact_mod_cast (inL h).1
            exact div_nonneg (by linarith) (by linarith)
          · norm_num)) (by positivity [nonnegfee.trans (fee_prod fs T), value_ge (weight_ge t) C])
    _ = _ := by ring


def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

def pick (n : ℕ) : List ℕ → Option ℕ
  | [] => none
  | q :: qs => if n % q == 0 then some q else pick n qs

theorem pick_some {n q : ℕ} (qs : List ℕ) (h : pick n qs = some q) : q ∈ qs ∧ q ∣ n := by
  induction qs with
  | nil => simp [pick] at h
  | cons p ps ih =>
    simp only [pick] at h
    split at h
    · rename_i h
      simp_all [Nat.dvd_iff_mod_eq_zero]
    · obtain ⟨hm,hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm,hd⟩

theorem pick_none {n : ℕ} (qs : List ℕ) (h : pick n qs = none) : ∀ q ∈ qs, ¬ q ∣ n := by
  induction qs with
  | nil => simp
  | cons p ps ih =>
    simp only [pick] at h
    split at h
    · contradiction
    · rename_i hp
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hr
      · simpa [Nat.dvd_iff_mod_eq_zero] using hp
      · exact ih h q hr

theorem all_small_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide +kernel
theorem cover_small_prime : ∀ i : Fin 90, i.val.Prime → i.val ∈ smallPrimes := by decide +kernel

def fastValue (w : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k+1, n => if n < 2 then 1 else
      match pick n smallPrimes with
      | some q => w q * fastValue w k (n/q)
      | none => w n

theorem fastValue_le {w : ℕ → ℚ} (hw : ∀ q, 1 ≤ w q) (k n : ℕ) (hn : 0<n) (hb : n≤8001) :
    fastValue w k n ≤ value w n := by
  induction k generalizing n with
  | zero => exact value_ge hw n
  | succ k ih =>
    simp only [fastValue]
    split
    · exact value_ge hw n
    · rename_i h
      split
      next q he =>
        obtain ⟨hm,hd⟩ := pick_some _ he
        have hp := all_small_prime q hm
        have eq := Nat.mul_div_cancel' hd
        have pos : 0 < n/q := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
        calc
          _ ≤ w q * value w (n/q) := mul_le_mul_of_nonneg_left (ih _ pos ((Nat.div_le_self _ _).trans hb))
            (zero_le_one.trans (hw q))
          _ = value w (q*(n/q)) := by rw [value_mul _ hp.ne_zero pos.ne',value_prime _ hp]
          _ = _ := congrArg (value w) eq
      next he =>
        have hp : n.Prime := by
          by_contra hn'
          have hsq := Nat.minFac_sq_le_self hn hn'
          have lt : n.minFac < 90 := by
            by_contra! hh
            have := Nat.pow_le_pow_left hh 2
            omega
          exact pick_none _ he n.minFac (cover_small_prime ⟨_,lt⟩ (Nat.minFac_prime (by omega))) (Nat.minFac_dvd _)
        rw [value_prime _ hp]

def possiblePrime (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all (fun q => p == q || p % q != 0)

theorem possible_of_prime {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  simp only [possiblePrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  refine ⟨hp.two_le,?_⟩
  intro q hq
  by_cases h : p=q
  · exact Or.inl h
  · right
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (all_small_prime q hq) hp).mp (Nat.dvd_of_mod_eq_zero h0)
    exact h this.symm

def quick (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : List ℕ) (p : ℕ) : Bool :=
  !possiblePrime p || deny.contains p ||
    decide ((((p:ℚ)+1)/p)*weight t p ≤ fee fs p * fastValue (weight t) 14 (p+1))

theorem quick_sound {t fs deny p} (hp : p≤8000) (h : quick t fs deny p = true) :
    localTest t fs deny p := by
  intro pr ha
  simp [quick, possible_of_prime pr, ha] at h
  exact h.trans (mul_le_mul_of_nonneg_left (fastValue_le (weight_ge t) 14 (p+1) (by omega) (by omega))
    (zero_le_one.trans (fee_ge _ _)))
def rawWeight (t : ℕ → Option ℕ) (p : ℕ) : ℕ × ℕ :=
  if p ≤ 2 then (1,1)
  else if 4000 < p then (p,p-1)
  else match t p with
    | none => (2*p,p-1)
    | some k => (1000000000 + max 250000 k,1000000000)

def ratOf (u : ℕ × ℕ) : ℚ := (u.1:ℚ)/u.2

theorem rawWeight_ok (t : ℕ → Option ℕ) (p : ℕ) :
    0 < (rawWeight t p).2 ∧ ratOf (rawWeight t p) = weight t p := by
  unfold rawWeight weight ratOf
  split_ifs with h s
  · norm_num
  · have hn : 1 ≤ p := by omega
    simp [Nat.cast_sub hn]
    omega
  · have hreal : (2:ℚ) < p := by exact_mod_cast (show 2 < p by omega)
    have hn : 1 ≤ p := by omega
    cases e : t p with
    | none =>
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn,Nat.cast_one,Prod.fst,Prod.snd]
      refine ⟨by omega,?_⟩
      symm
      apply max_eq_right
      apply (div_le_div_iff₀ (by norm_num) (by linarith)).mpr
      linarith
    | some k =>
      change 0 < (1000000000:ℕ) ∧ (((1000000000 + max 250000 k : ℕ):ℚ) / 1000000000) = max (4001/4000) (1+(k:ℚ)/1000000000)
      refine ⟨by decide,?_⟩
      by_cases hk : 250000 ≤ k
      · have hr : (250000:ℚ) ≤ k := by exact_mod_cast hk
        rw [max_eq_right hk, max_eq_right (show (4001/4000:ℚ) ≤ 1+k/1000000000 by linarith)]
        push_cast
        ring
      · have hr : (k:ℚ) ≤ 250000 := by exact_mod_cast (show k ≤ 250000 by omega)
        rw [max_eq_left (by omega : k≤250000),max_eq_left (show 1+(k:ℚ)/1000000000 ≤ 4001/4000 by linarith)]
        norm_num

def rawValue (t : ℕ → Option ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,1)
  | k+1, n => if n < 2 then (1,1) else
      match pick n smallPrimes with
      | some q =>
        let x := rawWeight t q
        let y := rawValue t k (n/q)
        (x.1*y.1,x.2*y.2)
      | none => rawWeight t n

theorem rawValue_ok (t : ℕ → Option ℕ) (k n : ℕ) :
    0 < (rawValue t k n).2 ∧ ratOf (rawValue t k n) = fastValue (weight t) k n := by
  induction k generalizing n with
  | zero => norm_num [rawValue,fastValue,ratOf]
  | succ k ih =>
    simp only [rawValue, fastValue]
    split_ifs
    · norm_num [ratOf]
    · cases h : pick n smallPrimes with
      | none => exact rawWeight_ok t n
      | some q =>
        obtain ⟨pos,eq⟩ := rawWeight_ok t q
        obtain ⟨pos',eq'⟩ := ih (n/q)
        refine ⟨Nat.mul_pos pos pos',?_⟩
        change ratOf ((rawWeight t q).1*(rawValue t k (n/q)).1,(rawWeight t q).2*(rawValue t k (n/q)).2) = weight t q * fastValue (weight t) k (n/q)
        rw [←eq,←eq']
        simp [ratOf, Nat.cast_mul, div_mul_div_comm]

def numericCheck (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : List ℕ) (p : ℕ) : Bool :=
  !possiblePrime p || deny.contains p ||
    let x := rawWeight t p
    let y := rawValue t 14 (p+1)
    let f := (fs.lookup p).getD 0
    Nat.ble ((p+1)*x.1*10000000*y.2) (p*x.2*(10000000+f)*y.1)

theorem numeric_sound {t fs deny p} (hp : p≤8000) (h : numericCheck t fs deny p = true) :
    localTest t fs deny p := by
  intro pr allow
  have hb : (p+1)*(rawWeight t p).1*10000000*(rawValue t 14 (p+1)).2 ≤
      p*(rawWeight t p).2*(10000000+(fs.lookup p).getD 0)*(rawValue t 14 (p+1)).1 := by
    simpa [numericCheck, possible_of_prime pr,allow,Nat.ble_eq] using h
  obtain ⟨wp,eq⟩ := rawWeight_ok t p
  obtain ⟨vp,eq'⟩ := rawValue_ok t 14 (p+1)
  have wp' : (0:ℚ) < (rawWeight t p).2 := by exact_mod_cast wp
  have vp' : (0:ℚ) < (rawValue t 14 (p+1)).2 := by exact_mod_cast vp
  have pp : (0:ℚ) < p := by exact_mod_cast pr.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (fastValue_le (weight_ge t) 14 (p+1) (by omega) (by omega))
    (zero_le_one.trans (fee_ge _ _)))
  rw [←eq,←eq']
  simp only [ratOf, fee]
  field_simp
  exact_mod_cast hb

theorem strip_arithmetic {A U V L P C D G : ℕ} (cap : ℚ)
    (hA : 1048576 ≤ A) (hv : 0 < V) (hl : 0 < L) (hd : 0 < D)
    (hk : 3 ∣ A+1) (hL : 3*L = D*G) (hC : 6561*P = D*C)
    (hcap : cap < (2*6561*(P:ℚ)/(8192*L))*(1048576/1048577))
    (E : (A+1)*8192*(U*L) = (2*A)*6561*(V*P)) :
    U ∣ (2*A)*C*V ∧ cap < (U:ℚ)/V := by
  constructor
  · obtain ⟨k,hk⟩ := hk
    use 8192*k*G
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      D*((2*A)*C*V) = (2*A)*6561*(V*P) := by
        calc
          _ = 2*A*(D*C)*V := by ring
          _ = _ := by rw [←hC]; ring
      _ = (A+1)*8192*(U*L) := E.symm
      _ = D*(U*(8192*k*G)) := by
        rw [hk]
        calc
          _ = (3*L)*(U*(8192*k)) := by ring
          _ = _ := by rw [hL]; ring
  · have hv' : (0:ℚ) < V := by exact_mod_cast hv
    have hl' : (0:ℚ) < L := by exact_mod_cast hl
    have ha' : (1048576:ℚ) ≤ A := by exact_mod_cast hA
    have he : ((A:ℚ)+1)*8192*((U:ℚ)*L) = (2*(A:ℚ))*6561*((V:ℚ)*P) := by exact_mod_cast E
    have eq : (U:ℚ)/V = (2*6561*(P:ℚ)/(8192*L))*((A:ℚ)/(A+1)) := by
      field_simp
      linarith only [he]
    rw [eq]
    apply hcap.trans_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_iff₀ (by norm_num) (by linarith)).mpr
    linarith

theorem split_support {R M : Finset ℕ} {a : ℕ} (ha : 512 ≤ a) (hodd : a % 2 = 1)
    (hm : M ⊆ R) (hp : ∀ q ∈ R, q.Prime)
    (E : (2^a+1)*2^13*(∏ p∈R,(p+1)) = 2^(a+1)*3^8*(∏ p∈R,p))
    (L P C D G : ℕ) (cap : ℚ)
    (el : ∏ p∈M,(p+1) = L) (ep : ∏ p∈M,p = P)
    (hl : 0<L) (hd : 0<D) (c1 : 3*L = D*G) (c2 : 6561*P = D*C)
    (cb : cap < (2*6561*(P:ℚ)/(8192*L))*(1048576/1048577)) :
    (∏ p ∈ R \ M, (p+1)) ∣ 2^(a+1)*C*(∏ p∈R \ M,p) ∧
      cap < ∏ p∈R \ M, (((p:ℚ)+1)/p) := by
  rw [←Finset.prod_sdiff (f:=fun p => p+1) hm, ←Finset.prod_sdiff (f:=fun p => p) hm, el,ep] at E
  have ev : 2^(a+1) = 2*2^a := by rw [pow_succ,mul_comm]
  rw [ev] at E ⊢
  have hbig : 1048576 ≤ 2^a := calc
    _ = 2^20 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have kth : 3 ∣ 2^a+1 := by
    simpa using (Nat.odd_iff.mpr hodd).nat_add_dvd_pow_add_pow 2 1
  have hV : 0 < ∏ p ∈ R \ M,p := Finset.prod_pos (fun p h => (hp p (Finset.mem_sdiff.mp h).1).pos)
  obtain ⟨divs,lt⟩ := strip_arithmetic cap hbig hV hl hd kth c1 c2 cb E
  refine ⟨divs,?_⟩
  rw [Finset.prod_div_distrib]
  push_cast at lt
  exact lt

def table0 (p : ℕ) : Option ℕ :=
  if p ≤ 1277 then (if p ≤ 523 then (if p ≤ 151 then (if p ≤ 53 then (if p ≤ 19 then (if p ≤ 3 then (if p = 3 then some 8718696 else none) else (if p ≤ 11 then (if p = 11 then some 23532631 else none) else (if p = 19 then some 7039337 else none))) else (if p ≤ 43 then (if p ≤ 31 then (if p = 31 then some 18735113 else none) else (if p = 43 then some 270526 else none)) else (if p ≤ 47 then (if p = 47 then some 250000 else none) else (if p = 53 then some 7377672 else none)))) else (if p ≤ 107 then (if p ≤ 61 then (if p = 61 then some 2303901 else none) else (if p ≤ 71 then (if p = 71 then some 3381277 else none) else (if p = 107 then some 250000 else none))) else (if p ≤ 127 then (if p ≤ 113 then (if p = 113 then some 250000 else none) else (if p = 127 then some 250000 else none)) else (if p ≤ 131 then (if p = 131 then some 2162524 else none) else (if p = 151 then some 414079 else none))))) else (if p ≤ 263 then (if p ≤ 211 then (if p ≤ 191 then (if p = 191 then some 250000 else none) else (if p ≤ 197 then (if p = 197 then some 1520966 else none) else (if p = 211 then some 2625891 else none))) else (if p ≤ 241 then (if p ≤ 227 then (if p = 227 then some 1352811 else none) else (if p = 241 then some 250000 else none)) else (if p ≤ 257 then (if p = 257 then some 486618 else none) else (if p = 263 then some 1201713 else none)))) else (if p ≤ 383 then (if p ≤ 283 then (if p ≤ 281 then (if p = 281 then some 1140695 else none) else (if p = 283 then some 250000 else none)) else (if p ≤ 317 then (if p = 317 then some 250000 else none) else (if p = 383 then some 1307190 else none))) else (if p ≤ 431 then (if p ≤ 421 then (if p = 421 then some 250000 else none) else (if p = 431 then some 830528 else none)) else (if p ≤ 487 then (if p = 487 then some 250000 else none) else (if p = 523 then some 250000 else none)))))) else (if p ≤ 907 then (if p ≤ 677 then (if p ≤ 593 then (if p ≤ 557 then (if p = 557 then some 250000 else none) else (if p ≤ 563 then (if p = 563 then some 694358 else none) else (if p = 593 then some 671868 else none))) else (if p ≤ 641 then (if p ≤ 607 then (if p = 607 then some 1074608 else none) else (if p = 641 then some 250000 else none)) else (if p ≤ 647 then (if p = 647 then some 250000 else none) else (if p = 677 then some 739098 else none)))) else (if p ≤ 761 then (if p ≤ 743 then (if p ≤ 683 then (if p = 683 then some 616258 else none) else (if p = 743 then some 586671 else none)) else (if p ≤ 751 then (if p = 751 then some 250000 else none) else (if p = 761 then some 250000 else none))) else (if p ≤ 787 then (if p ≤ 773 then (if p = 773 then some 250000 else none) else (if p = 787 then some 250000 else none)) else (if p ≤ 863 then (if p = 863 then some 250000 else none) else (if p = 907 then some 250000 else none))))) else (if p ≤ 1033 then (if p ≤ 967 then (if p ≤ 911 then (if p = 911 then some 524568 else none) else (if p ≤ 953 then (if p = 953 then some 250000 else none) else (if p = 967 then some 46536797 else none))) else (if p ≤ 991 then (if p ≤ 971 then (if p = 971 then some 250000 else none) else (if p = 991 then some 17708162 else none)) else (if p ≤ 1031 then (if p = 1031 then some 250000 else none) else (if p = 1033 then some 250000 else none)))) else (if p ≤ 1151 then (if p ≤ 1097 then (if p ≤ 1051 then (if p = 1051 then some 250000 else none) else (if p = 1097 then some 250000 else none)) else (if p ≤ 1123 then (if p = 1123 then some 250000 else none) else (if p = 1151 then some 434594 else none))) else (if p ≤ 1187 then (if p ≤ 1181 then (if p = 1181 then some 423549 else none) else (if p = 1187 then some 250000 else none)) else (if p ≤ 1213 then (if p = 1213 then some 250000 else none) else (if p = 1277 then some 391696 else none))))))) else (if p ≤ 2711 then (if p ≤ 1901 then (if p ≤ 1531 then (if p ≤ 1367 then (if p ≤ 1283 then (if p = 1283 then some 250000 else none) else (if p ≤ 1361 then (if p = 1361 then some 367512 else none) else (if p = 1367 then some 250000 else none))) else (if p ≤ 1487 then (if p ≤ 1451 then (if p = 1451 then some 250000 else none) else (if p = 1487 then some 250000 else none)) else (if p ≤ 1523 then (if p = 1523 then some 328407 else none) else (if p = 1531 then some 653595 else none)))) else (if p ≤ 1697 then (if p ≤ 1571 then (if p = 1571 then some 250000 else none) else (if p ≤ 1583 then (if p = 1583 then some 250000 else none) else (if p = 1697 then some 250000 else none))) else (if p ≤ 1811 then (if p ≤ 1723 then (if p = 1723 then some 250000 else none) else (if p = 1811 then some 276167 else none)) else (if p ≤ 1823 then (if p = 1823 then some 250000 else none) else (if p = 1901 then some 263089 else none))))) else (if p ≤ 2297 then (if p ≤ 1951 then (if p ≤ 1907 then (if p = 1907 then some 250000 else none) else (if p ≤ 1933 then (if p = 1933 then some 250000 else none) else (if p = 1951 then some 250000 else none))) else (if p ≤ 2111 then (if p ≤ 2063 then (if p = 2063 then some 250000 else none) else (if p = 2111 then some 250000 else none)) else (if p ≤ 2251 then (if p = 2251 then some 250000 else none) else (if p = 2297 then some 250000 else none)))) else (if p ≤ 2543 then (if p ≤ 2371 then (if p ≤ 2357 then (if p = 2357 then some 250000 else none) else (if p = 2371 then some 250000 else none)) else (if p ≤ 2531 then (if p = 2531 then some 250000 else none) else (if p = 2543 then some 250000 else none))) else (if p ≤ 2683 then (if p ≤ 2591 then (if p = 2591 then some 250000 else none) else (if p = 2683 then some 250000 else none)) else (if p ≤ 2707 then (if p = 2707 then some 369549 else none) else (if p = 2711 then some 250000 else none)))))) else (if p ≤ 3391 then (if p ≤ 2971 then (if p ≤ 2861 then (if p ≤ 2731 then (if p = 2731 then some 250000 else none) else (if p ≤ 2837 then (if p = 2837 then some 250000 else none) else (if p = 2861 then some 250000 else none))) else (if p ≤ 2903 then (if p ≤ 2887 then (if p = 2887 then some 250000 else none) else (if p = 2903 then some 250000 else none)) else (if p ≤ 2927 then (if p = 2927 then some 250000 else none) else (if p = 2971 then some 250000 else none)))) else (if p ≤ 3167 then (if p ≤ 3083 then (if p ≤ 3061 then (if p = 3061 then some 326797 else none) else (if p = 3083 then some 250000 else none)) else (if p ≤ 3137 then (if p = 3137 then some 250000 else none) else (if p = 3167 then some 250000 else none))) else (if p ≤ 3347 then (if p ≤ 3343 then (if p = 3343 then some 250000 else none) else (if p = 3347 then some 250000 else none)) else (if p ≤ 3371 then (if p = 3371 then some 250000 else none) else (if p = 3391 then some 294985 else none))))) else (if p ≤ 3643 then (if p ≤ 3557 then (if p ≤ 3407 then (if p = 3407 then some 250000 else none) else (if p ≤ 3533 then (if p = 3533 then some 250000 else none) else (if p = 3557 then some 250000 else none))) else (if p ≤ 3623 then (if p ≤ 3571 then (if p = 3571 then some 250000 else none) else (if p = 3623 then some 250000 else none)) else (if p ≤ 3631 then (if p = 3631 then some 250000 else none) else (if p = 3643 then some 250000 else none)))) else (if p ≤ 3803 then (if p ≤ 3761 then (if p ≤ 3697 then (if p = 3697 then some 270563 else none) else (if p = 3761 then some 250000 else none)) else (if p ≤ 3797 then (if p = 3797 then some 250000 else none) else (if p = 3803 then some 250000 else none))) else (if p ≤ 3851 then (if p ≤ 3833 then (if p = 3833 then some 250000 else none) else (if p = 3851 then some 250000 else none)) else (if p ≤ 3881 then (if p = 3881 then some 250000 else none) else (if p = 3967 then some 18478375 else none)))))))

def fees0 : List (ℕ × ℕ) :=
  [(43, 1), (47, 127025), (53, 1), (71, 1), (127, 81260), (151, 1), (211, 1), (283, 4019), (487, 1), (751, 13316), (907, 1), (967, 1), (1213, 1), (1723, 1), (2251, 1), (2371, 1), (2707, 1), (2971, 1), (3697, 1), (4111, 1), (4723, 1), (5107, 1), (5413, 1), (5503, 930), (6007, 830), (6091, 1), (6121, 1), (6781, 1)]

def deny0 : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 67, 83, 331, 661]

def table1 (p : ℕ) : Option ℕ :=
  if p ≤ 1283 then (if p ≤ 443 then (if p ≤ 131 then (if p ≤ 53 then (if p ≤ 11 then (if p ≤ 3 then (if p = 3 then some 7921290 else none) else (if p = 11 then some 2197792 else none)) else (if p ≤ 31 then (if p = 31 then some 17168631 else none) else (if p ≤ 37 then (if p = 37 then some 13952055 else none) else (if p = 53 then some 4990521 else none)))) else (if p ≤ 73 then (if p ≤ 61 then (if p = 61 then some 762686 else none) else (if p ≤ 71 then (if p = 71 then some 1795530 else none) else (if p = 73 then some 250000 else none))) else (if p ≤ 107 then (if p = 107 then some 250000 else none) else (if p ≤ 127 then (if p = 127 then some 250000 else none) else (if p = 131 then some 2162524 else none))))) else (if p ≤ 263 then (if p ≤ 197 then (if p ≤ 191 then (if p = 191 then some 250000 else none) else (if p = 197 then some 1520966 else none)) else (if p ≤ 211 then (if p = 211 then some 250000 else none) else (if p ≤ 241 then (if p = 241 then some 250000 else none) else (if p = 263 then some 1201713 else none)))) else (if p ≤ 383 then (if p ≤ 283 then (if p = 283 then some 250000 else none) else (if p ≤ 317 then (if p = 317 then some 250000 else none) else (if p = 383 then some 1307190 else none))) else (if p ≤ 421 then (if p = 421 then some 250000 else none) else (if p ≤ 431 then (if p = 431 then some 830528 else none) else (if p = 443 then some 250000 else none)))))) else (if p ≤ 887 then (if p ≤ 641 then (if p ≤ 523 then (if p ≤ 487 then (if p = 487 then some 250000 else none) else (if p = 523 then some 250000 else none)) else (if p ≤ 557 then (if p = 557 then some 250000 else none) else (if p ≤ 593 then (if p = 593 then some 671868 else none) else (if p = 641 then some 250000 else none)))) else (if p ≤ 761 then (if p ≤ 647 then (if p = 647 then some 250000 else none) else (if p ≤ 743 then (if p = 743 then some 586671 else none) else (if p = 761 then some 250000 else none))) else (if p ≤ 787 then (if p = 787 then some 250000 else none) else (if p ≤ 863 then (if p = 863 then some 250000 else none) else (if p = 887 then some 531999 else none))))) else (if p ≤ 1051 then (if p ≤ 967 then (if p ≤ 953 then (if p = 953 then some 250000 else none) else (if p = 967 then some 767460 else none)) else (if p ≤ 971 then (if p = 971 then some 250000 else none) else (if p ≤ 991 then (if p = 991 then some 252334 else none) else (if p = 1051 then some 250000 else none)))) else (if p ≤ 1181 then (if p ≤ 1097 then (if p = 1097 then some 250000 else none) else (if p ≤ 1151 then (if p = 1151 then some 434594 else none) else (if p = 1181 then some 423549 else none))) else (if p ≤ 1187 then (if p = 1187 then some 250000 else none) else (if p ≤ 1277 then (if p = 1277 then some 391696 else none) else (if p = 1283 then some 250000 else none))))))) else (if p ≤ 2543 then (if p ≤ 1907 then (if p ≤ 1571 then (if p ≤ 1487 then (if p ≤ 1451 then (if p = 1451 then some 250000 else none) else (if p = 1487 then some 250000 else none)) else (if p ≤ 1523 then (if p = 1523 then some 328407 else none) else (if p ≤ 1531 then (if p = 1531 then some 653595 else none) else (if p = 1571 then some 250000 else none)))) else (if p ≤ 1697 then (if p ≤ 1583 then (if p = 1583 then some 250000 else none) else (if p ≤ 1627 then (if p = 1627 then some 557485 else none) else (if p = 1697 then some 250000 else none))) else (if p ≤ 1723 then (if p = 1723 then some 250000 else none) else (if p ≤ 1901 then (if p = 1901 then some 263089 else none) else (if p = 1907 then some 250000 else none))))) else (if p ≤ 2293 then (if p ≤ 1951 then (if p ≤ 1933 then (if p = 1933 then some 250000 else none) else (if p = 1951 then some 250000 else none)) else (if p ≤ 1997 then (if p = 1997 then some 250000 else none) else (if p ≤ 2111 then (if p = 2111 then some 250000 else none) else (if p = 2293 then some 250000 else none)))) else (if p ≤ 2371 then (if p ≤ 2297 then (if p = 2297 then some 250000 else none) else (if p ≤ 2357 then (if p = 2357 then some 250000 else none) else (if p = 2371 then some 250000 else none))) else (if p ≤ 2441 then (if p = 2441 then some 250000 else none) else (if p ≤ 2531 then (if p = 2531 then some 250000 else none) else (if p = 2543 then some 250000 else none)))))) else (if p ≤ 3167 then (if p ≤ 2861 then (if p ≤ 2657 then (if p ≤ 2591 then (if p = 2591 then some 250000 else none) else (if p = 2657 then some 250000 else none)) else (if p ≤ 2663 then (if p = 2663 then some 250000 else none) else (if p ≤ 2683 then (if p = 2683 then some 250000 else none) else (if p = 2861 then some 250000 else none)))) else (if p ≤ 2971 then (if p ≤ 2903 then (if p = 2903 then some 250000 else none) else (if p ≤ 2927 then (if p = 2927 then some 250000 else none) else (if p = 2971 then some 250000 else none))) else (if p ≤ 3061 then (if p = 3061 then some 326797 else none) else (if p ≤ 3137 then (if p = 3137 then some 250000 else none) else (if p = 3167 then some 250000 else none))))) else (if p ≤ 3557 then (if p ≤ 3391 then (if p ≤ 3253 then (if p = 3253 then some 250000 else none) else (if p ≤ 3347 then (if p = 3347 then some 250000 else none) else (if p = 3391 then some 294985 else none))) else (if p ≤ 3407 then (if p = 3407 then some 250000 else none) else (if p ≤ 3547 then (if p = 3547 then some 250000 else none) else (if p = 3557 then some 250000 else none)))) else (if p ≤ 3833 then (if p ≤ 3797 then (if p = 3797 then some 250000 else none) else (if p ≤ 3803 then (if p = 3803 then some 250000 else none) else (if p = 3833 then some 250000 else none))) else (if p ≤ 3851 then (if p = 3851 then some 250000 else none) else (if p ≤ 3881 then (if p = 3881 then some 250000 else none) else (if p = 3967 then some 252143 else none)))))))

def fees1 : List (ℕ × ℕ) :=
  [(61, 1), (127, 81260), (211, 1), (241, 1), (283, 19854), (421, 23753), (487, 15401), (1723, 1), (2371, 1), (2971, 1), (3253, 1), (4723, 1), (5107, 1), (6091, 1), (6121, 1), (6781, 1), (7927, 1), (7933, 1)]

def deny1 : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 43, 47, 67, 83, 331, 661]

def table2 (p : ℕ) : Option ℕ :=
  if p ≤ 1187 then (if p ≤ 431 then (if p ≤ 131 then (if p ≤ 47 then (if p ≤ 11 then (if p ≤ 3 then (if p = 3 then some 8718696 else none) else (if p = 11 then some 2197792 else none)) else (if p ≤ 31 then (if p = 31 then some 1259334 else none) else (if p ≤ 37 then (if p = 37 then some 13952055 else none) else (if p = 47 then some 250000 else none)))) else (if p ≤ 73 then (if p ≤ 53 then (if p = 53 then some 7377672 else none) else (if p ≤ 71 then (if p = 71 then some 3381277 else none) else (if p = 73 then some 250000 else none))) else (if p ≤ 107 then (if p = 107 then some 250000 else none) else (if p ≤ 127 then (if p = 127 then some 250000 else none) else (if p = 131 then some 2162524 else none))))) else (if p ≤ 263 then (if p ≤ 197 then (if p ≤ 191 then (if p = 191 then some 250000 else none) else (if p = 197 then some 1520966 else none)) else (if p ≤ 211 then (if p = 211 then some 2625891 else none) else (if p ≤ 241 then (if p = 241 then some 250000 else none) else (if p = 263 then some 1201713 else none)))) else (if p ≤ 317 then (if p ≤ 281 then (if p = 281 then some 1140695 else none) else (if p ≤ 283 then (if p = 283 then some 250000 else none) else (if p = 317 then some 250000 else none))) else (if p ≤ 383 then (if p = 383 then some 1307190 else none) else (if p ≤ 421 then (if p = 421 then some 250000 else none) else (if p = 431 then some 830528 else none)))))) else (if p ≤ 787 then (if p ≤ 593 then (if p ≤ 523 then (if p ≤ 443 then (if p = 443 then some 250000 else none) else (if p = 523 then some 250000 else none)) else (if p ≤ 557 then (if p = 557 then some 250000 else none) else (if p ≤ 563 then (if p = 563 then some 694358 else none) else (if p = 593 then some 671868 else none)))) else (if p ≤ 743 then (if p ≤ 641 then (if p = 641 then some 250000 else none) else (if p ≤ 647 then (if p = 647 then some 250000 else none) else (if p = 743 then some 586671 else none))) else (if p ≤ 751 then (if p = 751 then some 250000 else none) else (if p ≤ 761 then (if p = 761 then some 250000 else none) else (if p = 787 then some 250000 else none))))) else (if p ≤ 991 then (if p ≤ 953 then (if p ≤ 863 then (if p = 863 then some 250000 else none) else (if p ≤ 887 then (if p = 887 then some 531999 else none) else (if p = 953 then some 250000 else none))) else (if p ≤ 967 then (if p = 967 then some 767460 else none) else (if p ≤ 971 then (if p = 971 then some 250000 else none) else (if p = 991 then some 250000 else none)))) else (if p ≤ 1123 then (if p ≤ 1033 then (if p = 1033 then some 250000 else none) else (if p ≤ 1051 then (if p = 1051 then some 250000 else none) else (if p = 1123 then some 250000 else none))) else (if p ≤ 1151 then (if p = 1151 then some 434594 else none) else (if p ≤ 1181 then (if p = 1181 then some 423549 else none) else (if p = 1187 then some 250000 else none))))))) else (if p ≤ 2531 then (if p ≤ 1723 then (if p ≤ 1523 then (if p ≤ 1283 then (if p ≤ 1277 then (if p = 1277 then some 391696 else none) else (if p = 1283 then some 250000 else none)) else (if p ≤ 1451 then (if p = 1451 then some 250000 else none) else (if p ≤ 1487 then (if p = 1487 then some 250000 else none) else (if p = 1523 then some 328407 else none)))) else (if p ≤ 1583 then (if p ≤ 1531 then (if p = 1531 then some 653595 else none) else (if p ≤ 1571 then (if p = 1571 then some 250000 else none) else (if p = 1583 then some 250000 else none))) else (if p ≤ 1627 then (if p = 1627 then some 557485 else none) else (if p ≤ 1697 then (if p = 1697 then some 250000 else none) else (if p = 1723 then some 250000 else none))))) else (if p ≤ 2251 then (if p ≤ 1933 then (if p ≤ 1901 then (if p = 1901 then some 263089 else none) else (if p ≤ 1907 then (if p = 1907 then some 250000 else none) else (if p = 1933 then some 250000 else none))) else (if p ≤ 1997 then (if p = 1997 then some 250000 else none) else (if p ≤ 2111 then (if p = 2111 then some 250000 else none) else (if p = 2251 then some 250000 else none)))) else (if p ≤ 2357 then (if p ≤ 2293 then (if p = 2293 then some 250000 else none) else (if p ≤ 2297 then (if p = 2297 then some 250000 else none) else (if p = 2357 then some 250000 else none))) else (if p ≤ 2371 then (if p = 2371 then some 250000 else none) else (if p ≤ 2441 then (if p = 2441 then some 250000 else none) else (if p = 2531 then some 250000 else none)))))) else (if p ≤ 3253 then (if p ≤ 2861 then (if p ≤ 2591 then (if p ≤ 2543 then (if p = 2543 then some 250000 else none) else (if p = 2591 then some 250000 else none)) else (if p ≤ 2657 then (if p = 2657 then some 250000 else none) else (if p ≤ 2663 then (if p = 2663 then some 250000 else none) else (if p = 2861 then some 250000 else none)))) else (if p ≤ 3061 then (if p ≤ 2903 then (if p = 2903 then some 250000 else none) else (if p ≤ 2971 then (if p = 2971 then some 250000 else none) else (if p = 3061 then some 326797 else none))) else (if p ≤ 3137 then (if p = 3137 then some 250000 else none) else (if p ≤ 3167 then (if p = 3167 then some 250000 else none) else (if p = 3253 then some 250000 else none))))) else (if p ≤ 3557 then (if p ≤ 3391 then (if p ≤ 3347 then (if p = 3347 then some 250000 else none) else (if p ≤ 3371 then (if p = 3371 then some 250000 else none) else (if p = 3391 then some 294985 else none))) else (if p ≤ 3407 then (if p = 3407 then some 250000 else none) else (if p ≤ 3547 then (if p = 3547 then some 250000 else none) else (if p = 3557 then some 250000 else none)))) else (if p ≤ 3833 then (if p ≤ 3797 then (if p = 3797 then some 250000 else none) else (if p ≤ 3803 then (if p = 3803 then some 250000 else none) else (if p = 3833 then some 250000 else none))) else (if p ≤ 3851 then (if p = 3851 then some 250000 else none) else (if p ≤ 3881 then (if p = 3881 then some 250000 else none) else (if p = 3967 then some 1007001 else none)))))))

def fees2 : List (ℕ × ℕ) :=
  [(47, 127025), (53, 1), (71, 1), (127, 81260), (211, 1), (241, 1), (283, 4019), (751, 13316), (991, 1), (1723, 1), (2251, 1), (2371, 1), (2971, 1), (3253, 1), (3967, 1), (4723, 1), (5107, 1), (6007, 830), (6091, 1), (6121, 1), (6781, 1), (7927, 24)]

def deny2 : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 43, 61, 67, 83, 331, 661]

def table3 (p : ℕ) : Option ℕ :=
  if p ≤ 1277 then (if p ≤ 487 then (if p ≤ 191 then (if p ≤ 53 then (if p ≤ 31 then (if p ≤ 3 then (if p = 3 then some 8718696 else none) else (if p ≤ 11 then (if p = 11 then some 2197792 else none) else (if p = 31 then some 18735113 else none))) else (if p ≤ 37 then (if p = 37 then some 250000 else none) else (if p ≤ 47 then (if p = 47 then some 250000 else none) else (if p = 53 then some 7377672 else none)))) else (if p ≤ 107 then (if p ≤ 61 then (if p = 61 then some 2303901 else none) else (if p ≤ 71 then (if p = 71 then some 3381277 else none) else (if p = 107 then some 250000 else none))) else (if p ≤ 127 then (if p = 127 then some 250000 else none) else (if p ≤ 131 then (if p = 131 then some 2162524 else none) else (if p = 191 then some 250000 else none))))) else (if p ≤ 283 then (if p ≤ 241 then (if p ≤ 197 then (if p = 197 then some 1520966 else none) else (if p ≤ 211 then (if p = 211 then some 2625891 else none) else (if p = 241 then some 250000 else none))) else (if p ≤ 263 then (if p = 263 then some 1201713 else none) else (if p ≤ 281 then (if p = 281 then some 1140695 else none) else (if p = 283 then some 250000 else none)))) else (if p ≤ 421 then (if p ≤ 317 then (if p = 317 then some 250000 else none) else (if p ≤ 383 then (if p = 383 then some 1307190 else none) else (if p = 421 then some 250000 else none))) else (if p ≤ 431 then (if p = 431 then some 830528 else none) else (if p ≤ 443 then (if p = 443 then some 250000 else none) else (if p = 487 then some 250000 else none)))))) else (if p ≤ 887 then (if p ≤ 647 then (if p ≤ 563 then (if p ≤ 523 then (if p = 523 then some 250000 else none) else (if p ≤ 557 then (if p = 557 then some 250000 else none) else (if p = 563 then some 694358 else none))) else (if p ≤ 593 then (if p = 593 then some 671868 else none) else (if p ≤ 641 then (if p = 641 then some 250000 else none) else (if p = 647 then some 250000 else none)))) else (if p ≤ 761 then (if p ≤ 743 then (if p = 743 then some 586671 else none) else (if p ≤ 751 then (if p = 751 then some 250000 else none) else (if p = 761 then some 250000 else none))) else (if p ≤ 787 then (if p = 787 then some 250000 else none) else (if p ≤ 863 then (if p = 863 then some 250000 else none) else (if p = 887 then some 531999 else none))))) else (if p ≤ 1051 then (if p ≤ 971 then (if p ≤ 953 then (if p = 953 then some 250000 else none) else (if p ≤ 967 then (if p = 967 then some 767460 else none) else (if p = 971 then some 250000 else none))) else (if p ≤ 991 then (if p = 991 then some 252334 else none) else (if p ≤ 1033 then (if p = 1033 then some 250000 else none) else (if p = 1051 then some 250000 else none)))) else (if p ≤ 1151 then (if p ≤ 1097 then (if p = 1097 then some 250000 else none) else (if p ≤ 1123 then (if p = 1123 then some 250000 else none) else (if p = 1151 then some 434594 else none))) else (if p ≤ 1181 then (if p = 1181 then some 423549 else none) else (if p ≤ 1187 then (if p = 1187 then some 250000 else none) else (if p = 1277 then some 391696 else none))))))) else (if p ≤ 2543 then (if p ≤ 1907 then (if p ≤ 1571 then (if p ≤ 1487 then (if p ≤ 1283 then (if p = 1283 then some 250000 else none) else (if p ≤ 1451 then (if p = 1451 then some 250000 else none) else (if p = 1487 then some 250000 else none))) else (if p ≤ 1523 then (if p = 1523 then some 328407 else none) else (if p ≤ 1531 then (if p = 1531 then some 653595 else none) else (if p = 1571 then some 250000 else none)))) else (if p ≤ 1697 then (if p ≤ 1583 then (if p = 1583 then some 250000 else none) else (if p ≤ 1627 then (if p = 1627 then some 557485 else none) else (if p = 1697 then some 250000 else none))) else (if p ≤ 1723 then (if p = 1723 then some 250000 else none) else (if p ≤ 1901 then (if p = 1901 then some 263089 else none) else (if p = 1907 then some 250000 else none))))) else (if p ≤ 2293 then (if p ≤ 1997 then (if p ≤ 1933 then (if p = 1933 then some 250000 else none) else (if p ≤ 1951 then (if p = 1951 then some 250000 else none) else (if p = 1997 then some 250000 else none))) else (if p ≤ 2111 then (if p = 2111 then some 250000 else none) else (if p ≤ 2251 then (if p = 2251 then some 250000 else none) else (if p = 2293 then some 250000 else none)))) else (if p ≤ 2371 then (if p ≤ 2297 then (if p = 2297 then some 250000 else none) else (if p ≤ 2357 then (if p = 2357 then some 250000 else none) else (if p = 2371 then some 250000 else none))) else (if p ≤ 2441 then (if p = 2441 then some 250000 else none) else (if p ≤ 2531 then (if p = 2531 then some 250000 else none) else (if p = 2543 then some 250000 else none)))))) else (if p ≤ 3253 then (if p ≤ 2903 then (if p ≤ 2663 then (if p ≤ 2591 then (if p = 2591 then some 250000 else none) else (if p ≤ 2657 then (if p = 2657 then some 250000 else none) else (if p = 2663 then some 250000 else none))) else (if p ≤ 2683 then (if p = 2683 then some 250000 else none) else (if p ≤ 2861 then (if p = 2861 then some 250000 else none) else (if p = 2903 then some 250000 else none)))) else (if p ≤ 3061 then (if p ≤ 2927 then (if p = 2927 then some 250000 else none) else (if p ≤ 2971 then (if p = 2971 then some 250000 else none) else (if p = 3061 then some 326797 else none))) else (if p ≤ 3137 then (if p = 3137 then some 250000 else none) else (if p ≤ 3167 then (if p = 3167 then some 250000 else none) else (if p = 3253 then some 250000 else none))))) else (if p ≤ 3557 then (if p ≤ 3391 then (if p ≤ 3347 then (if p = 3347 then some 250000 else none) else (if p ≤ 3371 then (if p = 3371 then some 250000 else none) else (if p = 3391 then some 294985 else none))) else (if p ≤ 3407 then (if p = 3407 then some 250000 else none) else (if p ≤ 3547 then (if p = 3547 then some 250000 else none) else (if p = 3557 then some 250000 else none)))) else (if p ≤ 3833 then (if p ≤ 3797 then (if p = 3797 then some 250000 else none) else (if p ≤ 3803 then (if p = 3803 then some 250000 else none) else (if p = 3833 then some 250000 else none))) else (if p ≤ 3851 then (if p = 3851 then some 250000 else none) else (if p ≤ 3881 then (if p = 3881 then some 250000 else none) else (if p = 3967 then some 252143 else none)))))))

def fees3 : List (ℕ × ℕ) :=
  [(47, 127025), (53, 1), (71, 1), (127, 81260), (211, 1), (241, 1), (283, 4019), (487, 1), (751, 13316), (1723, 1), (2251, 1), (2371, 1), (2971, 1), (3253, 1), (4723, 1), (5107, 1), (6007, 830), (6091, 1), (6121, 1), (6781, 1), (7927, 1), (7933, 1)]

def deny3 : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 43, 67, 73, 83, 331, 661]

def table4 (p : ℕ) : Option ℕ :=
  if p ≤ 1451 then (if p ≤ 443 then (if p ≤ 131 then (if p ≤ 43 then (if p ≤ 11 then (if p ≤ 3 then (if p = 3 then some 7921290 else none) else (if p = 11 then some 23532631 else none)) else (if p ≤ 31 then (if p = 31 then some 1259334 else none) else (if p ≤ 37 then (if p = 37 then some 13952055 else none) else (if p = 43 then some 270526 else none)))) else (if p ≤ 73 then (if p ≤ 53 then (if p = 53 then some 4990521 else none) else (if p ≤ 71 then (if p = 71 then some 1795530 else none) else (if p = 73 then some 250000 else none))) else (if p ≤ 107 then (if p = 107 then some 250000 else none) else (if p ≤ 127 then (if p = 127 then some 250000 else none) else (if p = 131 then some 2162524 else none))))) else (if p ≤ 263 then (if p ≤ 211 then (if p ≤ 191 then (if p = 191 then some 250000 else none) else (if p ≤ 197 then (if p = 197 then some 1520966 else none) else (if p = 211 then some 250000 else none))) else (if p ≤ 241 then (if p = 241 then some 250000 else none) else (if p ≤ 257 then (if p = 257 then some 486618 else none) else (if p = 263 then some 1201713 else none)))) else (if p ≤ 383 then (if p ≤ 283 then (if p = 283 then some 250000 else none) else (if p ≤ 317 then (if p = 317 then some 250000 else none) else (if p = 383 then some 1307190 else none))) else (if p ≤ 421 then (if p = 421 then some 250000 else none) else (if p ≤ 431 then (if p = 431 then some 830528 else none) else (if p = 443 then some 250000 else none)))))) else (if p ≤ 887 then (if p ≤ 647 then (if p ≤ 557 then (if p ≤ 523 then (if p = 523 then some 250000 else none) else (if p = 557 then some 250000 else none)) else (if p ≤ 593 then (if p = 593 then some 671868 else none) else (if p ≤ 641 then (if p = 641 then some 250000 else none) else (if p = 647 then some 250000 else none)))) else (if p ≤ 773 then (if p ≤ 743 then (if p = 743 then some 586671 else none) else (if p ≤ 761 then (if p = 761 then some 250000 else none) else (if p = 773 then some 250000 else none))) else (if p ≤ 787 then (if p = 787 then some 250000 else none) else (if p ≤ 863 then (if p = 863 then some 250000 else none) else (if p = 887 then some 531999 else none))))) else (if p ≤ 1051 then (if p ≤ 971 then (if p ≤ 953 then (if p = 953 then some 250000 else none) else (if p ≤ 967 then (if p = 967 then some 767460 else none) else (if p = 971 then some 250000 else none))) else (if p ≤ 991 then (if p = 991 then some 250000 else none) else (if p ≤ 1031 then (if p = 1031 then some 250000 else none) else (if p = 1051 then some 250000 else none)))) else (if p ≤ 1187 then (if p ≤ 1151 then (if p = 1151 then some 434594 else none) else (if p ≤ 1181 then (if p = 1181 then some 423549 else none) else (if p = 1187 then some 250000 else none))) else (if p ≤ 1277 then (if p = 1277 then some 391696 else none) else (if p ≤ 1283 then (if p = 1283 then some 250000 else none) else (if p = 1451 then some 250000 else none))))))) else (if p ≤ 2657 then (if p ≤ 1933 then (if p ≤ 1583 then (if p ≤ 1523 then (if p ≤ 1487 then (if p = 1487 then some 250000 else none) else (if p = 1523 then some 328407 else none)) else (if p ≤ 1531 then (if p = 1531 then some 653595 else none) else (if p ≤ 1571 then (if p = 1571 then some 250000 else none) else (if p = 1583 then some 250000 else none)))) else (if p ≤ 1723 then (if p ≤ 1627 then (if p = 1627 then some 557485 else none) else (if p ≤ 1697 then (if p = 1697 then some 250000 else none) else (if p = 1723 then some 250000 else none))) else (if p ≤ 1901 then (if p = 1901 then some 263089 else none) else (if p ≤ 1907 then (if p = 1907 then some 250000 else none) else (if p = 1933 then some 250000 else none))))) else (if p ≤ 2357 then (if p ≤ 2111 then (if p ≤ 1997 then (if p = 1997 then some 250000 else none) else (if p ≤ 2063 then (if p = 2063 then some 250000 else none) else (if p = 2111 then some 250000 else none))) else (if p ≤ 2293 then (if p = 2293 then some 250000 else none) else (if p ≤ 2297 then (if p = 2297 then some 250000 else none) else (if p = 2357 then some 250000 else none)))) else (if p ≤ 2531 then (if p ≤ 2371 then (if p = 2371 then some 250000 else none) else (if p ≤ 2441 then (if p = 2441 then some 250000 else none) else (if p = 2531 then some 250000 else none))) else (if p ≤ 2543 then (if p = 2543 then some 250000 else none) else (if p ≤ 2591 then (if p = 2591 then some 250000 else none) else (if p = 2657 then some 250000 else none)))))) else (if p ≤ 3253 then (if p ≤ 2971 then (if p ≤ 2837 then (if p ≤ 2663 then (if p = 2663 then some 250000 else none) else (if p = 2837 then some 250000 else none)) else (if p ≤ 2861 then (if p = 2861 then some 250000 else none) else (if p ≤ 2903 then (if p = 2903 then some 250000 else none) else (if p = 2971 then some 250000 else none)))) else (if p ≤ 3137 then (if p ≤ 3061 then (if p = 3061 then some 326797 else none) else (if p ≤ 3083 then (if p = 3083 then some 250000 else none) else (if p = 3137 then some 250000 else none))) else (if p ≤ 3167 then (if p = 3167 then some 250000 else none) else (if p ≤ 3181 then (if p = 3181 then some 314465 else none) else (if p = 3253 then some 250000 else none))))) else (if p ≤ 3697 then (if p ≤ 3407 then (if p ≤ 3347 then (if p = 3347 then some 250000 else none) else (if p ≤ 3391 then (if p = 3391 then some 294985 else none) else (if p = 3407 then some 250000 else none))) else (if p ≤ 3547 then (if p = 3547 then some 250000 else none) else (if p ≤ 3557 then (if p = 3557 then some 250000 else none) else (if p = 3697 then some 270563 else none)))) else (if p ≤ 3833 then (if p ≤ 3797 then (if p = 3797 then some 250000 else none) else (if p ≤ 3803 then (if p = 3803 then some 250000 else none) else (if p = 3833 then some 250000 else none))) else (if p ≤ 3851 then (if p = 3851 then some 250000 else none) else (if p ≤ 3881 then (if p = 3881 then some 250000 else none) else (if p = 3967 then some 252143 else none)))))))

def fees4 : List (ℕ × ℕ) :=
  [(43, 1), (127, 81260), (211, 1), (283, 19854), (421, 23753), (991, 1), (1723, 1), (2371, 1), (2971, 1), (3253, 1), (3697, 1), (4111, 1), (4723, 1), (5107, 1), (5503, 930), (6091, 1), (6121, 1), (6361, 1), (6781, 1), (7927, 24), (7933, 1)]

def deny4 : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 47, 61, 67, 83, 331, 661]

def table5 (p : ℕ) : Option ℕ :=
  if p ≤ 1277 then (if p ≤ 443 then (if p ≤ 191 then (if p ≤ 47 then (if p ≤ 31 then (if p ≤ 3 then (if p = 3 then some 8718696 else none) else (if p ≤ 11 then (if p = 11 then some 23627772 else none) else (if p = 31 then some 1261670 else none))) else (if p ≤ 37 then (if p = 37 then some 250000 else none) else (if p ≤ 43 then (if p = 43 then some 363504 else none) else (if p = 47 then some 250000 else none)))) else (if p ≤ 107 then (if p ≤ 53 then (if p = 53 then some 7377672 else none) else (if p ≤ 71 then (if p = 71 then some 3784452 else none) else (if p = 107 then some 250000 else none))) else (if p ≤ 127 then (if p = 127 then some 250000 else none) else (if p ≤ 131 then (if p = 131 then some 2162524 else none) else (if p = 191 then some 250000 else none))))) else (if p ≤ 281 then (if p ≤ 241 then (if p ≤ 197 then (if p = 197 then some 1520966 else none) else (if p ≤ 211 then (if p = 211 then some 2625891 else none) else (if p = 241 then some 250000 else none))) else (if p ≤ 257 then (if p = 257 then some 486618 else none) else (if p ≤ 263 then (if p = 263 then some 1201713 else none) else (if p = 281 then some 1140695 else none)))) else (if p ≤ 383 then (if p ≤ 283 then (if p = 283 then some 250000 else none) else (if p ≤ 317 then (if p = 317 then some 250000 else none) else (if p = 383 then some 1307190 else none))) else (if p ≤ 421 then (if p = 421 then some 250000 else none) else (if p ≤ 431 then (if p = 431 then some 830528 else none) else (if p = 443 then some 250000 else none)))))) else (if p ≤ 863 then (if p ≤ 647 then (if p ≤ 563 then (if p ≤ 523 then (if p = 523 then some 250000 else none) else (if p ≤ 557 then (if p = 557 then some 250000 else none) else (if p = 563 then some 694358 else none))) else (if p ≤ 593 then (if p = 593 then some 671868 else none) else (if p ≤ 641 then (if p = 641 then some 250000 else none) else (if p = 647 then some 250000 else none)))) else (if p ≤ 761 then (if p ≤ 743 then (if p = 743 then some 586671 else none) else (if p ≤ 751 then (if p = 751 then some 250000 else none) else (if p = 761 then some 250000 else none))) else (if p ≤ 773 then (if p = 773 then some 250000 else none) else (if p ≤ 787 then (if p = 787 then some 250000 else none) else (if p = 863 then some 250000 else none))))) else (if p ≤ 1031 then (if p ≤ 967 then (if p ≤ 887 then (if p = 887 then some 531999 else none) else (if p ≤ 953 then (if p = 953 then some 250000 else none) else (if p = 967 then some 767460 else none))) else (if p ≤ 971 then (if p = 971 then some 250000 else none) else (if p ≤ 991 then (if p = 991 then some 252334 else none) else (if p = 1031 then some 250000 else none)))) else (if p ≤ 1123 then (if p ≤ 1033 then (if p = 1033 then some 250000 else none) else (if p ≤ 1051 then (if p = 1051 then some 250000 else none) else (if p = 1123 then some 250000 else none))) else (if p ≤ 1181 then (if p ≤ 1151 then (if p = 1151 then some 434594 else none) else (if p = 1181 then some 423549 else none)) else (if p ≤ 1187 then (if p = 1187 then some 250000 else none) else (if p = 1277 then some 391696 else none))))))) else (if p ≤ 2591 then (if p ≤ 1907 then (if p ≤ 1571 then (if p ≤ 1487 then (if p ≤ 1283 then (if p = 1283 then some 250000 else none) else (if p ≤ 1451 then (if p = 1451 then some 250000 else none) else (if p = 1487 then some 250000 else none))) else (if p ≤ 1523 then (if p = 1523 then some 328407 else none) else (if p ≤ 1531 then (if p = 1531 then some 653595 else none) else (if p = 1571 then some 250000 else none)))) else (if p ≤ 1697 then (if p ≤ 1583 then (if p = 1583 then some 250000 else none) else (if p ≤ 1627 then (if p = 1627 then some 557485 else none) else (if p = 1697 then some 250000 else none))) else (if p ≤ 1723 then (if p = 1723 then some 250000 else none) else (if p ≤ 1901 then (if p = 1901 then some 263089 else none) else (if p = 1907 then some 250000 else none))))) else (if p ≤ 2293 then (if p ≤ 2063 then (if p ≤ 1933 then (if p = 1933 then some 250000 else none) else (if p ≤ 1997 then (if p = 1997 then some 250000 else none) else (if p = 2063 then some 250000 else none))) else (if p ≤ 2111 then (if p = 2111 then some 250000 else none) else (if p ≤ 2251 then (if p = 2251 then some 250000 else none) else (if p = 2293 then some 250000 else none)))) else (if p ≤ 2371 then (if p ≤ 2297 then (if p = 2297 then some 250000 else none) else (if p ≤ 2357 then (if p = 2357 then some 250000 else none) else (if p = 2371 then some 250000 else none))) else (if p ≤ 2531 then (if p ≤ 2441 then (if p = 2441 then some 250000 else none) else (if p = 2531 then some 250000 else none)) else (if p ≤ 2543 then (if p = 2543 then some 250000 else none) else (if p = 2591 then some 250000 else none)))))) else (if p ≤ 3253 then (if p ≤ 2971 then (if p ≤ 2837 then (if p ≤ 2657 then (if p = 2657 then some 250000 else none) else (if p ≤ 2663 then (if p = 2663 then some 250000 else none) else (if p = 2837 then some 250000 else none))) else (if p ≤ 2861 then (if p = 2861 then some 250000 else none) else (if p ≤ 2903 then (if p = 2903 then some 250000 else none) else (if p = 2971 then some 250000 else none)))) else (if p ≤ 3137 then (if p ≤ 3061 then (if p = 3061 then some 326797 else none) else (if p ≤ 3083 then (if p = 3083 then some 250000 else none) else (if p = 3137 then some 250000 else none))) else (if p ≤ 3167 then (if p = 3167 then some 250000 else none) else (if p ≤ 3181 then (if p = 3181 then some 299134 else none) else (if p = 3253 then some 250000 else none))))) else (if p ≤ 3557 then (if p ≤ 3391 then (if p ≤ 3347 then (if p = 3347 then some 250000 else none) else (if p ≤ 3371 then (if p = 3371 then some 250000 else none) else (if p = 3391 then some 294985 else none))) else (if p ≤ 3407 then (if p = 3407 then some 250000 else none) else (if p ≤ 3547 then (if p = 3547 then some 250000 else none) else (if p = 3557 then some 250000 else none)))) else (if p ≤ 3803 then (if p ≤ 3697 then (if p = 3697 then some 270563 else none) else (if p ≤ 3797 then (if p = 3797 then some 250000 else none) else (if p = 3803 then some 250000 else none))) else (if p ≤ 3851 then (if p ≤ 3833 then (if p = 3833 then some 250000 else none) else (if p = 3851 then some 250000 else none)) else (if p ≤ 3881 then (if p = 3881 then some 250000 else none) else (if p = 3967 then some 252143 else none)))))))

def fees5 : List (ℕ × ℕ) :=
  [(47, 127025), (53, 1), (71, 4019), (127, 81260), (211, 1), (283, 1), (751, 13316), (991, 1), (1723, 1), (2251, 1), (2371, 1), (2971, 1), (3253, 1), (4111, 1), (4723, 1), (5107, 1), (5503, 1), (6007, 830), (6091, 1), (6121, 1), (6361, 154), (6781, 1), (7927, 1), (7933, 1)]

def deny5 : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 61, 67, 73, 83, 331, 661]

def scan (t : ℕ → Option ℕ) (fs : List (ℕ × ℕ)) (deny : List ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (if lo+k ≤ 8000 then numericCheck t fs deny (lo+k) else true) && scan t fs deny lo k

theorem scan_at {t fs deny lo count} (h : scan t fs deny lo count = true) :
    ∀ i < count, lo+i ≤ 8000 → localTest t fs deny (lo+i) := by
  induction count with
  | zero => omega
  | succ k ih =>
    simp only [scan,Bool.and_eq_true] at h
    intro i hi hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
    · exact ih h.2 i hl hb
    · exact numeric_sound hb (by simpa [hb] using h.1)

theorem from_scans {t fs deny} (h : ∀ b : Fin 33, scan t fs deny (b.val*250) 250 = true) :
    ∀ p ≤ 8000, localTest t fs deny p := by
  intro p hp
  have b : p/250 < 33 := by omega
  have div := Nat.div_add_mod' p 250
  simpa [div] using scan_at (h ⟨_,b⟩) (p%250) (by omega) (by dsimp; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_0 : scan table0 fees0 deny0 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_1 : scan table0 fees0 deny0 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_2 : scan table0 fees0 deny0 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_3 : scan table0 fees0 deny0 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_4 : scan table0 fees0 deny0 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_5 : scan table0 fees0 deny0 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_6 : scan table0 fees0 deny0 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_7 : scan table0 fees0 deny0 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_8 : scan table0 fees0 deny0 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_9 : scan table0 fees0 deny0 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_10 : scan table0 fees0 deny0 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_11 : scan table0 fees0 deny0 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_12 : scan table0 fees0 deny0 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_13 : scan table0 fees0 deny0 3250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_14 : scan table0 fees0 deny0 3500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_15 : scan table0 fees0 deny0 3750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_16 : scan table0 fees0 deny0 4000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_17 : scan table0 fees0 deny0 4250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_18 : scan table0 fees0 deny0 4500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_19 : scan table0 fees0 deny0 4750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_20 : scan table0 fees0 deny0 5000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_21 : scan table0 fees0 deny0 5250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_22 : scan table0 fees0 deny0 5500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_23 : scan table0 fees0 deny0 5750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_24 : scan table0 fees0 deny0 6000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_25 : scan table0 fees0 deny0 6250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_26 : scan table0 fees0 deny0 6500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_27 : scan table0 fees0 deny0 6750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_28 : scan table0 fees0 deny0 7000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_29 : scan table0 fees0 deny0 7250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_30 : scan table0 fees0 deny0 7500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_31 : scan table0 fees0 deny0 7750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked0_32 : scan table0 fees0 deny0 8000 250 = true := by decide +kernel

theorem local0 : ∀ p ≤ 8000, localTest table0 fees0 deny0 p := by
  apply from_scans
  intro b
  fin_cases b
  · exact checked0_0
  · exact checked0_1
  · exact checked0_2
  · exact checked0_3
  · exact checked0_4
  · exact checked0_5
  · exact checked0_6
  · exact checked0_7
  · exact checked0_8
  · exact checked0_9
  · exact checked0_10
  · exact checked0_11
  · exact checked0_12
  · exact checked0_13
  · exact checked0_14
  · exact checked0_15
  · exact checked0_16
  · exact checked0_17
  · exact checked0_18
  · exact checked0_19
  · exact checked0_20
  · exact checked0_21
  · exact checked0_22
  · exact checked0_23
  · exact checked0_24
  · exact checked0_25
  · exact checked0_26
  · exact checked0_27
  · exact checked0_28
  · exact checked0_29
  · exact checked0_30
  · exact checked0_31
  · exact checked0_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap0 : feeMass fees0 * value (weight table0) 1574397 * (8001/7997) ≤ 9/8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_0 : scan table1 fees1 deny1 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_1 : scan table1 fees1 deny1 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_2 : scan table1 fees1 deny1 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_3 : scan table1 fees1 deny1 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_4 : scan table1 fees1 deny1 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_5 : scan table1 fees1 deny1 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_6 : scan table1 fees1 deny1 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_7 : scan table1 fees1 deny1 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_8 : scan table1 fees1 deny1 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_9 : scan table1 fees1 deny1 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_10 : scan table1 fees1 deny1 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_11 : scan table1 fees1 deny1 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_12 : scan table1 fees1 deny1 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_13 : scan table1 fees1 deny1 3250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_14 : scan table1 fees1 deny1 3500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_15 : scan table1 fees1 deny1 3750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_16 : scan table1 fees1 deny1 4000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_17 : scan table1 fees1 deny1 4250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_18 : scan table1 fees1 deny1 4500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_19 : scan table1 fees1 deny1 4750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_20 : scan table1 fees1 deny1 5000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_21 : scan table1 fees1 deny1 5250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_22 : scan table1 fees1 deny1 5500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_23 : scan table1 fees1 deny1 5750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_24 : scan table1 fees1 deny1 6000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_25 : scan table1 fees1 deny1 6250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_26 : scan table1 fees1 deny1 6500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_27 : scan table1 fees1 deny1 6750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_28 : scan table1 fees1 deny1 7000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_29 : scan table1 fees1 deny1 7250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_30 : scan table1 fees1 deny1 7500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_31 : scan table1 fees1 deny1 7750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1_32 : scan table1 fees1 deny1 8000 250 = true := by decide +kernel

theorem local1 : ∀ p ≤ 8000, localTest table1 fees1 deny1 p := by
  apply from_scans
  intro b
  fin_cases b
  · exact checked1_0
  · exact checked1_1
  · exact checked1_2
  · exact checked1_3
  · exact checked1_4
  · exact checked1_5
  · exact checked1_6
  · exact checked1_7
  · exact checked1_8
  · exact checked1_9
  · exact checked1_10
  · exact checked1_11
  · exact checked1_12
  · exact checked1_13
  · exact checked1_14
  · exact checked1_15
  · exact checked1_16
  · exact checked1_17
  · exact checked1_18
  · exact checked1_19
  · exact checked1_20
  · exact checked1_21
  · exact checked1_22
  · exact checked1_23
  · exact checked1_24
  · exact checked1_25
  · exact checked1_26
  · exact checked1_27
  · exact checked1_28
  · exact checked1_29
  · exact checked1_30
  · exact checked1_31
  · exact checked1_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap1 : feeMass fees1 * value (weight table1) 3065931 * (8001/7997) ≤ 137/125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_0 : scan table2 fees2 deny2 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_1 : scan table2 fees2 deny2 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_2 : scan table2 fees2 deny2 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_3 : scan table2 fees2 deny2 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_4 : scan table2 fees2 deny2 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_5 : scan table2 fees2 deny2 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_6 : scan table2 fees2 deny2 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_7 : scan table2 fees2 deny2 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_8 : scan table2 fees2 deny2 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_9 : scan table2 fees2 deny2 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_10 : scan table2 fees2 deny2 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_11 : scan table2 fees2 deny2 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_12 : scan table2 fees2 deny2 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_13 : scan table2 fees2 deny2 3250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_14 : scan table2 fees2 deny2 3500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_15 : scan table2 fees2 deny2 3750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_16 : scan table2 fees2 deny2 4000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_17 : scan table2 fees2 deny2 4250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_18 : scan table2 fees2 deny2 4500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_19 : scan table2 fees2 deny2 4750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_20 : scan table2 fees2 deny2 5000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_21 : scan table2 fees2 deny2 5250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_22 : scan table2 fees2 deny2 5500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_23 : scan table2 fees2 deny2 5750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_24 : scan table2 fees2 deny2 6000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_25 : scan table2 fees2 deny2 6250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_26 : scan table2 fees2 deny2 6500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_27 : scan table2 fees2 deny2 6750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_28 : scan table2 fees2 deny2 7000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_29 : scan table2 fees2 deny2 7250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_30 : scan table2 fees2 deny2 7500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_31 : scan table2 fees2 deny2 7750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2_32 : scan table2 fees2 deny2 8000 250 = true := by decide +kernel

theorem local2 : ∀ p ≤ 8000, localTest table2 fees2 deny2 p := by
  apply from_scans
  intro b
  fin_cases b
  · exact checked2_0
  · exact checked2_1
  · exact checked2_2
  · exact checked2_3
  · exact checked2_4
  · exact checked2_5
  · exact checked2_6
  · exact checked2_7
  · exact checked2_8
  · exact checked2_9
  · exact checked2_10
  · exact checked2_11
  · exact checked2_12
  · exact checked2_13
  · exact checked2_14
  · exact checked2_15
  · exact checked2_16
  · exact checked2_17
  · exact checked2_18
  · exact checked2_19
  · exact checked2_20
  · exact checked2_21
  · exact checked2_22
  · exact checked2_23
  · exact checked2_24
  · exact checked2_25
  · exact checked2_26
  · exact checked2_27
  · exact checked2_28
  · exact checked2_29
  · exact checked2_30
  · exact checked2_31
  · exact checked2_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap2 : feeMass fees2 * value (weight table2) 3065931 * (8001/7997) ≤ 137/125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_0 : scan table3 fees3 deny3 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_1 : scan table3 fees3 deny3 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_2 : scan table3 fees3 deny3 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_3 : scan table3 fees3 deny3 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_4 : scan table3 fees3 deny3 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_5 : scan table3 fees3 deny3 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_6 : scan table3 fees3 deny3 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_7 : scan table3 fees3 deny3 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_8 : scan table3 fees3 deny3 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_9 : scan table3 fees3 deny3 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_10 : scan table3 fees3 deny3 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_11 : scan table3 fees3 deny3 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_12 : scan table3 fees3 deny3 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_13 : scan table3 fees3 deny3 3250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_14 : scan table3 fees3 deny3 3500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_15 : scan table3 fees3 deny3 3750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_16 : scan table3 fees3 deny3 4000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_17 : scan table3 fees3 deny3 4250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_18 : scan table3 fees3 deny3 4500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_19 : scan table3 fees3 deny3 4750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_20 : scan table3 fees3 deny3 5000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_21 : scan table3 fees3 deny3 5250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_22 : scan table3 fees3 deny3 5500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_23 : scan table3 fees3 deny3 5750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_24 : scan table3 fees3 deny3 6000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_25 : scan table3 fees3 deny3 6250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_26 : scan table3 fees3 deny3 6500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_27 : scan table3 fees3 deny3 6750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_28 : scan table3 fees3 deny3 7000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_29 : scan table3 fees3 deny3 7250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_30 : scan table3 fees3 deny3 7500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_31 : scan table3 fees3 deny3 7750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked3_32 : scan table3 fees3 deny3 8000 250 = true := by decide +kernel

theorem local3 : ∀ p ≤ 8000, localTest table3 fees3 deny3 p := by
  apply from_scans
  intro b
  fin_cases b
  · exact checked3_0
  · exact checked3_1
  · exact checked3_2
  · exact checked3_3
  · exact checked3_4
  · exact checked3_5
  · exact checked3_6
  · exact checked3_7
  · exact checked3_8
  · exact checked3_9
  · exact checked3_10
  · exact checked3_11
  · exact checked3_12
  · exact checked3_13
  · exact checked3_14
  · exact checked3_15
  · exact checked3_16
  · exact checked3_17
  · exact checked3_18
  · exact checked3_19
  · exact checked3_20
  · exact checked3_21
  · exact checked3_22
  · exact checked3_23
  · exact checked3_24
  · exact checked3_25
  · exact checked3_26
  · exact checked3_27
  · exact checked3_28
  · exact checked3_29
  · exact checked3_30
  · exact checked3_31
  · exact checked3_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap3 : feeMass fees3 * value (weight table3) 3065931 * (8001/7997) ≤ 137/125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_0 : scan table4 fees4 deny4 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_1 : scan table4 fees4 deny4 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_2 : scan table4 fees4 deny4 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_3 : scan table4 fees4 deny4 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_4 : scan table4 fees4 deny4 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_5 : scan table4 fees4 deny4 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_6 : scan table4 fees4 deny4 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_7 : scan table4 fees4 deny4 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_8 : scan table4 fees4 deny4 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_9 : scan table4 fees4 deny4 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_10 : scan table4 fees4 deny4 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_11 : scan table4 fees4 deny4 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_12 : scan table4 fees4 deny4 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_13 : scan table4 fees4 deny4 3250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_14 : scan table4 fees4 deny4 3500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_15 : scan table4 fees4 deny4 3750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_16 : scan table4 fees4 deny4 4000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_17 : scan table4 fees4 deny4 4250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_18 : scan table4 fees4 deny4 4500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_19 : scan table4 fees4 deny4 4750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_20 : scan table4 fees4 deny4 5000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_21 : scan table4 fees4 deny4 5250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_22 : scan table4 fees4 deny4 5500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_23 : scan table4 fees4 deny4 5750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_24 : scan table4 fees4 deny4 6000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_25 : scan table4 fees4 deny4 6250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_26 : scan table4 fees4 deny4 6500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_27 : scan table4 fees4 deny4 6750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_28 : scan table4 fees4 deny4 7000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_29 : scan table4 fees4 deny4 7250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_30 : scan table4 fees4 deny4 7500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_31 : scan table4 fees4 deny4 7750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked4_32 : scan table4 fees4 deny4 8000 250 = true := by decide +kernel

theorem local4 : ∀ p ≤ 8000, localTest table4 fees4 deny4 p := by
  apply from_scans
  intro b
  fin_cases b
  · exact checked4_0
  · exact checked4_1
  · exact checked4_2
  · exact checked4_3
  · exact checked4_4
  · exact checked4_5
  · exact checked4_6
  · exact checked4_7
  · exact checked4_8
  · exact checked4_9
  · exact checked4_10
  · exact checked4_11
  · exact checked4_12
  · exact checked4_13
  · exact checked4_14
  · exact checked4_15
  · exact checked4_16
  · exact checked4_17
  · exact checked4_18
  · exact checked4_19
  · exact checked4_20
  · exact checked4_21
  · exact checked4_22
  · exact checked4_23
  · exact checked4_24
  · exact checked4_25
  · exact checked4_26
  · exact checked4_27
  · exact checked4_28
  · exact checked4_29
  · exact checked4_30
  · exact checked4_31
  · exact checked4_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap4 : feeMass fees4 * value (weight table4) 3065931 * (8001/7997) ≤ 137/125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_0 : scan table5 fees5 deny5 0 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_1 : scan table5 fees5 deny5 250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_2 : scan table5 fees5 deny5 500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_3 : scan table5 fees5 deny5 750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_4 : scan table5 fees5 deny5 1000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_5 : scan table5 fees5 deny5 1250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_6 : scan table5 fees5 deny5 1500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_7 : scan table5 fees5 deny5 1750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_8 : scan table5 fees5 deny5 2000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_9 : scan table5 fees5 deny5 2250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_10 : scan table5 fees5 deny5 2500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_11 : scan table5 fees5 deny5 2750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_12 : scan table5 fees5 deny5 3000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_13 : scan table5 fees5 deny5 3250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_14 : scan table5 fees5 deny5 3500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_15 : scan table5 fees5 deny5 3750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_16 : scan table5 fees5 deny5 4000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_17 : scan table5 fees5 deny5 4250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_18 : scan table5 fees5 deny5 4500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_19 : scan table5 fees5 deny5 4750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_20 : scan table5 fees5 deny5 5000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_21 : scan table5 fees5 deny5 5250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_22 : scan table5 fees5 deny5 5500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_23 : scan table5 fees5 deny5 5750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_24 : scan table5 fees5 deny5 6000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_25 : scan table5 fees5 deny5 6250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_26 : scan table5 fees5 deny5 6500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_27 : scan table5 fees5 deny5 6750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_28 : scan table5 fees5 deny5 7000 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_29 : scan table5 fees5 deny5 7250 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_30 : scan table5 fees5 deny5 7500 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_31 : scan table5 fees5 deny5 7750 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5_32 : scan table5 fees5 deny5 8000 250 = true := by decide +kernel

theorem local5 : ∀ p ≤ 8000, localTest table5 fees5 deny5 p := by
  apply from_scans
  intro b
  fin_cases b
  · exact checked5_0
  · exact checked5_1
  · exact checked5_2
  · exact checked5_3
  · exact checked5_4
  · exact checked5_5
  · exact checked5_6
  · exact checked5_7
  · exact checked5_8
  · exact checked5_9
  · exact checked5_10
  · exact checked5_11
  · exact checked5_12
  · exact checked5_13
  · exact checked5_14
  · exact checked5_15
  · exact checked5_16
  · exact checked5_17
  · exact checked5_18
  · exact checked5_19
  · exact checked5_20
  · exact checked5_21
  · exact checked5_22
  · exact checked5_23
  · exact checked5_24
  · exact checked5_25
  · exact checked5_26
  · exact checked5_27
  · exact checked5_28
  · exact checked5_29
  · exact checked5_30
  · exact checked5_31
  · exact checked5_32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap5 : feeMass fees5 * value (weight table5) 3065931 * (8001/7997) ≤ 137/125 := by decide +kernel

theorem excludes {T : Finset ℕ} {C b : ℕ} {cap : ℚ} (hC : 0 < C)
    {t : ℕ → Option ℕ} {fs : List (ℕ × ℕ)} {d : List ℕ}
    (good : ∀ p ≤ 8000, localTest t fs d p)
    (bound : feeMass fs * value (weight t) C * (8001/7997) ≤ cap)
    (dvs : (∏ p ∈ T,(p+1)) ∣ 2^b*C*(∏ p∈T,p))
    (low : cap < ∏ p∈T, (((p:ℚ)+1)/p))
    (ok : ∀ p ∈ T, p.Prime ∧ p≠2 ∧ p ∉ d) : False :=
  (not_lt_of_ge ((abundance_bound hC t fs d good ok dvs).trans bound)) low

end SupportCertificate
open SupportCertificate

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1.H1 := by

  classical
  intro a R ha hodd hp hm h23 E
  have pr : ∀ p∈R, p.Prime := fun p h => (hp p h).1
  have different {p q : ℕ} (h : p∈R) (hh : q∉R) : p≠q := by rintro rfl; exact hh h
  by_cases h37 : 37 ∈ R
  · let M : Finset ℕ := {5,11,19,31,37}
    have inc : M ⊆ R := by
      intro p h
      rcases (show p∈({5,11,19,31}:Finset ℕ) ∨ p=37 by simpa [M, or_assoc] using h) with h|rfl
      · exact hm h
      · exact h37
    obtain ⟨hd,hl⟩ := split_support ha hodd inc pr E 1751040 1198615 3065931 2565 2048 (137/125)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    refine ⟨h37,?_⟩
    by_contra bad
    have alternatives : (43∉R ∧ 47∉R) ∨ (43∉R ∧ 61∉R) ∨ (43∉R ∧ 73∉R) ∨
        (47∉R ∧ 61∉R) ∨ (61∉R ∧ 73∉R) := by tauto
    rcases alternatives with pair | pair | pair | pair | pair
    · apply excludes (by decide) local1 cap1 hd hl
      intro p h
      obtain ⟨hr,hm'⟩ := Finset.mem_sdiff.mp h
      obtain ⟨prime,off⟩ := hp p hr
      have h2 : p ≠ 2 := fun he => off (by simp [he])
      refine ⟨prime,h2,?_⟩
      have h23' := different hr h23
      have hx := different hr pair.1
      have hy := different hr pair.2
      clear * - hm' off h23' hx hy
      simp only [M, Finset.mem_insert,Finset.mem_singleton,not_or] at hm' off
      simp only [deny1,List.mem_cons,List.not_mem_nil,or_false,not_or]
      tauto
    · apply excludes (by decide) local2 cap2 hd hl
      intro p h
      obtain ⟨hr,hm'⟩ := Finset.mem_sdiff.mp h
      obtain ⟨prime,off⟩ := hp p hr
      have h2 : p ≠ 2 := fun he => off (by simp [he])
      refine ⟨prime,h2,?_⟩
      have h23' := different hr h23
      have hx := different hr pair.1
      have hy := different hr pair.2
      clear * - hm' off h23' hx hy
      simp only [M, Finset.mem_insert,Finset.mem_singleton,not_or] at hm' off
      simp only [deny2,List.mem_cons,List.not_mem_nil,or_false,not_or]
      tauto
    · apply excludes (by decide) local3 cap3 hd hl
      intro p h
      obtain ⟨hr,hm'⟩ := Finset.mem_sdiff.mp h
      obtain ⟨prime,off⟩ := hp p hr
      have h2 : p ≠ 2 := fun he => off (by simp [he])
      refine ⟨prime,h2,?_⟩
      have h23' := different hr h23
      have hx := different hr pair.1
      have hy := different hr pair.2
      clear * - hm' off h23' hx hy
      simp only [M, Finset.mem_insert,Finset.mem_singleton,not_or] at hm' off
      simp only [deny3,List.mem_cons,List.not_mem_nil,or_false,not_or]
      tauto
    · apply excludes (by decide) local4 cap4 hd hl
      intro p h
      obtain ⟨hr,hm'⟩ := Finset.mem_sdiff.mp h
      obtain ⟨prime,off⟩ := hp p hr
      have h2 : p ≠ 2 := fun he => off (by simp [he])
      refine ⟨prime,h2,?_⟩
      have h23' := different hr h23
      have hx := different hr pair.1
      have hy := different hr pair.2
      clear * - hm' off h23' hx hy
      simp only [M, Finset.mem_insert,Finset.mem_singleton,not_or] at hm' off
      simp only [deny4,List.mem_cons,List.not_mem_nil,or_false,not_or]
      tauto
    · apply excludes (by decide) local5 cap5 hd hl
      intro p h
      obtain ⟨hr,hm'⟩ := Finset.mem_sdiff.mp h
      obtain ⟨prime,off⟩ := hp p hr
      have h2 : p ≠ 2 := fun he => off (by simp [he])
      refine ⟨prime,h2,?_⟩
      have h23' := different hr h23
      have hx := different hr pair.1
      have hy := different hr pair.2
      clear * - hm' off h23' hx hy
      simp only [M, Finset.mem_insert,Finset.mem_singleton,not_or] at hm' off
      simp only [deny5,List.mem_cons,List.not_mem_nil,or_false,not_or]
      tauto
  · exfalso
    let M : Finset ℕ := {5,11,19,31}
    obtain ⟨hd,hl⟩ := split_support ha hodd hm pr E 46080 32395 1574397 135 1024 (9/8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    apply excludes (by decide) local0 cap0 hd hl
    intro p h
    obtain ⟨hr,hm'⟩ := Finset.mem_sdiff.mp h
    obtain ⟨prime,off⟩ := hp p hr
    have h2 : p ≠ 2 := fun he => off (by simp [he])
    refine ⟨prime,h2,?_⟩
    have h23' := different hr h23
    have h37' := different hr h37
    clear * - hm' off h23' h37'
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm' off
    simp only [deny0,List.mem_cons,List.not_mem_nil,or_false,not_or]
    tauto
