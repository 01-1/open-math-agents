import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1

/-! The exponent-eleven case of Erdős #1052 with 37 present and first residual primes 23 and 47.

RGerhardt-Pressmind's reduction #50486 gives the exact residual equation. The finite
successor search here extends the 37-present census, credited under #43647. The
individual path and Mersenne bounds follow the earlier work of studer and MatriX-,
including #42675. The normalizations use #35627 and #41536 and the source rules by
adammcarter and Dugongue. All numerical exclusions are ordinary kernel deductions.
-/

namespace Core243Event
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
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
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

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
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
    exact False.elim (Core243Event.divisorReject_sound h hq)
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

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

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
  norm_num
  ring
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

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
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
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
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
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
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
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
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
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

def table : Cache := (.node 2325613 312138493067262 [4762855423] (.node 138811 9315448520702 [284284927,18194235391] (.node 17249 2315121590270 [] (.node 1641 220251291646 [6563,13127,52511,105023,3360767,13443071,26886143,430178303,6882852863] (.node 381 3272765079550 [761,1523,48767,195071,780287,49938431,799014911,51136954367] (.node 127 17873661021126654 [4261412863] (.node 37 40681930227710 [73] (.node 3 52776558133246 [5,11,23,47,191,383,6143,786431,51539607551,824633720831,26388279066623] (.node 1 73786976294838206462 [1,3,7,31,127,8191,131071,524287,2147483647,2305843009213693951] .nil .nil) (.node 23 50577534877694 [367,1471,94207] .nil .nil)) (.node 71 9758165696510 [283,1163263] (.node 47 26458647810801662 [751,770047] .nil .nil) (.node 73 321057395310590 [9343,149503,38273023] .nil .nil))) (.node 219 7524782702590 [28031] (.node 141 38757784879102 [281,563,18047,144383,288767,1155071] (.node 137 4707284156414 [547,35913727] .nil .nil) (.node 191 13440430137933822 [] .nil .nil)) (.node 283 2430951489534 [579583] (.node 281 308962767405054 [1123,77240691851263] .nil .nil) (.node 367 12912664556601342 [733,11743,12314476543] .nil .nil)))) (.node 821 881542037502 [52543,840703,3443523583] (.node 573 19688130084862 [4583,36671,9388031,2461016260607] (.node 547 1202865720786942 [1093] (.node 383 862439328641449982 [1531,98047,1568767,25100287,105278238359551,26951229020045311] .nil .nil) (.node 563 2418066587646 [2251,9007,9224191,36896767,147587071,590348287] .nil .nil)) (.node 751 1651466464919550 [6007,6152191,1574961151,1612760219647,412866616229887] (.node 733 6447536185278462 [384303103] .nil .nil) (.node 761 13387653579800574 [3191865343,817117528063,209182087184383] .nil .nil))) (.node 1149 38554042366 [2297,36767,9638510591] (.node 1101 4728758992894 [8807,36077567] (.node 1093 150220776144894 [2347199627263] .nil .nil) (.node 1123 38585986187262 [143743,588775423] .nil .nil)) (.node 1523 6541235191806 [6091,24952831,25551699967] (.node 1471 12635793784830 [12050431] .nil .nil) (.node 1531 51371835390 [3061,48991,195967,3135487,3210739711] .nil .nil))))) (.node 6143 1688574982356990 [24571,1572607,25161727,100646911] (.node 4393 2358473916414 [8996863] (.node 3061 26924840740978686 [6121,26293789786111] (.node 2251 2416992845822 [72031] (.node 1679 14084472830 [26863,429823,1760559103] .nil .nil) (.node 2253 1209570164734 [9011,288383,9228287,590610431,2362441727] .nil .nil)) (.node 3371 7239167377406 [3619583688703] (.node 3279 220049965054 [419711,1678847,26861567,110024982527] .nil .nil) (.node 3431 58944131170302 [13723] .nil .nil))) (.node 5969 102546639159294 [1602291236863] (.node 4583 153779961854 [73327,293311,18771967,4805623807] (.node 4397 590155350014 [70351,18442354687] .nil .nil) (.node 4603 632631502831614 [] .nil .nil)) (.node 6091 6540161449982 [194911,12474367,3193438207,51095011327,3270080724991] (.node 6007 825595793506302 [49209343,3224983568383] .nil .nil) (.node 6121 3365055336808446 [12241,783487,12535807,3209166847,52578989637631,210315958550527,841263834202111] .nil .nil)))) (.node 10001 167788937214 [163856383,2621702143] (.node 8977 9870315882545150 [] (.node 8191 18012199486226430 [16381,262111,1048447,1125762467889151] (.node 6439 108028493822 [51511,206047,824191,13187071,13503561727] .nil .nil) (.node 8807 2364111060990 [35227,9018367] .nil .nil)) (.node 9271 159274567204862 [18541,74167,303792127,19909320900607] (.node 9007 79226409851027454 [18013,73785343,302224769023] .nil .nil) (.node 9343 82181897106489342 [306151423] .nil .nil))) (.node 13723 29469918101502 [] (.node 11743 100871601913854 [98507423743] (.node 10293 2763006148606 [658751,2635007] .nil .nil) (.node 12241 420597557362686 [24481,97927,391711,1566847,100278271,1604452351,6417809407] .nil .nil)) (.node 16381 4502774993649662 [33548287] (.node 13943 29942364504062 [223087,892351,57110527,3655073791] .nil .nil) .nil))))) (.node 48991 821932589054 [25083391,102741573631] (.node 26931 3614617632766 [53861,215447,1723583,7059800063,903654408191] (.node 18363 9858560557054 [2350463,75214847,9627500543] (.node 17907 4806873710590 [146694143] (.node 17399 1167627124734 [] (.node 17273 144896425982 [4528013311] .nil .nil) (.node 17503 2349212893182 [35846143] .nil .nil)) (.node 18013 2417663934462 [144103] (.node 18001 2416053321726 [576031,37750833151] .nil .nil) (.node 18047 1211113668606 [288751,18480127,1182728191,75694604287] .nil .nil))) (.node 24571 6595727589374 [49141,786271,206116487167] (.node 24257 104183021699070 [388111,99356671] (.node 18541 4977061789694 [2373247,9492991,151887871,607551487,2430205951,155533180927,2488530894847] .nil .nil) (.node 24481 420580377493502 [12534271,200548351,802193407] .nil .nil)) (.node 25709 1725301784574 [6581503,105304063] (.node 24573 52770115682302 [196583,1610416127,412266528767] .nil .nil) (.node 26791 115066468827134 [14046199807] .nil .nil)))) (.node 36723 19715510501374 [146891,37604351,38506856447] (.node 28031 470282141694 [1793983,28703743,459259903] (.node 27959 469074182142 [7157503] (.node 27813 3732997668862 [911376383] .nil .nil) (.node 28029 470248587262 [896927,3587711] .nil .nil)) (.node 35687 149682126846 [570991] (.node 35229 147761135614 [70457,563663,1154383871,4617535487,18470141951] .nil .nil) (.node 36671 19687593213950 [146683,600817663,153809321983] .nil .nil))) (.node 41829 43860885502 [1370652671] (.node 39931 1339862024190 [79861,1277791] (.node 37591 315336163326 [75181,4811647,307945471] .nil .nil) (.node 41169 172675301374 [658703,21078527,168628223,86337650687] .nil .nil)) (.node 48641 1632121126910 [] (.node 46609 6405892182376446 [372871,381820927] .nil .nil) (.node 48767 409087246334 [3121087] .nil .nil))))) (.node 73153 613651841022 [] (.node 55623 58324942846 [7119743] (.node 52543 1763050520574 [] (.node 49143 12882542590 [393143] (.node 49141 105529493946366 [1572511,6290047,25764036607,412224585727,1648898342911] .nil .nil) (.node 51747 108521324542 [3311807,26494463,3391291391,13565165567] .nil .nil)) (.node 53671 7203599679486 [429367] (.node 53509 56108253182 [1712287,6849151,7013531647] .nil .nil) (.node 54823 229944328190 [] .nil .nil))) (.node 71581 600464949246 [2290591,9162367,146597887] (.node 70097 75266080636926 [17944831,71779327,1148469247] (.node 69469 4661985673214 [138937,2223007] .nil .nil) (.node 70351 2360587845630 [9004927,36884185087] .nil .nil)) (.node 72031 77342697324542 [144061] (.node 71881 2411926126590 [36803071] .nil .nil) (.node 72771 305223696382 [582167,4657343,37258751,596140031,38152962047] .nil .nil)))) (.node 97927 6571769724926 [50138623,205367803903] (.node 82051 44050795200510 [656407] (.node 74167 159272419721214 [607576063,155539472383] (.node 73327 20155972282482686 [] .nil .nil) (.node 80373 21069299710 [5143871,20575487,1316831231] .nil .nil)) (.node 94207 809231968108542 [] (.node 93091 99955700137982 [744727,190650367] .nil .nil) (.node 95377 200020066302 [190753] .nil .nil))) (.node 107383 1801587785726 [] (.node 103127 216272994302 [1650031] (.node 98047 105277164617726 [] .nil .nil) (.node 105023 440498388990 [] .nil .nil)) (.node 131071 2251782633816062 [4194271,67108351,68718952447,1099503239167] (.node 111179 233159262206 [] .nil .nil) .nil)))))) (.node 658703 1381400313854 [10539247,168627967,2698047487,172675039231] (.node 294141 19739468365822 [9412511,602400767,2409603071,2467433545727] (.node 195967 3287780687870 [] (.node 144061 77342160453630 [] (.node 140561 589555564542 [] (.node 139827 36654809086 [143182847,572731391] (.node 138937 582744014846 [4445983] .nil .nil) (.node 140003 150327076585470 [2293809151,36700946431,9395442286591] .nil .nil)) (.node 143743 2411607359486 [1149943] (.node 143441 4813081280510 [573763] .nil .nil) (.node 143867 4827375468542 [36829951,589279231] .nil .nil))) (.node 149503 82190143443697662 [1254122061823] (.node 144383 2480481052393470 [577531,36962047,147848191,605586194431] (.node 144103 4835294314494 [18445183,295122943] .nil .nil) (.node 145351 9754340491262 [290701,1162807,74419711,297678847,304823140351] .nil .nil)) (.node 194911 1635031973886 [24948607] (.node 190753 51204868538366 [1600152141823] .nil .nil) (.node 195071 52363972837374 [12484543,818187075583] .nil .nil)))) (.node 275617 2312042971134 [551233,36125671423,578010742783] (.node 210291 110253047806 [13458623] (.node 208651 109393215486 [106829311,6837075967] (.node 205973 1727826755582 [13182271,53994586111,215978344447,863913377791] .nil .nil) (.node 209501 7029687058430 [838003,214529023,54919430143,878710882303] .nil .nil)) (.node 223453 117153726462 [28601983] (.node 223087 3742778785790 [114220543,29240459263] .nil .nil) (.node 262111 2251516345843710 [524221,549686607871,562879086460927] .nil .nil))) (.node 288383 9676527763454 [1153531,302391492607,4838263881727] (.node 287633 2412840484862 [1150531,73634047,301605060607] (.node 280961 4713743384574 [17981503,287704063] .nil .nil) (.node 287687 9653173878782 [] .nil .nil)) (.node 288767 9689412665342 [1182789631,1211176583167] (.node 288751 19377751588862 [] .nil .nil) (.node 293311 615117750270 [150175231] .nil .nil))))) (.node 524287 18014364149743614 [1048573,16777183,281474439839743] (.node 393143 13191690059774 [] (.node 384977 103341476544510 [98554111,1576865791,25229852671,6458842284031] (.node 372871 25022949228542 [745741] (.node 319441 685994324000766 [10222111,163553791] .nil .nil) (.node 376763 3160517115902 [1543221247] .nil .nil)) (.node 388747 6678622605672446 [] (.node 388111 208365506527230 [776221,3104887,198712831,794851327,12717621247] .nil .nil) (.node 391711 105149120905214 [783421,802224127,51342344191,52574560452607] .nil .nil))) (.node 439121 1841806966782 [1756483,115112935423] (.node 428117 7182611382270 [1712467,27399487,109597951,112228302847] (.node 393213 206156857342 [402650111,103078428671] .nil .nil) (.node 435737 7310453768190 [1742947,6971791,1827613442047] .nil .nil)) (.node 448509 15049464741886 [114818303,229636607,3762366185471] (.node 446833 468538359806 [14641823743] .nil .nil) (.node 524221 4503024101752830 [274842779647,70359751589887] .nil .nil)))) (.node 576031 4832098254846 [73731967,4718845951,75501535231,302006140927] (.node 558941 586092118014 [35772223] (.node 551233 295940963434494 [] (.node 550483 4509556734 [] .nil .nil) (.node 551921 9259697831934 [] .nil .nil)) (.node 573763 38504583135230 [73441663] (.node 571511 1227310527152126 [585227263,149818179583] .nil .nil) (.node 575327 154438165594110 [147283711,603274084351] .nil .nil))) (.node 597943 80254550933502 [] (.node 579583 2430947295230 [4636663,1186985983] (.node 577531 1211170291710 [1155061] .nil .nil) (.node 584651 613051006974 [2338603] .nil .nil)) (.node 656407 1376585252862 [1312813,336080383,5377286143] (.node 655321 5497230983166 [335524351,21473558527] .nil .nil) .nil))))) (.node 1186561 637030086213630 [9720307711,155524923391,9953595097087,39814380388351] (.node 892351 14971165474814 [114220927] (.node 780161 409029050366 [3120643,49930303] (.node 769907 103335168311294 [3079627,197096191,3153539071,12614156287,50456625151,807306002431] (.node 745741 800733301571582 [23863711,1527277567,1563932229631,25022915674111,400366650785791] (.node 744727 6247222870014 [381300223,97612857343] .nil .nil) (.node 762889 204786456592382 [24412447,97649791,6249586687,6399576768511] .nil .nil)) (.node 776221 416730476183550 [99356287,397425151,104182619045887] (.node 770047 413415835172862 [100931600383,1614905606143] .nil .nil) (.node 777367 13042054070270 [1554733,398011903] .nil .nil))) (.node 786271 432257053541531646 [1610283007,103058112511,26382876803071] (.node 783421 26287246671870 [6267367,410738229247] (.node 780287 13091043540990 [199753471,204547555327] .nil .nil) (.node 783487 105157845057534 [] .nil .nil)) (.node 838003 878709833726 [1716230143] (.node 786431 1688847712780286 [] .nil .nil) (.node 857239 3595520966654 [1714477,438906367,112360030207] .nil .nil)))) (.node 1149943 1205802631166 [9199543,37681332223] (.node 1048573 72057387879497726 [2147477503,8796067856383] (.node 1040257 2181577048062 [136348565503] (.node 893593 937000173566 [] .nil .nil) (.node 1048447 2251522788294654 [2096893,8588877823,137422045183] .nil .nil)) (.node 1123387 9649820851503102 [35948383,9202786303,603113803218943] (.node 1122167 1176677384190 [4488667,287274751,294169346047] .nil .nil) (.node 1140079 1195459477502 [] .nil .nil))) (.node 1164333 1220891639806 [18629327] (.node 1155071 9689437831166 [4620283] (.node 1155061 605584621566 [147847807] .nil .nil) (.node 1162807 9754332102654 [2325613,2438583025663] .nil .nil)) (.node 1173313 1259835240742910 [150184063] (.node 1169111 4903606943742 [1197169663] .nil .nil) .nil)))) (.node 1712467 1795651796990 [3424933] (.node 1564481 13123817832446 [6561908916223] (.node 1312813 11012673634302 [2688641023] (.node 1259177 165042847742 [20146831] (.node 1195813 1253900812286 [153064063] .nil .nil) (.node 1277791 2679721951230 [] .nil .nil)) (.node 1554607 50941362174 [3109213] (.node 1491361 100083542523902 [763576831,195475668991] .nil .nil) (.node 1554733 6521022840830 [199005823] .nil .nil))) (.node 1572607 422143477153790 [12882796543] (.node 1568767 6737802960044030 [50200543,205621428223] (.node 1566847 26287330557950 [] .nil .nil) (.node 1572511 1728994129305665534 [50320351,201281407,216124266163208191] .nil .nil)) (.node 1650031 865091452926 [3300061,54068215807] (.node 1572861 52776457469950 [3145721,805304831,3221219327,824632147967] .nil .nil) (.node 1712287 897731526654 [3424573] .nil .nil)))) (.node 2096893 1125760857276414 [] (.node 1756483 115112869886 [] (.node 1742821 114217517054 [3485641,892324351] (.node 1714477 3595518869502 [] .nil .nil) (.node 1742947 114225774590 [] .nil .nil)) (.node 1784513 7664424974286846 [467799375871,29939160055807] (.node 1770761 58024296446 [] .nil .nil) (.node 2080387 69806204125182 [66572383,17042530303] .nil .nil))) (.node 2244197 1176605556734 [8976787,143628607,36768923647] (.node 2223007 149183474434046 [] (.node 2190623 143564668926 [35891167231] .nil .nil) (.node 2242913 9407458967550 [] .nil .nil)) (.node 2310141 151397400574 [4620281,73924511] (.node 2246407 2355528466430 [] .nil .nil) .nil))))))) (.node 50331549 1649264197630 [100663097] (.node 12007273 50362153172990 [] (.node 5119963 687189801304062 [] (.node 3402457 55745855486 [] (.node 3079627 25833783689214 [] (.node 2373247 318531820322814 [4746493] (.node 2338603 313881981353982 [] (.node 2338031 19612825550846 [] .nil .nil) (.node 2350463 9858556362750 [37607407,2464639090687] .nil .nil)) (.node 2625383 11011654418430 [10501531,42006127,672098047,43014275071,172057100287,2752913604607] (.node 2621093 10993660854270 [167749951,670999807,2683999231] .nil .nil) (.node 3006097 6455544151801854 [96195103,100867877371903] .nil .nil))) (.node 3145341 3298129084414 [6290681,402603647,824532271103] (.node 3109213 26081969045502 [] (.node 3104887 1666923515346942 [6209773] .nil .nil) (.node 3128771 1640377090046 [] .nil .nil)) (.node 3145721 844423051083774 [201326143] (.node 3145719 13194101784574 [6291437,6442432511,25769730047] .nil .nil) (.node 3294559 3454595497982 [6589117,1727297748991] .nil .nil)))) (.node 4608209 154625835532286 [1179701503,18875224063] (.node 3541331 464169336830 [] (.node 3428881 3595442323454 [449430290431] (.node 3424573 56108204030 [438345343] .nil .nil) (.node 3438569 57689614843902 [880273663] .nil .nil)) (.node 4480477 1174530162686 [] (.node 4194271 576456216817958910 [33554167,137437872127] .nil .nil) (.node 4492447 2355336052734 [] .nil .nil))) (.node 4746493 1274127012855806 [607551103] (.node 4636663 151934173182 [593492863] (.node 4620281 1211178942462 [] .nil .nil) (.node 4675871 2451503054846 [] .nil .nil)) (.node 5036341 5280986300414 [10072681,40290727,165030821887] (.node 4811647 80726041034750 [] .nil .nil) (.node 5117081 335353020414 [] .nil .nil))))) (.node 6849151 7181855358974 [] (.node 6267367 105148969910270 [200555743] (.node 6152191 3302932392968190 [49217527,196870111,12599687167,806379978751,51608318640127,825733098242047] (.node 6004003 3147826724862 [] (.node 5258263 1378422095870 [] .nil .nil) (.node 6011827 12607715016702 [] .nil .nil)) (.node 6209773 208365405863934 [203481841663] (.node 6160337 1614895382526 [1577046271] .nil .nil) (.node 6240907 104705044774910 [818008162303] .nil .nil))) (.node 6290681 3298128560126 [] (.node 6290047 52764738584574 [12580093] (.node 6273923 421035845353470 [100382767,25697988607,26314740334591] .nil .nil) (.node 6290679 6596255023102 [12581357,3220827647,12883310591] .nil .nil)) (.node 6565651 3442292031486 [] (.node 6291437 105552797499390 [402651967,6442431487,1649262460927] .nil .nil) (.node 6848419 229794809643006 [219149407] .nil .nil)))) (.node 9199543 19292840001534 [] (.node 8902319 74678064381950 [583422377983,9334758047743] (.node 7148671 58561912830 [57189367] (.node 7026641 117887473811454 [] .nil .nil) (.node 7157431 469069398014 [916151167] .nil .nil)) (.node 8960407 4697833865214 [] (.node 8952763 2346913103870 [] .nil .nil) (.node 9004927 18884700667902 [] .nil .nil))) (.node 10072681 21123943104510 [20145361,1289303167,330061611007] (.node 9492991 79632980246526 [311066329087] (.node 9388031 19688127987710 [] .nil .nil) (.node 9568183 627060441086 [] .nil .nil)) (.node 10516453 689206263806 [344603131903] (.node 10222111 87807264882163710 [81776887,327107551] .nil .nil) .nil))))) (.node 25161727 13191991525374 [] (.node 18410417 38609442832382 [4713066751] (.node 13182271 3455653249022 [431956656127] (.node 12534271 26286271496190 [102680748031,1642891968511] (.node 12451969 6528417923070 [99615751,102006530047,1632104480767] (.node 12050431 101086341890046 [24100861] .nil .nil) (.node 12484543 13090992160766 [] .nil .nil)) (.node 12580093 422117875122174 [] (.node 12535807 26920440546983934 [6418333183] .nil .nil) (.node 12582813 52776142897150 [1610600063,3221200127,3298508931071] .nil .nil))) (.node 16777183 18014363076001790 [] (.node 14165897 232094056446 [56663587,906617407] (.node 13743553 14411159830526 [1759174783,7205579915263] .nil .nil) (.node 16646017 139636911374334 [33292033,8522760703] .nil .nil)) (.node 17956727 588406030334 [1149230527,18387688447,294203015167] (.node 17944831 150532152885246 [143558647,147004055551,588016222207] .nil .nil) (.node 18295747 76737924825086 [36591493] .nil .nil)))) (.node 24412447 6399576506366 [12499172863] (.node 20145361 660123189246 [40290721] (.node 18986881 79636750925822 [151895047] (.node 18480127 38755635298302 [] .nil .nil) (.node 19134103 1253972574206 [2449165183] .nil .nil)) (.node 23863711 12511457312766 [48872880127] (.node 20481911 5369210077182 [20973476863] .nil .nil) (.node 24100861 6469525612527614 [3158948052991] .nil .nil))) (.node 24952831 104659758874622 [] (.node 24641489 413415583514622 [] (.node 24638387 25835221286910 [] .nil .nil) (.node 24948607 1635031908350 [798355423] .nil .nil)) (.node 25100287 842225873321982 [50200573] (.node 25034561 52501279670270 [6562659958783] .nil .nil) .nil)))) (.node 38273023 5136918190751742 [20066086682623,321057386921983] (.node 33548287 2251387429715966 [] (.node 28555073 119768656904190 [29240394751,467846316031] (.node 27515651 1803265703934 [28176026623] (.node 27219289 222980415486 [] .nil .nil) (.node 28103321 58936935841790 [28777800703] .nil .nil)) (.node 33288097 2181568724990 [] (.node 28594903 119935716032510 [58562361343] .nil .nil) (.node 33292033 4363653349374 [] .nil .nil))) (.node 36077567 1210562268626942 [] (.node 35913727 150633088811006 [] (.node 33554167 2251782029836286 [1073733343] .nil .nil) (.node 35983249 2358198206462 [71966497] .nil .nil)) (.node 38268133 1253970182142 [] (.node 36591493 1199030042622 [4683711103,74939377663] .nil .nil) (.node 38272951 80264195735550 [1224734431,4898937727,1254128058367] .nil .nil)))) (.node 49747297 104327643398142 [407529857023] (.node 49209343 105676259421323262 [] (.node 40290727 675966229676030 [1289303263,5280986169343] (.node 40290721 337983064506366 [] .nil .nil) (.node 48103057 1576240971774 [] .nil .nil)) (.node 49277009 51670688989182 [] (.node 49217527 6451039698942 [98435053] .nil .nil) (.node 49282931 103353797312510 [12919224664063] .nil .nil))) (.node 50200543 105278169153534 [] (.node 50138623 6571769593854 [] (.node 50063201 3280941940734 [] .nil .nil) (.node 50200193 3289919848446 [200800771,12851249407] .nil .nil)) (.node 50320351 3297794523134 [1610251231,25764019711,103056078847] (.node 50200573 26319558017022 [] .nil .nil) .nil)))))) (.node 201281407 844235410505726 [6441005023] (.node 100278271 420597553168382 [51342474751,52574694146047] (.node 74816801 4903193870334 [1225798467583] (.node 66572383 17451550769150 [] (.node 56213431 460500426750 [112426861,115125106687] (.node 54867601 920525593378814 [1755763231,112368846847,28766424793087] (.node 52798723 6920434221054 [422389783,108131784703] .nil .nil) (.node 56123401 941594421231614 [] .nil .nil)) (.node 57259649 3752568356862 [] (.node 57110527 30660980715290622 [467849437183] .nil .nil) (.node 57409463 1881193283582 [229637851,14696822527,235149160447] .nil .nil))) (.node 71695837 9397316747262 [143391673,2294266783] (.node 66584449 8936813464911870 [558550841556991] (.node 66576067 8726258253822 [2130434143] .nil .nil) (.node 67108351 72057043208372222 [536866807,2199006445567] .nil .nil)) (.node 73441663 4813072826366 [] (.node 71779327 301064318353406 [150532159176703] .nil .nil) (.node 73785343 618956318572542 [590282743,9444523903,2417798119423,38684769910783] .nil .nil)))) (.node 98435053 103216634134526 [] (.node 84152401 90357952543719422 [2692876831] (.node 76536631 20063618596862 [39186755071] (.node 76528513 20061490511870 [612228103] .nil .nil) (.node 76545829 321056476758014 [612366631,2508253724671,40132059594751] .nil .nil)) (.node 96195103 12608484540414 [] (.node 96075043 1574093504510 [196761688063] .nil .nil) (.node 97795969 102546505990142 [195591937,12517884031,3204578312191] .nil .nil))) (.node 99356671 52091510325246 [12717653887] (.node 98554111 413365901983742 [197108221,3153731551,50459704831] (.node 98553971 103341328695294 [1614708260863] .nil .nil) (.node 99356287 833460943978494 [] .nil .nil)) (.node 100126211 6561871364094 [400504843,102529240063] (.node 99876737 3272760918014 [] .nil .nil) (.node 100138817 13440404502347774 [410168594431,6562697510911,420012640698367] .nil .nil))))) (.node 151887871 2488530878462 [303775741] (.node 133168771 558550308880382 [272729643007] (.node 112426861 7368006762494 [224853721,3597659551] (.node 100662501 13194035331070 [201325001,805300007,3298508832767] (.node 100646911 13191991918590 [12882804607] .nil .nil) (.node 112276753 7358169284606 [] .nil .nil)) (.node 114819069 30099130023934 [940597813247,15049565011967] (.node 114220543 14971115012094 [913764343] .nil .nil) (.node 133152769 1116966383255550 [4260888607,272696870911] .nil .nil))) (.node 143654501 4707270688766 [] (.node 143260603 4694363439102 [] (.node 142436531 597422111719422 [9115937983,145855007743] .nil .nil) (.node 143558647 301064303673342 [] .nil .nil)) (.node 149646017 78457610960894 [] (.node 147078977 9638967836670 [588315907] .nil .nil) (.node 150208321 19688105050110 [307626641407] .nil .nil)))) (.node 198712831 416731010957310 [397425661] (.node 195591937 6409156591614 [391183873] (.node 153073189 10031804514302 [4898342047] (.node 151895047 159273500803070 [] .nil .nil) (.node 192413329 3152499982334 [384826657] .nil .nil)) (.node 197108221 103341474971646 [] (.node 196870111 3302932376190974 [100797496831,6451039797247] .nil .nil) (.node 197130737 413413119361022 [] .nil .nil))) (.node 200277443 1680048960569342 [3204439087] (.node 199753471 837826782429182 [1636380434431,104728347803647] (.node 199233409 835645484302334 [] .nil .nil) (.node 200253377 419961770082302 [] .nil .nil)) (.node 200555743 210297938771966 [1604445943] (.node 200548351 26286273462270 [] .nil .nil) .nil))))) (.node 1224596353 2568164690886654 [] (.node 397425661 3333848079269886 [3255711014911] (.node 306181783 2508241166334 [] (.node 288620177 2364376489982 [] (.node 266305411 139620731322366 [532610821,34905182830591] (.node 224453947 30125698806972414 [] .nil .nil) (.node 282607249 592670357454846 [9043431967,2315118583807,37041897340927] .nil .nil)) (.node 303792127 20387144535113726 [] (.node 303775741 2488530870270 [2430205927,38883294847,622132717567] .nil .nil) (.node 306151423 1314910349408862206 [] .nil .nil))) (.node 384780049 25216945291262 [3078240391,49251846271] (.node 384302371 6447523887579134 [805940485947391] (.node 381820927 200184130174974 [] .nil .nil) (.node 384303103 100742752632830 [] .nil .nil)) (.node 384826657 3228159973523454 [197031248383] (.node 384826291 50439951613950 [] .nil .nil) (.node 397425151 416730475134974 [3179401207,12717604831,813926709247] .nil .nil)))) (.node 794851327 52091376566270 [406963879423] (.node 532672417 4468380098625534 [] (.node 401603459 842223497248766 [26319484289023] (.node 400506563 104990392451070 [6408105007,25632420031,1640474882047] .nil .nil) (.node 457628683 959716907810814 [] .nil .nil)) (.node 607551487 79632988504062 [] (.node 536866807 2251782596067326 [70368206127103] .nil .nil) (.node 788527601 13229297883938814 [3154110403] .nil .nil))) (.node 805304831 422211659235326 [51539509183,211105829617663] (.node 802193407 841160753938430 [] (.node 801105761 13440324391141374 [820332299263] .nil .nil) (.node 802224127 26287280193534 [] .nil .nil)) (.node 1148469247 37633040285694 [] (.node 1073733343 2251782027739134 [35184094183423] .nil .nil) .nil)))) (.node 2357113867 617903257550846 [75427643743] (.node 1604452351 26287347318782 [] (.node 1539297457 25219849535486 [12609924767743] (.node 1224734431 160528391340030 [] (.node 1224734359 80264190951422 [] .nil .nil) (.node 1527277567 100091662630910 [48872882143] .nil .nil)) (.node 1576865791 413365905915902 [50459705311] (.node 1574961151 412866615967742 [201595027327] .nil .nil) (.node 1604445943 105148969320446 [] .nil .nil))) (.node 1798832081 117888259260414 [7195328323,115125253183,29472064815103] (.node 1610283007 422126028587006 [] (.node 1604842507 6731197346480126 [] .nil .nil) (.node 1755763231 460262796427262 [3511526461,224737693567,3595803097087] .nil .nil)) (.node 2147477503 18014346961485822 [70368542818303] (.node 2130702241 4468406466117630 [] .nil .nil) (.node 2147483647 1152921504069976062 [] .nil .nil)))) (.node 6418333183 3365055067848702 [] (.node 4261412863 35747322033864702 [] (.node 3204441953 13440403701235710 [3281348559871,210006307831807] (.node 3204439087 26250765000702 [] .nil .nil) (.node 3209166847 210315958484990 [6418333693,102693339103] .nil .nil)) (.node 4898413441 20545435089240062 [642044846538751,10272717544620031] (.node 4294434817 140720040083454 [] .nil .nil) (.node 6157226161 6456319578996734 [] .nil .nil))) (.node 12838663531 3365578612670462 [105174331645951,1682789306335231] (.node 8588877823 4503045576065022 [] (.node 6442450941 52776558108670 [206158430111,3298534881791] .nil .nil) (.node 12314476543 25825329111105534 [6456332277776383] .nil .nil)) (.node 137437872127 1152912433627529214 [1125891048464383] (.node 100931731409 26458647798480894 [25838523240703] .nil .nil) .nil))))))))
def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
theorem all_checked : validate table=true := by decide +kernel
end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.choicesRow present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  rw [choices_eq_reference] at h
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

namespace OMA.ElevenCensusReplay


def children (present : Bool) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else
    some (ps.map (after s))

theorem one_layer (present : Bool) (k : ℕ) (s : Node) :
    run present (k+1) s = ((children present s).map (fun xs => xs.all (run present k))).getD false := by
  by_cases o : 2*s.denominator ≤ 2^s.twos
  · simp only [run,children,if_pos o]; rfl
  by_cases g : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos
  · simp only [run,children,if_neg o,if_pos g]; rfl
  by_cases b : 2^128 ≤ ceiling s+1
  · simp only [run,children,if_neg o,if_neg g,if_pos b]; rfl
  by_cases u : ceiling s < floor s
  · simp only [run,children,if_neg o,if_neg g,if_neg b,if_pos u]; rfl
  cases h : choices present s (floor s) (ceiling s) with
  | nil => simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]; rfl
  | cons p tail =>
    simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]
    split <;> simp_all [List.all_map,Function.comp_def]

theorem link {present : Bool} {k : ℕ} {s : Node} {xs : List Node}
    (layer : children present s = some xs) (rest : xs.all (run present k) = true) :
    run present (k+1) s = true := by
  rw [one_layer,layer]
  exact rest

def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)

theorem cut_sound {present : Bool} {refs : List (ℕ × Node)}
    (known : ∀ z∈refs,run present z.1 z.2 = true) :
    ∀ k s, cutRun present refs k s = true → run present k s = true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known (k+1,s) seen
    · have skip : refs.contains (k+1,s) = false := by simpa using seen
      cases next : children present s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        apply link next
        have all : xs.all (cutRun present refs k) = true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact List.all_eq_true.mpr (fun q hq => ih q (List.all_eq_true.mp all q hq))

end OMA.ElevenCensusReplay


/- Reuse the proven remaining-weight cap on progressively shorter candidate
lists. A larger supplier horizon sharpens this cap while the next prime still
obeys the original smaller horizon. -/
namespace OMA.ElevenWideSuffix
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap

def prune (s : Node) (x scan : ℕ) (xs : List ℕ) : Bool :=
  let v := cap (x::xs) s x scan
  decide (2^s.twos*v.numerator*(threshold+1)  <  s.denominator*v.denominator*(2*threshold))

def keep (s : Node) (hi scan : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if hi < x || prune s x scan xs then [] else x :: keep s hi scan xs

private theorem no_prune {present a s S x xs scan} (r : Realizes present a s S)
    (ha : 262 ≤ a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p ≤ scan) : prune s x scan xs=false := by
  let v := cap (x::xs) s x scan
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have h := cap_sound r.state cat r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  change W  ≤  (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W  ≤  v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold  ≤  N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)  ≤  N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _  ≤  (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _  ≤  (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  rw [prune,decide_eq_false_iff_not]
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

private theorem mem_keep {present a s S hi scan p} (r : Realizes present a s S)
    (ha : 262 ≤ a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hiP : p ≤ hi) (wide : hi ≤ scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x ≤ p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

def run (present : Bool) (scale : ℕ) : ℕ → Node → Bool
  | 0, _ => false
  | k+1,s =>
    let N := 2^s.twos
    let D := s.denominator
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*D ≤ N then true else
    if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then false else
    (keep s hi scan (choices present s (floor s) scan)).all (fun p => run present scale k (after s p))

/-- A successful replay excludes the underlying exact balance at any scale. -/
theorem run_sound {present a s S} (ha : 262 ≤ a) (scale fuel : ℕ)
    (r : Realizes present a s S) : run present scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi ≤ scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos) || decide (2^128 ≤ scan+1)
      then false else (keep s hi scan (choices present s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos ∨ 2^128 ≤ scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p ≤ scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=present) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenWideSuffix

/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
namespace OMA.ElevenWideSuffix
open ElevenCensusReplay hiding run children one_layer link cutRun cut_sound

def children (present : Bool) (scale : ℕ) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  let hi := ceiling s
  let scan := max hi (scale*hi)
  if 2*D ≤ N then some [] else
  if threshold*(2*D-N) ≤ N || 2^128 ≤ scan+1 then none else
  some ((keep s hi scan (choices present s (floor s) scan)).map (after s))

theorem one_layer (present : Bool) (scale k : ℕ) (s : Node) :
    run present scale (k+1) s =
      ((children present scale s).map (fun xs => xs.all (run present scale k))).getD false := by
  simp only [run, children]
  split
  · rfl
  · split
    · rfl
    · simp [List.all_map, Function.comp_def]

def cutRun (present : Bool) (scale : ℕ) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0,s => refs.contains (0,s)
  | k+1,s => if refs.contains (k+1,s) then true else
      match children present scale s with
      | none => false
      | some xs => xs.all (cutRun present scale refs k)

theorem cut_sound {present : Bool} {scale : ℕ} {refs : List (ℕ × Node)}
    (known : ∀z∈refs,run present scale z.1 z.2=true) :
    ∀ k s, cutRun present scale refs k s=true → run present scale k s=true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known _ seen
    · have skip : refs.contains (k+1,s)=false := by simpa using seen
      cases next : children present scale s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        rw [one_layer,next]
        apply List.all_eq_true.mpr
        have all : xs.all (cutRun present scale refs k)=true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact fun q hq => ih q (List.all_eq_true.mp all q hq)

end OMA.ElevenWideSuffix

namespace OMA.ElevenPair2347
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

/-- The pair consumes two threes and leaves all three primes available as children. -/
def root (parts : List ℕ) : Node := ⟨[37,23,47],parts,257*3^3*37*23*47,29,48⟩

private theorem partition_three (R : Finset ℕ) (total : ∑ r ∈ R, cost r = 3) :
    encode (partition R) = [3] ∨ encode (partition R) = [2,1] ∨
      encode (partition R) = [1,1,1] := by
  have hv := (partition_value R (bounded_cost (by omega))).trans total
  generalize partition R = v at hv ⊢
  obtain ⟨s,t,u,f,g⟩ := v
  change s+2*t+3*u+4*f+5*g=3 at hv
  have h : (s=0 ∧ t=0 ∧ u=1 ∧ f=0 ∧ g=0) ∨
      (s=1 ∧ t=1 ∧ u=0 ∧ f=0 ∧ g=0) ∨ (s=3 ∧ t=0 ∧ u=0 ∧ f=0 ∧ g=0) := by
    have hf : f=0 := by omega
    have hg : g=0 := by omega
    by_cases hu : u=0
    · by_cases ht : t=0
      · right; right; omega
      · right; left; omega
    · left; omega
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

private theorem encoded_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 3)
    (j : ℕ) (hj : 0<j) : (encode (partition R)).count j = count R j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count R j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hr
      exact ne (cost r) (bounded_cost (by omega : ∑ r∈R,cost r≤5) r hr) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem realized {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47<r ∧ r.Prime ∧ r≠2 ∧
      r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^29*(∏ r ∈ R,(r+1))=2^(a+1)*(3^3*257*37*23*47)*(∏ r ∈ R,r))
    (no257 : ∀r∈R, ¬257∣r+1) (total : ∑r∈R,cost r=3) :
    Realizes true a (root (encode (partition R))) R := by
  let parts := encode (partition R)
  have kinds := partition_three R total
  have complete : parts.sum=3 := by
    rcases kinds with h|h|h <;> simp [parts,h]
  have positive : 0∉parts := by
    rcases kinds with h|h|h <;> simp [parts,h]
  let O := ([37,23,47] : List ℕ).toFinset
  have den : denominator 3 O=3^3*257*37*23*47 := by decide
  have state : State a 29 3 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,no257,total,?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · apply disjoint_left.mpr
      intro r hr hR
      have hlt := (pr r hR).1
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      omega
    · simpa only [den] using bal
  have fixed : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  change Realizes true a (root parts) R
  refine ⟨?_,?_,(by decide : ([37,23,47] : List ℕ).Nodup),positive,encoded_counts total,?_,?_,fixed,(by decide : 2≤48)⟩
  · change State a 29 parts.sum O R
    rwa [complete]
  · change 257*3^3*37*23*47=denominator parts.sum O
    rw [complete,den]; decide
  · change parts.sum≤5; omega
  · intro r hr; exact (pr r hr).1

/-- The three root evaluations alone imply the exact registered H3 proposition. -/
theorem from_runs {fuel3 fuel21 fuel111 : ℕ}
    (h3 : run true fuel3 (root [3]) = true)
    (h21 : run true fuel21 (root [2,1]) = true)
    (h111 : run true fuel111 (root [1,1,1]) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total
  have r := realized pr bal (fun p hp => (blocked p hp).2.2) total
  exfalso
  rcases partition_three R total with h|h|h <;> rw [h] at r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h3 r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h21 r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h111 r

/-- The original replay may be retained for the first two partitions. The all-ones
case uses the sound suffix search with its fourfold supplier horizon. -/
theorem from_wide {fuel3 fuel21 fuel111 : ℕ}
    (h3 : ElevenCensusReplay.run true fuel3 (root [3]) = true)
    (h21 : ElevenCensusReplay.run true fuel21 (root [2,1]) = true)
    (h111 : ElevenWideSuffix.run true 4 fuel111 (root [1,1,1]) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total
  have r := realized pr bal (fun p hp => (blocked p hp).2.2) total
  exfalso
  rcases partition_three R total with h|h|h <;> rw [h] at r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h3 r
  · exact ElevenReplayCap.closed_of_replay ha _ _ _ h21 r
  · exact ElevenWideSuffix.run_sound ha 4 _ r h111

end OMA.ElevenPair2347

namespace OMA.ElevenPairSlices
open OMA.ElevenCensusReplay

private abbrev Point := ℕ × Node

private abbrev Pass (wide : Bool) (p : Point) :=
  (if wide then ElevenWideSuffix.run true 4 p.1 p.2 else run true p.1 p.2) = true

private abbrev Slice (wide : Bool) (refs : List Point) (p : Point) :=
  (if wide then ElevenWideSuffix.cutRun true 4 refs p.1 p.2 else cutRun true refs p.1 p.2) = true

private theorem linkSlices (wide : Bool) (p : Point) (refs : List {z : Point // Pass wide z})
    (ok : Slice wide (refs.map Subtype.val) p) : Pass wide p := by
  have known : ∀z∈refs.map Subtype.val, Pass wide z := by
    intro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    exact r.property
  cases wide
  · exact cut_sound (refs:=refs.map Subtype.val) known p.1 p.2 ok
  · exact ElevenWideSuffix.cut_sound (scale:=4) (refs:=refs.map Subtype.val) known p.1 p.2 ok

private theorem exactNarrow {p : Point} {fuel : ℕ} {s : Node} (eq : p=(fuel,s)) (h : Pass false p) :
    run true fuel s=true := by
  subst p
  exact h

private theorem exactWide {p : Point} {fuel : ℕ} {s : Node} (eq : p=(fuel,s)) (h : Pass true p) :
    ElevenWideSuffix.run true 4 fuel s=true := by
  subst p
  exact h


private def q3_0 : Point := (72,⟨[73,6781,8191,69151,131071],[],9444777505002489235451,74,131072⟩)
private def q3_1 : Point := (72,⟨[73,8191,69151,216991],[],2305860848932879991,62,216992⟩)
private def q3_2 : Point := (73,⟨[73,2161,6781,8191,131071],[],295153565216849781461,69,131072⟩)
private def q3_3 : Point := (75,⟨[73,2161,3391,8191],[],1126096130231801,51,8192⟩)
private def q3_4 : Point := (77,⟨[47,53,73,1471],[],68745200621,37,1472⟩)
private def q3_5 : Point := (77,⟨[53,73,2161],[],2148753613,32,2162⟩)
private def q3_6 : Point := (78,⟨[37,23,47,53,127],[],69189490399,37,128⟩)
private def q3_7 : Point := (79,⟨[37,23,47,53],[],544799137,30,54⟩)
private def q3_8 : Point := (80,⟨[37,23,47],[3],277539183,29,48⟩)
private def q21_0 : Point := (75,⟨[23,73,283,2251],[],274881650599,39,2252⟩)
private def q21_1 : Point := (68,⟨[751,1471,24571,149503,524287,579583,4194271],[],1329228633130191528975743887899848651,121,4194272⟩)
private def q21_2 : Point := (71,⟨[283,751,1471,24571,131071,149503],[],38685794534995844366771273,86,149504⟩)
private def q21_3 : Point := (73,⟨[73,283,751,1471,16381],[1],288241622500216389,59,16382⟩)
private def q21_4 : Point := (70,⟨[73,1697,6007,94207,131071,262111],[],618971270777798850903832273,90,262112⟩)
private def q21_5 : Point := (72,⟨[23,73,1697,6007,8191,131071],[],4722444172822560120857,73,131072⟩)
private def q21_6 : Point := (72,⟨[73,1697,6007,8191,94207],[],147575939820566855503,68,94208⟩)
private def q21_7 : Point := (68,⟨[283,6007,8191,9343,70621,131071,524287],[],162259461617262090822481082374457,108,524288⟩)
private def q21_8 : Point := (69,⟨[283,6007,8191,9343,70621,131071],[],309485952574185686127027911,89,131072⟩)
private def q21_9 : Point := (70,⟨[283,6007,8191,9343,70621],[],2361208448659014474041,72,70622⟩)
private def q21_10 : Point := (72,⟨[283,2207,6007,8191,9343],[],73790898545623043347,67,9344⟩)
private def q21_11 : Point := (75,⟨[73,283,751,1471],[1],17596094408169,45,1472⟩)
private def q21_12 : Point := (75,⟨[23,73,751,1697],[],549927703841,40,1698⟩)
private def q21_13 : Point := (76,⟨[23,73,283,751],[1],275125881297,39,752⟩)
private def q21_14 : Point := (71,⟨[733,6007,20731,262111],[1],18446818878024597141,65,262112⟩)
private def q21_15 : Point := (72,⟨[733,6007,8191,20731],[1],576465289247301621,60,20732⟩)
private def q21_16 : Point := (73,⟨[71,73,733,6007,6143],[],36029352233801723,56,6144⟩)
private def q21_17 : Point := (66,⟨[733,6143,20731,524287,2096893,4194271,6152191],[],680564860982917542531827124212228963923,130,6152192⟩)
private def q21_18 : Point := (68,⟨[733,751,20731,131071,524287,1048447,1572607],[],332307141436326274917146262449862113,119,1572608⟩)
private def q21_19 : Point := (69,⟨[733,751,6143,8191,20731,131071,1048573],[],20282431200203251496811907990819,105,1048574⟩)
private def q21_20 : Point := (71,⟨[733,751,6143,8191,20731,131071],[],19342889050360109879628703,85,131072⟩)
private def q21_21 : Point := (68,⟨[71,733,751,8191,131071,149503,524287,786271],[],664615058654901182348473036483190491,120,786272⟩)
private def q21_22 : Point := (69,⟨[71,733,751,8191,24571,131071,149503,524287],[],20769246997803018236058980910434791,115,524288⟩)
private def q21_23 : Point := (68,⟨[733,751,24571,131071,331711,524221],[],79228378538884961939422395101,97,524222⟩)
private def q21_24 : Point := (66,⟨[73,751,131071,524221,524287,786271,832687],[],332307451273420577675944804494236699,119,832688⟩)
private def q21_25 : Point := (67,⟨[71,73,733,751,131071,524221,524287,786271],[],20769240646992960288787017763329511,115,786272⟩)
private def q21_26 : Point := (69,⟨[71,73,733,751,24571,131071,524221],[],1237947146663935647994869853,91,524222⟩)
private def q21_27 : Point := (70,⟨[71,73,733,751,24571,131071,262111],[],618974754081257402186450623,90,262112⟩)
private def q21_28 : Point := (70,⟨[71,733,751,8191,24571,131071,149503],[],39614270424029240160558970393,96,149504⟩)
private def q21_29 : Point := (71,⟨[71,73,733,751,8191,24571,131071],[],19343034861869892455140063,85,131072⟩)
private def q21_30 : Point := (72,⟨[71,73,733,751,8191,24571],[],147576770314332632353,68,24572⟩)
private def q21_31 : Point := (74,⟨[71,73,733,751,8191],[1],18018408324569529,55,8192⟩)
private def q21_32 : Point := (74,⟨[71,73,733,6007],[1],17595320967183,45,6008⟩)
private def q21_33 : Point := (74,⟨[71,73,733,751,6143],[],4504418766037139,53,6144⟩)
private def q21_34 : Point := (76,⟨[47,71,73,367,383],[],8799885641377,44,384⟩)
private def q21_35 : Point := (73,⟨[71,73,1471,1531,6007],[],18020209161215917,55,6008⟩)
private def q21_36 : Point := (73,⟨[23,71,73,3061,6007],[],563330323807451,50,6008⟩)
private def q21_37 : Point := (75,⟨[23,71,73,751,1531],[],35225510509853,46,1532⟩)
private def q21_38 : Point := (77,⟨[23,47,71,73,191],[],275025772601,39,192⟩)
private def q21_39 : Point := (77,⟨[47,71,73,367],[1],68928608157,37,368⟩)
private def q21_40 : Point := (77,⟨[23,47,71,73,383],[],551491470713,40,384⟩)
private def q21_41 : Point := (71,⟨[37,71,127,1093,6007,131071,524287],[],38685695856234805740925831,86,524288⟩)
private def q21_42 : Point := (65,⟨[751,1093,131071,262111,1048573,1163263,2405791],[],21267652901126219765656741867141903679,125,2405792⟩)
private def q21_43 : Point := (68,⟨[71,751,1093,75181,131071,524221],[],77371442972332046013597691,87,524222⟩)
private def q21_44 : Point := (72,⟨[71,751,1093,8191,37591],[],4611820292850923701,63,37592⟩)
private def q21_45 : Point := (68,⟨[71,751,1093,131071,150343,1048573],[],309485329262923784404574449,89,1048574⟩)
private def q21_46 : Point := (73,⟨[71,751,1093,9397],[],140747535110737,48,9398⟩)
private def q21_47 : Point := (72,⟨[283,367,27823,131071,388111],[],37779146622102950653451,76,388112⟩)
private def q21_48 : Point := (72,⟨[191,283,27823,131071,372871],[],18889571321792203922803,75,372872⟩)
private def q21_49 : Point := (69,⟨[47,191,367,75181,524287,579583,4194271],[],81129673136548251972889668964973,107,4194272⟩)
private def q21_50 : Point := (69,⟨[191,283,367,131071,524287,770047,2405791],[],649037547035378787105660415676203,110,2405792⟩)
private def q21_51 : Point := (70,⟨[47,191,367,75181,131071,524287,579583],[],2535302889985057220751501703373,102,579584⟩)
private def q21_52 : Point := (70,⟨[191,283,367,75181,131071,524287,770047],[],20282431775522816650902200445073,105,770048⟩)
private def q21_53 : Point := (71,⟨[47,191,283,367,75181,131071,524287],[],1237943000166966928762015073,91,524288⟩)
private def q21_54 : Point := (72,⟨[47,191,283,367,75181,131071],[],2361193392487257797279,72,131072⟩)
private def q21_55 : Point := (74,⟨[127,191,283,367,27823],[],18014684771607547,55,27824⟩)
private def q21_56 : Point := (76,⟨[37,23,47,127,191,283],[],70564141972399,47,284⟩)
private def q21_57 : Point := (64,⟨[47,283,733,6121,131071,524287,2096893,4811647],[],10633824816132428097681048710468513467,124,4811648⟩)
private def q21_58 : Point := (65,⟨[47,283,733,6121,37591,131071,524287,2096893],[],83076773641797518525346581342152051,117,2096894⟩)
private def q21_59 : Point := (65,⟨[283,6121,37591,131071,524287,1048447,2204863],[],2658456818620796533121287105282324277,122,2204864⟩)
private def q21_60 : Point := (66,⟨[283,733,6121,8191,37591,131071,524287,770047],[],5316914215258339752225174114359047937,123,770048⟩)
private def q21_61 : Point := (66,⟨[47,283,733,6121,37591,131071,524287,1048447],[],41538406630391575967559645231509329,116,1048448⟩)
private def q21_62 : Point := (66,⟨[47,283,733,6121,8191,37591,131071,1048573],[],649037603674254996673123433591923,110,1048574⟩)
private def q21_63 : Point := (65,⟨[6121,37591,131071,579583,1048447,2204863],[],10384598837459335853172823850341871,114,2204864⟩)
private def q21_64 : Point := (66,⟨[47,733,6121,37591,131071,579583,1048447],[],162259430426884382148757974744067,108,1048448⟩)
private def q21_65 : Point := (67,⟨[47,733,6121,8191,37591,131071,579583],[],1267653009285743556117263506051,101,579584⟩)
private def q21_66 : Point := (67,⟨[47,283,733,6121,8191,37591,131071,524287],[],324519111323259448260409018377937,109,524288⟩)
private def q21_67 : Point := (67,⟨[47,283,733,6121,37591,524221],[],302233126988453652089011,79,524222⟩)
private def q21_68 : Point := (68,⟨[47,283,733,6121,8191,37591,131071],[],618972263899847694603163951,90,131072⟩)
private def q21_69 : Point := (68,⟨[283,6121,8191,37591,137803],[],18889541461165073572793,75,137804⟩)
private def q21_70 : Point := (68,⟨[47,283,733,6121,37591,262111],[],151116851763036153078001,78,262112⟩)
private def q21_71 : Point := (67,⟨[37,47,733,6121,71881,131071,262111],[],4951822057447772622633400879,93,262112⟩)
private def q21_72 : Point := (67,⟨[37,6121,8191,71881,131071,137803],[],618975626948252505080019047,90,137804⟩)
private def q21_73 : Point := (68,⟨[37,47,733,6121,8191,71881,131071],[],154745029672752023196241999,88,131072⟩)
private def q21_74 : Point := (69,⟨[127,283,733,6121,8191,27823],[],9444751063064942455913,74,27824⟩)
private def q21_75 : Point := (69,⟨[47,283,733,6121,8191,37591],[],4722419634395462723281,73,37592⟩)
private def q21_76 : Point := (64,⟨[47,283,733,24481,37591,1048573,4194271],[],10141205487338988924212885812933,104,4194272⟩)
private def q21_77 : Point := (66,⟨[47,283,733,24481,37591,131071,524287],[],158456524635109401354678636727,98,524288⟩)
private def q21_78 : Point := (69,⟨[37,47,127,283,733,24481],[],288241155658110139,59,24482⟩)
private def q21_79 : Point := (70,⟨[37,47,127,283,733,6121,8191],[],590318157591558600109,70,8192⟩)
private def q21_80 : Point := (71,⟨[37,47,127,283,733,6121],[],72069119471561299,57,6122⟩)
private def q21_81 : Point := (69,⟨[37,367,6007,6121,71881],[],9223484736958662221,64,71882⟩)
private def q21_82 : Point := (66,⟨[37,283,3061,6007,16381,524287,745741],[],316912788520470385270637563763,99,745742⟩)
private def q21_83 : Point := (68,⟨[37,283,3061,6007,16381,372871],[],302232568692416342355719,79,372872⟩)
private def q21_84 : Point := (69,⟨[37,127,283,367,3061,6007,16381],[],37779172405965691354001,76,16382⟩)
private def q21_85 : Point := (70,⟨[37,127,283,367,6007,6121],[],4611806526495614681,63,6122⟩)
private def q21_86 : Point := (65,⟨[37,16381,131071,579583,9193741,381820927],[],41538374903604204705760040561026979,116,381820928⟩)
private def q21_87 : Point := (63,⟨[37,127,367,131071,12535807,33548287,1186985983,1574961151],[],45671926220594697059209703963364928872916484747,156,1574961152⟩)
private def q21_88 : Point := (64,⟨[37,127,367,751,131071,12535807,33548287,1186985983],[],21778071522518854492980752689363994085947,135,1186985984⟩)
private def q21_89 : Point := (64,⟨[127,367,751,131071,579583,33548287,927649717],[],21267647966200794878970534082134904661,125,927649718⟩)
private def q21_90 : Point := (63,⟨[37,367,751,579583,12535807,66572383,536866807],[],680564734306322632702624410219126593933,130,536866808⟩)
private def q21_91 : Point := (65,⟨[37,367,751,16381,579583,12535807,33292033],[],10384593742308411395203041330941489,114,33292034⟩)
private def q21_92 : Point := (65,⟨[37,127,367,751,131071,579583,12535807,33548287],[],10633823994563586387022451962652748347,124,33548288⟩)
private def q21_93 : Point := (66,⟨[37,127,367,751,16381,131071,579583,12535807],[],5192297027116350489245987003754161,113,12535808⟩)
private def q21_94 : Point := (66,⟨[37,127,367,16381,131071,579583,9193741],[],5070602418505176320864072834093,103,9193742⟩)
private def q21_95 : Point := (66,⟨[37,127,283,367,751,16381,783487,4194271],[],5070604037962545831459768886901,103,4194272⟩)
private def q21_96 : Point := (67,⟨[37,127,751,6121,16381,131071,830887],[],9903526593945530273549846561,94,830888⟩)
private def q21_97 : Point := (67,⟨[37,127,283,6121,16381,131071,551233],[],2475880136760825085790804867,92,551234⟩)
private def q21_98 : Point := (67,⟨[37,283,751,6121,16381,372871,524287],[],39614274487174971992239100069,96,524288⟩)
private def q21_99 : Point := (68,⟨[37,127,283,367,751,6121,16381,131071],[],1237942314145938881871013283,91,131072⟩)
private def q21_100 : Point := (68,⟨[37,283,367,6121,16381,190753],[],18889545733443149985197,75,190754⟩)
private def q21_101 : Point := (68,⟨[127,283,751,6121,16381,108631],[],75557883492354638386097,77,108632⟩)
private def q21_102 : Point := (68,⟨[37,283,751,6121,16381,372871],[],75558376399138204823387,77,372872⟩)
private def q21_103 : Point := (69,⟨[37,127,283,367,751,6121,16381],[],9444822379824208878173,74,16382⟩)
private def q21_104 : Point := (68,⟨[283,367,751,9397,12241,524287],[],1208928940229301003514073,81,524288⟩)
private def q21_105 : Point := (69,⟨[283,367,751,9397,12241],[],2305853359380074279,62,12242⟩)
private def q21_106 : Point := (62,⟨[37,11743,131071,6152191,6267367,36803071],[],20769187986957722429833083509429699,115,36803072⟩)
private def q21_107 : Point := (66,⟨[37,751,11743,12241,71881,131071,524287],[],5070614052613363629548867324429,103,524288⟩)
private def q21_108 : Point := (68,⟨[37,751,11743,12241,71881],[],73787849544091339277,67,71882⟩)
private def q21_109 : Point := (70,⟨[37,127,283,751,6121,11743],[],18448726020604998257,65,11744⟩)
private def q21_110 : Point := (70,⟨[37,127,283,367,751,6121,8191],[],4722699475803680783903,73,8192⟩)
private def q21_111 : Point := (67,⟨[283,367,751,3061,16381,18793,131071],[],2475893881898709799800392621,92,131072⟩)
private def q21_112 : Point := (71,⟨[37,127,283,367,751,3061,8191],[],2361735516326591550323,72,8192⟩)
private def q21_113 : Point := (71,⟨[37,127,283,367,3061,6007],[],2306279983271210021,62,6008⟩)
private def q21_114 : Point := (72,⟨[37,127,283,367,751,3061],[],288332989418458253,59,3062⟩)
private def q21_115 : Point := (74,⟨[37,47,127,283,383,733],[],4509471125242277,53,734⟩)
private def q21_116 : Point := (72,⟨[127,283,443,733,6007],[],18017254478134621,55,6008⟩)
private def q21_117 : Point := (75,⟨[37,47,127,283,367,383],[],2257811600223623,52,384⟩)
private def q21_118 : Point := (77,⟨[37,23,71,127,281],[],554154766339,40,282⟩)
private def q21_119 : Point := (77,⟨[37,23,47,127,283],[1],1108337308467,41,284⟩)
private def q21_120 : Point := (77,⟨[37,47,71,127,137],[],552096942667,40,138⟩)
private def q21_121 : Point := (78,⟨[23,47,71,73],[1],4319776533,33,74⟩)
private def q21_122 : Point := (78,⟨[37,23,47,71,127],[1],278063423679,39,128⟩)
private def q21_123 : Point := (74,⟨[73,127,547,751,1151],[],1126580659847509,51,1152⟩)
private def q21_124 : Point := (65,⟨[73,4603,6007,524287,776221,4194271,384303103],[],340282367995715681655674893416597460031,129,384303104⟩)
private def q21_125 : Point := (66,⟨[73,733,4603,6007,524287,776221,4194271],[],649037111055696041709061341808541,110,4194272⟩)
private def q21_126 : Point := (67,⟨[73,733,4603,6007,131071,524287,776221],[],20282414556231854327688501561341,105,776222⟩)
private def q21_127 : Point := (67,⟨[73,733,4603,6007,131071,388111,1048573],[],20282421343042790355938718747149,105,1048574⟩)
private def q21_128 : Point := (69,⟨[73,733,4603,6007,131071,388111],[],19342879649812450211800913,85,388112⟩)
private def q21_129 : Point := (69,⟨[191,733,751,4603,8191,18541,524287],[],9903541965748538355127025011,94,524288⟩)
private def q21_130 : Point := (71,⟨[73,127,191,733,4603,6007],[],9223497898246524961,64,6008⟩)
private def q21_131 : Point := (72,⟨[73,127,191,733,1151,6007],[],2306375424914566637,62,6008⟩)
private def q21_132 : Point := (76,⟨[47,73,127,191,367],[2],70647940059057,47,368⟩)
private def q21_133 : Point := (77,⟨[47,73,127,137],[2],138076776297,38,138⟩)
private def q21_134 : Point := (79,⟨[23,47,73],[2,1],547577307,30,74⟩)
private def q21_135 : Point := (80,⟨[37,23,47],[2,1],277539183,29,48⟩)
private def q111_0 : Point := (69,⟨[137,1123,18541,131071,524287,2096893],[1],316912834197645965446506887721,99,2096894⟩)
private def q111_1 : Point := (69,⟨[137,1123,131071,524287,1048447,2373247],[1],20282422514980667533447435642353,105,2373248⟩)
private def q111_2 : Point := (70,⟨[137,1123,8191,18541,131071,1048573],[1],2475882698191000458874369833,92,1048574⟩)
private def q111_3 : Point := (70,⟨[137,1123,18541,131071,524287,1048447],[1],158456492666063227610800268259,98,1048448⟩)
private def q111_4 : Point := (71,⟨[137,1123,8191,18541,131071,524287],[1],1237942529691747792077296227,91,524288⟩)
private def q111_5 : Point := (69,⟨[137,18541,524287,1048447,1149943],[1],1237941105053676434885182089,91,1149944⟩)
private def q111_6 : Point := (70,⟨[137,18541,143743,524287,1048447],[1],154742772697195088608479489,88,1048448⟩)
private def q111_7 : Point := (70,⟨[137,8191,18541,143743,1048573],[1],2417855823670785289107843,82,1048574⟩)
private def q111_8 : Point := (72,⟨[137,8191,18541,143743],[1],2305853596908164991,62,143744⟩)
private def q111_9 : Point := (73,⟨[137,1123,8191,18541],[1],18014606550078051,55,18542⟩)
private def q111_10 : Point := (74,⟨[73,127,137,1123,8191],[1],9007789079649081,54,8192⟩)
private def q111_11 : Point := (74,⟨[73,127,137,1123,6143],[],2251855626756371,52,6144⟩)
private def q111_12 : Point := (65,⟨[127,383,6143,770047,4194271,10222111,16777183],[],42535298875538315574183321983314114271,126,16777184⟩)
private def q111_13 : Point := (67,⟨[127,383,6143,319441,524287,770047,4194271],[],41538384347609425284562791351144689,116,4194272⟩)
private def q111_14 : Point := (67,⟨[47,127,6143,131071,319441,1048573,1568767],[],649037220332720661050687853106019,110,1568768⟩)
private def q111_15 : Point := (68,⟨[47,127,383,6143,131071,319441,1048573],[],158456453627232095768468770531,98,1048574⟩)
private def q111_16 : Point := (72,⟨[47,127,383,6143,79861,131071],[],37779425408641052443387,76,131072⟩)
private def q111_17 : Point := (73,⟨[47,127,383,6143,79861],[],288236340675214597,59,79862⟩)
private def q111_18 : Point := (71,⟨[47,73,127,547,16381,98047,524287],[1],154742622515374657041340221,88,524288⟩)
private def q111_19 : Point := (70,⟨[47,73,383,547,16381,131071,12484543],[],4951760308877099776163740031,93,12484544⟩)
private def q111_20 : Point := (69,⟨[73,127,16381,131071,308507,524287,25100287],[],20769188440704690292367062233531751,115,25100288⟩)
private def q111_21 : Point := (70,⟨[47,73,127,383,547,131071,393143,524287],[],633825798374730275801867140099,100,524288⟩)
private def q111_22 : Point := (69,⟨[73,127,547,16381,131071,576031,1048573],[1],5070605646221494188287319443751,103,1048574⟩)
private def q111_23 : Point := (69,⟨[73,127,547,16381,131071,524287,576031,786431],[],664614211987315868728381948745208913,120,786432⟩)
private def q111_24 : Point := (66,⟨[73,127,547,131071,770047,786431,1568767,16777183,33548287],[],91343855317699496463878372906055894015531335461,157,33548288⟩)
private def q111_25 : Point := (67,⟨[73,127,547,16381,131071,770047,786431,1568767,16777183],[],44601493183816969598918467180577702815896943,146,16777184⟩)
private def q111_26 : Point := (68,⟨[73,383,16381,131071,524287,770047,786431,2223007],[],10889039113674617353716832578666874932869,134,2223008⟩)
private def q111_27 : Point := (66,⟨[73,127,547,16381,770047,1568767,4194271,6291437],[],680564762840293536891375606714583017667,130,6291438⟩)
private def q111_28 : Point := (68,⟨[127,383,16381,131071,770047,1048573,1277791],[1],83076774229144622613468080455461381,117,1277792⟩)
private def q111_29 : Point := (68,⟨[73,127,547,16381,131071,770047,1048573,1568767],[1],10633828644907222103146501885247143929,124,1568768⟩)
private def q111_30 : Point := (69,⟨[73,383,547,16381,131071,524287,770047,780287],[],2658457984127818148595518409239458673,122,780288⟩)
private def q111_31 : Point := (69,⟨[127,383,16381,131071,524287,770047,958343],[],10384603973194848263026602924345749,114,958344⟩)
private def q111_32 : Point := (69,⟨[73,127,383,547,16381,131071,770047,1048573],[1],2596151226408680234544142133312121,112,1048574⟩)
private def q111_33 : Point := (69,⟨[73,127,383,547,16381,131071,524287,770047,786431],[],340282625375386579055016310073431678223,129,786432⟩)
private def q111_34 : Point := (68,⟨[47,73,547,16381,131071,780287,1048573,1568767],[],1329228603266493583937323300367286083,121,1568768⟩)
private def q111_35 : Point := (67,⟨[47,73,127,547,16381,786431,1048573,1568767,4194271],[],5444519115407230996866020852401851232733,133,4194272⟩)
private def q111_36 : Point := (68,⟨[47,73,127,547,16381,131071,786431,1048573,1568767],[],170141262921623608486486976913309379133,128,1568768⟩)
private def q111_37 : Point := (69,⟨[47,73,127,383,547,16381,131071,786431,1048573],[],41538420746345277565326471144406717,116,1048574⟩)
private def q111_38 : Point := (70,⟨[47,73,127,383,547,16381,131071,1048573],[1],158456701527579447778609202121,98,1048574⟩)
private def q111_39 : Point := (70,⟨[47,127,383,16381,131071,524287,958343],[],633826749198630561981606755749,100,958344⟩)
private def q111_40 : Point := (70,⟨[73,127,547,16381,131071,524287,576031],[1],2535305240970851360367464973069,102,576032⟩)
private def q111_41 : Point := (70,⟨[73,127,383,547,16381,131071,524287,770047],[1],1298076851149254972356187548838099,111,770048⟩)
private def q111_42 : Point := (70,⟨[47,73,383,547,16381,131071,524287,780287],[],162259609158931147039063025028673,108,780288⟩)
private def q111_43 : Point := (70,⟨[47,73,127,16381,131071,524287,838003],[1],316913327111355821237095234797,99,838004⟩)
private def q111_44 : Point := (71,⟨[47,73,127,383,547,16381,131071,524287],[1],79228426322049152455292748099,97,524288⟩)
private def q111_45 : Point := (71,⟨[47,73,383,547,16381,131071,195071],[],77371261023568482277327807,87,195072⟩)
private def q111_46 : Point := (71,⟨[73,127,547,16381,131071,432023],[],1208929352558463933383257,81,432024⟩)
private def q111_47 : Point := (71,⟨[73,127,383,16381,131071,308507],[],604464116107941636658457,80,308508⟩)
private def q111_48 : Point := (71,⟨[47,73,127,383,547,131071,393143],[],1208929075820553009710077,81,393144⟩)
private def q111_49 : Point := (71,⟨[47,127,547,16381,131071,335507],[],604464273784229025483707,80,335508⟩)
private def q111_50 : Point := (71,⟨[47,73,383,16381,138937,524287],[1],1208930367190569533597337,81,524288⟩)
private def q111_51 : Point := (71,⟨[47,127,383,547,16381,149503,524287],[1],1237945325713911872246134059,91,524288⟩)
private def q111_52 : Point := (72,⟨[47,73,127,383,16381,105023],[],73787223098846364661,67,105024⟩)
private def q111_53 : Point := (72,⟨[47,73,127,383,547,16381,131071],[1],151116518857131976294077,78,131072⟩)
private def q111_54 : Point := (72,⟨[47,127,383,547,16381,149503],[1],2361197828124504083157,72,149504⟩)
private def q111_55 : Point := (72,⟨[47,73,383,16381,138937],[1],2305856081097890151,62,138938⟩)
private def q111_56 : Point := (72,⟨[47,73,127,547,16381,98047],[1],295148692443975641283,69,98048⟩)
private def q111_57 : Point := (72,⟨[73,127,383,547,16381,144383],[],1180598634033023741681,71,144384⟩)
private def q111_58 : Point := (68,⟨[73,383,18047,131071,138937,524287,2096893],[],2596149303347194460421085028895677,112,2096894⟩)
private def q111_59 : Point := (70,⟨[127,383,547,8191,18047,131071,149503,524287],[],10384617352895374528283741075225693,114,524288⟩)
private def q111_60 : Point := (71,⟨[73,127,383,547,18047,131071,262111],[],309487193874496768529665829,89,262112⟩)
private def q111_61 : Point := (71,⟨[73,383,8191,18047,131071,138937],[],19342884193402773587286977,85,138938⟩)
private def q111_62 : Point := (72,⟨[73,127,383,547,8191,18047,131071],[],9671511706971485481442949,84,131072⟩)
private def q111_63 : Point := (72,⟨[73,127,547,8191,18047,98047],[],18889622761678092293371,75,98048⟩)
private def q111_64 : Point := (72,⟨[127,383,547,8191,18047,149503],[],151117512565066741922909,78,149504⟩)
private def q111_65 : Point := (72,⟨[73,383,8191,18047,138937],[],147575620796383437887,68,138938⟩)
private def q111_66 : Point := (68,⟨[47,547,8191,98047,524287,4194271,607551487],[1],21267647973267369051710532978840615897,125,607551488⟩)
private def q111_67 : Point := (68,⟨[47,8191,98047,524287,4194271,324541663],[1],20769187444083537906727472577070899,115,324541664⟩)
private def q111_68 : Point := (69,⟨[47,547,8191,18541,98047,524287,4194271],[1],649037109627468148370715767766171,110,4194272⟩)
private def q111_69 : Point := (69,⟨[47,547,8191,18541,131071,524287,9412511],[],649037195416456771095970026314441,110,9412512⟩)
private def q111_70 : Point := (70,⟨[47,547,18541,98047,131071,1048447],[1],4951766077171126323871886661,93,1048448⟩)
private def q111_71 : Point := (70,⟨[47,547,8191,18541,98047,131071,524287],[1],20282414511599722019654449222971,105,524288⟩)
private def q111_72 : Point := (71,⟨[47,547,18541,98047,262111],[1],9444789290368637590683,74,262112⟩)
private def q111_73 : Point := (71,⟨[47,383,8191,18541,105023,131071],[],9671433895997159652457411,84,131072⟩)
private def q111_74 : Point := (68,⟨[383,547,8191,18541,131071,524287,1155061],[],649037703040671226466362211249299,110,1155062⟩)
private def q111_75 : Point := (69,⟨[383,547,8191,18541,131071,524287,577531],[],324519132474199972202632271564029,109,577532⟩)
private def q111_76 : Point := (70,⟨[383,547,8191,18541,131071,144383,524287],[],81129923595482172535383650860697,107,524288⟩)
private def q111_77 : Point := (68,⟨[383,547,18541,131071,524221,524287,770047],[1],83077033837646818545376974308768289,117,770048⟩)
private def q111_78 : Point := (70,⟨[383,547,18541,131071,262111,288767],[],9903570528281588640661283399,94,288768⟩)
private def q111_79 : Point := (70,⟨[383,18541,131071,262111,308507],[],19342915474077887993441057,85,308508⟩)
private def q111_80 : Point := (70,⟨[47,383,547,18541,131071,524221],[1],9671470637047691753106447,84,524222⟩)
private def q111_81 : Point := (71,⟨[383,547,8191,18541,131071,144383],[],154743343999531120427139431,88,144384⟩)
private def q111_82 : Point := (72,⟨[47,547,8191,18541,98047],[1],295150791372393796923,69,98048⟩)
private def q111_83 : Point := (72,⟨[47,383,547,8191,18541,131071],[1],151117593511243622727237,78,131072⟩)
private def q111_84 : Point := (72,⟨[47,383,8191,18541,52511],[],36893522622375382237,66,52512⟩)
private def q111_85 : Point := (73,⟨[47,73,127,383,547,16381],[1],1152936338756337987,61,16382⟩)
private def q111_86 : Point := (73,⟨[47,383,547,8191,18541],[1],1152944537779093947,61,18542⟩)
private def q111_87 : Point := (73,⟨[73,127,383,547,8191,18047],[],73788341486457610619,67,18048⟩)
private def q111_88 : Point := (73,⟨[127,383,547,8191,13723],[1],2305845414792860781,62,13724⟩)
private def q111_89 : Point := (74,⟨[47,73,127,383,547,8191],[1],576503360646673857,60,8192⟩)
private def q111_90 : Point := (74,⟨[47,127,383,547,9343],[1],9008000592902457,54,9344⟩)
private def q111_91 : Point := (69,⟨[73,127,137,383,9007,131071,262111,1048573],[],40564837376810168007640776971267,106,1048574⟩)
private def q111_92 : Point := (70,⟨[73,127,137,383,9007,131071,262111,524287],[],20282438031282202149227531164673,105,524288⟩)
private def q111_93 : Point := (72,⟨[73,127,137,383,8191,9007,131071],[],1208934432165983342215199,81,131072⟩)
private def q111_94 : Point := (66,⟨[383,563,16381,18541,1048573,33554167,35913727],[],21267648104216963702613351856422687641,125,35913728⟩)
private def q111_95 : Point := (66,⟨[137,383,16381,18541,1048573,33554167,36896767],[],5316912029998649204836444521357686939,123,36896768⟩)
private def q111_96 : Point := (67,⟨[137,383,563,16381,18541,1048573,33554167],[],81129641328445917831308045648671,107,33554168⟩)
private def q111_97 : Point := (67,⟨[137,383,563,18541,1048573,4194271,33548287],[],20769188179973667384460209399856621,115,33548288⟩)
private def q111_98 : Point := (68,⟨[137,383,563,16381,18541,1048573,4194271],[],10141205468289592414207100654023,104,4194272⟩)
private def q111_99 : Point := (68,⟨[137,383,16381,18541,131071,1048573,9224191],[],5192297874814049423894621281102211,113,9224192⟩)
private def q111_100 : Point := (68,⟨[137,563,16381,131071,524287,1568767,2373247],[],83076766269560921614502687955168671,117,2373248⟩)
private def q111_101 : Point := (69,⟨[137,383,563,16381,18541,131071,1048573],[],316912746442512934267370632423,99,1048574⟩)
private def q111_102 : Point := (69,⟨[137,563,16381,18541,131071,524287,1568767],[],649037509961638652721142947774413,110,1568768⟩)
private def q111_103 : Point := (73,⟨[73,127,137,383,563,16381],[],1152996132931594711,61,16382⟩)
private def q111_104 : Point := (73,⟨[127,137,383,563,8191,9343],[],73788359507720081611,67,9344⟩)
private def q111_105 : Point := (74,⟨[73,127,137,383,563,8191],[],576533259559409821,60,8192⟩)
private def q111_106 : Point := (69,⟨[127,751,48991,131071,149503,524287,841727],[],10384604320838442765382287479693263,114,841728⟩)
private def q111_107 : Point := (72,⟨[73,127,137,751,48991,131071],[1],4722417509709605678787,73,131072⟩)
private def q111_108 : Point := (72,⟨[137,751,48991,74167],[1],288231803392615869,59,74168⟩)
private def q111_109 : Point := (73,⟨[73,127,137,751,48991],[1],36029461205831997,56,48992⟩)
private def q111_110 : Point := (73,⟨[127,137,751,1531,28031],[],144115645248968573,58,28032⟩)
private def q111_111 : Point := (68,⟨[127,137,751,131071,149503,262111,293983],[],5070623135120445855122730288217,103,293984⟩)
private def q111_112 : Point := (71,⟨[73,127,137,751,8191,9187,131071],[],2417895147945556592816323,82,131072⟩)
private def q111_113 : Point := (62,⟨[127,137,6007,9343,16381,131071,1048573,1568767,12580093],[],11150372677069858567087646642580756672146059,144,12580094⟩)
private def q111_114 : Point := (62,⟨[127,6007,9343,16381,131071,1048573,1568767,6290047,35913727],[],1461501723009849176520195683868094081556759194031,161,35913728⟩)
private def q111_115 : Point := (62,⟨[127,137,6007,9343,131071,1048573,1568767,6290047,33548287],[],11417982188597809704887596671979192816218642547,154,33548288⟩)
private def q111_116 : Point := (63,⟨[127,137,6007,9343,16381,131071,1048573,1568767,6290047],[],5575186781710217298897070991543954465468761,143,6290048⟩)
private def q111_117 : Point := (63,⟨[127,137,6007,9343,16381,49141,1048573,1568767,4194271],[],1393796584705582500333173418599123247816883,141,4194272⟩)
private def q111_118 : Point := (62,⟨[127,383,6007,131071,1048573,1572511,5119963,33548287],[],2787593210713385038803459347508807305003527,142,33548288⟩)
private def q111_119 : Point := (62,⟨[127,383,16381,131071,1048573,1572511,5119963,49209343],[],11150372948630847305137695937999501681237549,144,49209344⟩)
private def q111_120 : Point := (63,⟨[127,137,383,6007,9343,16381,1048573,1572511,4194271],[],10889035834538557529186667950979193373657,134,4194272⟩)
private def q111_121 : Point := (63,⟨[127,383,6007,16381,131071,1048573,1572511,5119963],[],1361129537990895342007759369995307732501,131,5119964⟩)
private def q111_122 : Point := (63,⟨[127,6007,9343,16381,131071,1048573,1572511,6716287],[],43556147237676971297823009051566192510129,136,6716288⟩)
private def q111_123 : Point := (64,⟨[127,137,383,6007,9343,16381,131071,1048573,1572511],[],340282450959607348668702083151707139257,129,1572512⟩)
private def q111_124 : Point := (64,⟨[127,137,6007,9343,16381,49141,131071,1048573,1568767],[],43556153656724947887527861969149271283283,136,1568768⟩)
private def q111_125 : Point := (61,⟨[127,6007,16381,1568767,1572511,4194271,5119963,16777183],[],2854495584832236730710097244979226541287838279,152,16777184⟩)
private def q111_126 : Point := (65,⟨[127,137,6007,9343,16381,49141,131071,524287,1568767],[],21778097597614427181615700736352513361777,135,1568768⟩)
private def q111_127 : Point := (74,⟨[73,127,137,751,2297],[],563094394139033,50,2298⟩)
private def q111_128 : Point := (74,⟨[73,127,137,383,6007],[1],2252983090551477,52,6008⟩)
private def q111_129 : Point := (71,⟨[47,73,127,821,8191,48991,131071],[],4835713501695144072284339,83,131072⟩)
private def q111_130 : Point := (69,⟨[47,73,127,1531,52543,131071,524287,1048447],[],649037518044648400851954619954243,110,1048448⟩)
private def q111_131 : Point := (69,⟨[73,127,1531,8191,52543,131071,524287,770047],[],83076773662347178258500880355959379,117,770048⟩)
private def q111_132 : Point := (71,⟨[47,73,127,1531,8191,52543,131071],[],9671440348559348830899517,84,131072⟩)
private def q111_133 : Point := (72,⟨[47,821,1531,8191,74167],[],9223525812470511713,64,74168⟩)
private def q111_134 : Point := (72,⟨[47,73,127,821,8191,48991],[],36893847622244005709,66,48992⟩)
private def q111_135 : Point := (72,⟨[47,73,127,1531,8191,52543],[],73787797060824658627,67,52544⟩)
private def q111_136 : Point := (67,⟨[47,73,137,1523,97927,131071,1048447],[],2475881508096237686301785083,92,1048448⟩)
private def q111_137 : Point := (66,⟨[47,137,1523,8191,131071,149503,783421],[],316913038164365338168200010447,99,783422⟩)
private def q111_138 : Point := (66,⟨[47,137,1523,12241,131071,149503,524287,1048447],[],332307727649642831548415230620449173,119,1048448⟩)
private def q111_139 : Point := (66,⟨[137,1523,8191,12241,131071,149503,524287,770047],[],42535374471679078373495117425644785669,126,770048⟩)
private def q111_140 : Point := (67,⟨[47,137,1523,8191,131071,149503,391711],[],158456721344464484586453253477,98,391712⟩)
private def q111_141 : Point := (62,⟨[47,73,137,1523,131071,524221,6267367,16777183],[],1329228081099967614563790593170711567,121,16777184⟩)
private def q111_142 : Point := (63,⟨[47,73,137,1523,131071,524221,524287,6267367],[],41538380010259095387873284729724463,116,6267368⟩)
private def q111_143 : Point := (65,⟨[47,73,137,1523,131071,391711,524221,524287],[],2596152478736062610260294671552679,112,524288⟩)
private def q111_144 : Point := (68,⟨[47,137,1523,8191,12241,131071,149503],[],4951785183407128612223742187,93,149504⟩)
private def q111_145 : Point := (68,⟨[47,73,137,1523,12241,131071,262111],[],77371865829023431139865757,87,262112⟩)
private def q111_146 : Point := (69,⟨[47,73,137,1523,8191,97927],[],147575304461141320069,68,97928⟩)
private def q111_147 : Point := (69,⟨[47,137,1523,8191,12241,149503],[],37779411032243048517397,76,149504⟩)
private def q111_148 : Point := (70,⟨[47,73,137,1523,8191,12241],[],18447101431768877827,65,12242⟩)
private def q111_149 : Point := (72,⟨[47,73,137,3061,6091],[],2252300522821529,52,6092⟩)
private def q111_150 : Point := (75,⟨[73,127,137,383,751],[1],281669768770461,49,752⟩)
private def q111_151 : Point := (75,⟨[47,73,127,383,821],[],35212713519187,46,822⟩)
private def q111_152 : Point := (75,⟨[47,73,127,383,547],[1],70382537009727,47,548⟩)
private def q111_153 : Point := (75,⟨[47,73,137,383,1523],[],70464939899411,47,1524⟩)
private def q111_154 : Point := (75,⟨[47,73,137,383,761],[],35209336351577,46,762⟩)
private def q111_155 : Point := (73,⟨[73,547,563,6091],[],35191704651211,46,6092⟩)
private def q111_156 : Point := (74,⟨[73,127,563,1093],[1],4398549825819,43,1094⟩)
private def q111_157 : Point := (62,⟨[751,761,524221,10222111,16777183,33554167],[1],1329228003931415784043824973285156071,121,33554168⟩)
private def q111_158 : Point := (65,⟨[751,761,319441,524221,524287,4194271],[1],162259308204190930078581176368257,108,4194272⟩)
private def q111_159 : Point := (68,⟨[751,761,131071,262111,319441],[1],4835723814402564666862101,83,319442⟩)
private def q111_160 : Point := (69,⟨[751,761,131071,159721,196583],[],604466600343700988949431,80,196584⟩)
private def q111_161 : Point := (70,⟨[751,761,8191,131071,159721],[1],75558709401350902170861,77,159722⟩)
private def q111_162 : Point := (72,⟨[73,751,761,8191,52511],[],4611771616313747471,63,52512⟩)
private def q111_163 : Point := (72,⟨[73,547,751,8191,36527],[],2305866592860637669,62,36528⟩)
private def q111_164 : Point := (69,⟨[127,1093,6007,8191,9343,25161727],[1],1237940050553695476114274617,91,25161728⟩)
private def q111_165 : Point := (66,⟨[127,1093,6007,6143,16381,131071,524287,1793983],[],2658456688894618839644902665386369017,122,1793984⟩)
private def q111_166 : Point := (64,⟨[127,1093,6007,16381,131071,149503,524287,1179421],[],42535301391771812067912238730081019659,126,1179422⟩)
private def q111_167 : Point := (69,⟨[73,127,1093,6007,16381,36857],[],9444911464657087825849,74,36858⟩)
private def q111_168 : Point := (69,⟨[73,127,1093,6007,16381,24571],[1],18889566671033125726641,75,24572⟩)
private def q111_169 : Point := (64,⟨[1093,6007,131071,524287,786271,1048447,2373247],[1],680564911293079638586927702914483969063,130,2373248⟩)
private def q111_170 : Point := (64,⟨[1093,6007,18541,131071,524287,786271,2096893],[1],10633826148432593180408677354865062191,124,2096894⟩)
private def q111_171 : Point := (64,⟨[1093,6007,8191,131071,786271,1048573,2373247],[1],10633826740173119156585253509513902581,124,2373248⟩)
private def q111_172 : Point := (65,⟨[1093,6007,18541,131071,524287,786271,1048447],[1],5316915609831167838425678633423932389,123,1048448⟩)
private def q111_173 : Point := (65,⟨[1093,6007,18541,24571,131071,1048447,1048573],[1],332307331337585672349812063400680331,119,1048574⟩)
private def q111_174 : Point := (66,⟨[1093,6007,8191,18541,131071,524287,786271],[1],41538442820788361991159051135990117,116,786272⟩)
private def q111_175 : Point := (67,⟨[1093,6007,8191,18541,24571,131071,524287],[1],1298077989077036851778545877264217,111,524288⟩)
private def q111_176 : Point := (67,⟨[6007,8191,18541,24571,131071,419711],[],316913420942503410312311535319,99,419712⟩)
private def q111_177 : Point := (68,⟨[1093,6007,8191,18541,24571,131071],[1],2475892000139307005091764391,92,131072⟩)
private def q111_178 : Point := (68,⟨[1093,6007,18541,24571,262111],[1],604468125936702099960441,80,262112⟩)
private def q111_179 : Point := (65,⟨[127,1093,6007,8191,49141,131071,524287,1793983],[],10633826729159944445273297183234343569,124,1793984⟩)
private def q111_180 : Point := (66,⟨[127,1093,6007,8191,28031,49141,131071,524287],[],166153635260246280341260643686836433,118,524288⟩)
private def q111_181 : Point := (69,⟨[127,1093,6007,8191,24571,28031],[],1208962938331991351343199,81,28032⟩)
private def q111_182 : Point := (70,⟨[127,1093,6007,6143,8191,9343],[1],302231469666265408164153,79,9344⟩)
private def q111_183 : Point := (70,⟨[73,127,1093,6007,6143,16381],[1],4722583861469068875453,73,16382⟩)
private def q111_184 : Point := (71,⟨[73,127,1093,6007,6143,8191],[1],2361436078950805393983,72,8192⟩)
private def q111_185 : Point := (73,⟨[73,127,751,1093,6143],[1],36043053244377609,56,6144⟩)
private def q111_186 : Point := (74,⟨[73,547,751,761],[1],17594995426311,45,762⟩)
private def q111_187 : Point := (75,⟨[73,127,547,751],[1,1],8809058156931,44,752⟩)
private def q111_188 : Point := (75,⟨[73,127,547,563],[1],2201287058301,42,564⟩)
private def q111_189 : Point := (76,⟨[47,73,127,137,383],[1],17627801773917,45,384⟩)
private def q111_190 : Point := (70,⟨[281,367,4583,8191,18541,131071,524287],[],1267655212957957521842440777619,101,524288⟩)
private def q111_191 : Point := (72,⟨[281,367,4583,8191,18541],[],18446987121671417747,65,18542⟩)
private def q111_192 : Point := (68,⟨[127,191,281,367,6143,9343,131071,524221,524287],[],1329228292270011440686951390096404859,121,524288⟩)
private def q111_193 : Point := (69,⟨[127,191,281,367,6143,9343,131071,262111,524287],[],664615413947905499264427628442124169,120,524288⟩)
private def q111_194 : Point := (66,⟨[191,281,6143,9343,131071,745741,1048447,1048573],[],85070593049452298079615211119970715023,127,1048574⟩)
private def q111_195 : Point := (67,⟨[191,281,6143,9343,131071,524287,745741,1048447],[],42535337089662042607684176678644296837,126,1048448⟩)
private def q111_196 : Point := (67,⟨[281,367,6143,9343,131071,388111,1048447,1048573],[],85070716083494514308353640594453568821,127,1048574⟩)
private def q111_197 : Point := (68,⟨[281,367,6143,8191,9343,131071,524287,776221],[],664615380915883705131680725613870117,120,776222⟩)
private def q111_198 : Point := (70,⟨[127,191,281,367,6143,9343,131071,262111],[],1267655719001053810726620397687,101,262112⟩)
private def q111_199 : Point := (70,⟨[191,281,6143,8191,9343,131071,372871],[],316914288903063187722924411793,99,372872⟩)
private def q111_200 : Point := (70,⟨[281,367,6143,8191,9343,131071,388111],[],633828644554564092875878080281,100,388112⟩)
private def q111_201 : Point := (69,⟨[127,191,281,367,16381,24571,131071,149503],[],5070635099321597767364206095449,103,149504⟩)
private def q111_202 : Point := (70,⟨[127,191,367,16381,24571,82051],[],75558511967254598025283,77,82052⟩)
private def q111_203 : Point := (71,⟨[73,127,191,281,367,16381,24571],[],18889858209946174565729,75,24572⟩)
private def q111_204 : Point := (69,⟨[191,281,367,18541,49141,262111],[],1208930309169584830248359,81,262112⟩)
private def q111_205 : Point := (72,⟨[127,191,281,367,6143,8191,9343],[],302236134264225231934057,79,9344⟩)
private def q111_206 : Point := (73,⟨[73,127,191,281,367,6143,8191],[],2361472525022845117327,72,8192⟩)
private def q111_207 : Point := (71,⟨[127,191,281,9343,11743,16381],[1],9445035752571215137983,74,16382⟩)
private def q111_208 : Point := (73,⟨[127,191,281,367,8191,9343],[1],147600260913670144197,68,9344⟩)
private def q111_209 : Point := (74,⟨[73,127,281,367,4583],[],1126112931945527,51,4584⟩)
private def q111_210 : Point := (74,⟨[73,127,191,281,367,8191],[1],1153250459884182867,61,8192⟩)
private def q111_211 : Point := (69,⟨[191,761,1471,8191,9343,131071,143743],[],79228313671915720870408352633,97,143744⟩)
private def q111_212 : Point := (70,⟨[191,761,1471,8191,9343,143743],[],604468674778675075878023,80,143744⟩)
private def q111_213 : Point := (75,⟨[23,73,191,281,761],[],17624149307393,45,762⟩)
private def q111_214 : Point := (71,⟨[191,367,383,751,74167,4194271],[1],4835704126934836428313947,83,4194272⟩)
private def q111_215 : Point := (72,⟨[191,367,383,751,74167,131071],[1],151115789995800449111547,78,131072⟩)
private def q111_216 : Point := (67,⟨[127,98047,573763,38273023,67108351,384826657],[1],5444517891864414755178877001994652062057,133,384826658⟩)
private def q111_217 : Point := (68,⟨[127,367,98047,524287,573763,38273023,67108351],[1],2722258953006194837694644720091026967129,132,67108352⟩)
private def q111_218 : Point := (68,⟨[73,127,367,98047,524287,67108351,73441663],[1],664614010514305194153201679249619979,120,73441664⟩)
private def q111_219 : Point := (69,⟨[73,367,98047,524287,573763,33292033],[1],20282409958016870967559783612191,105,33292034⟩)
private def q111_220 : Point := (69,⟨[73,127,367,98047,524287,573763,67108351],[1],5192297027842619673698340070149279,113,67108352⟩)
private def q111_221 : Point := (69,⟨[127,367,98047,131071,524287,573763,38273023],[1],5316912096818992968125155960203090009,123,38273024⟩)
private def q111_222 : Point := (67,⟨[73,191,367,98047,780287,4194271,6152191,16777183],[],43556145067000341025377242956494273754919,136,16777184⟩)
private def q111_223 : Point := (68,⟨[73,191,367,98047,524287,780287,4194271,6152191],[],1361129614473562563820872584982324702791,131,6152192⟩)
private def q111_224 : Point := (65,⟨[73,127,191,367,98047,786431,16777183,33554167,49217527],[],356811926077789289969289568229339195051466761,149,49217528⟩)
private def q111_225 : Point := (66,⟨[73,127,191,367,98047,786431,6152191,16777183,33554167],[],44601491665935197630824757978076113652416513,146,33554168⟩)
private def q111_226 : Point := (65,⟨[73,127,98047,524287,786431,17944831,33554167,49217527],[],2854495419693212334636758384524281727132932967,152,49217528⟩)
private def q111_227 : Point := (67,⟨[73,127,191,367,98047,786431,4194271,6152191,16777183],[],5575186624396716130733836678748820654228569,143,16777184⟩)
private def q111_228 : Point := (67,⟨[73,127,191,367,98047,524287,786431,6152191,33554167],[],1393796697637390434393677406156420383474657,141,33554168⟩)
private def q111_229 : Point := (70,⟨[73,127,191,367,751,98047,131071,524287,786431],[],664614342707971594102608302623609001,120,786432⟩)
private def q111_230 : Point := (70,⟨[73,127,367,98047,131071,524287,573763],[1],10141205283622004111698633920159,104,573764⟩)
private def q111_231 : Point := (70,⟨[73,127,191,367,751,98047,131071,1048573],[1],5070606643541267138777246771727,103,1048574⟩)
private def q111_232 : Point := (71,⟨[73,127,191,367,751,98047,131071,524287],[1],2535305739631213396099371601413,102,524288⟩)
private def q111_233 : Point := (71,⟨[127,191,367,751,98047,149503,524287],[1],39614189443500954816295251933,96,524288⟩)
private def q111_234 : Point := (72,⟨[73,127,191,367,751,98047,131071],[1],4835721159653421496431099,83,131072⟩)
private def q111_235 : Point := (72,⟨[127,191,367,751,98047,149503],[1],75558214190893451137059,77,149504⟩)
private def q111_236 : Point := (72,⟨[127,367,751,98047,223087],[1],590299850720180170221,70,223088⟩)
private def q111_237 : Point := (72,⟨[73,127,191,367,98047,288383],[],4722403598721536198759,73,288384⟩)
private def q111_238 : Point := (69,⟨[191,367,131071,149503,190753,524287,25100287],[1],2658456040779866537672008423678413267,122,25100288⟩)
private def q111_239 : Point := (68,⟨[127,191,367,131071,149503,288383,1048573,1568767],[],21267653079207973041013424328802761587,125,1568768⟩)
private def q111_240 : Point := (69,⟨[127,191,367,383,131071,149503,524287,1153531],[],10384603750781791309503705261367829,114,1153532⟩)
private def q111_241 : Point := (67,⟨[191,383,751,149503,745741,1048573,4194271],[1],20769189215832212138097260957127717,115,4194272⟩)
private def q111_242 : Point := (68,⟨[191,131071,149503,524287,745741,1150531],[1],1298074745181271470042078717049461,111,1150532⟩)
private def q111_243 : Point := (68,⟨[191,383,751,131071,149503,745741,1048573],[1],649037317738492309426965041341317,110,1048574⟩)
private def q111_244 : Point := (68,⟨[191,751,131071,149503,524287,745741,1568767],[1],1329228847075058875321803392290045527,121,1568768⟩)
private def q111_245 : Point := (69,⟨[191,383,751,131071,149503,524287,745741],[1],324518968355241759450734684785623,109,745742⟩)
private def q111_246 : Point := (63,⟨[367,149503,776221,1048573,25100287,33554167,196870111],[1],5708990807843995660377491074792945488863308317,153,196870112⟩)
private def q111_247 : Point := (63,⟨[367,149503,1048573,6152191,25100287,33554167,99356287],[1],22835963117531921770085858418877692827981045919,155,99356288⟩)
private def q111_248 : Point := (64,⟨[367,149503,776221,1048573,4194271,25100287,49217527],[1],178405965343444228990393528039404216460096797,148,49217528⟩)
private def q111_249 : Point := (65,⟨[367,149503,776221,1048573,4194271,6152191,25100287],[1],22300746121036302669100748391162974642506101,145,25100288⟩)
private def q111_250 : Point := (66,⟨[367,383,149503,776221,1048573,4194271,6152191],[1],340282394554169995038924719618362104309,129,6152192⟩)
private def q111_251 : Point := (68,⟨[367,383,751,131071,149503,776221,1048573],[1],1298074840527466353993589754774949,111,1048574⟩)
private def q111_252 : Point := (67,⟨[367,383,751,149503,388111,786431,1048573,4194271],[],5444519288901290158628400627611449757843,133,4194272⟩)
private def q111_253 : Point := (68,⟨[367,751,131071,149503,388111,524287,786431,1568767],[],348449427758472923400790821171851310290833,139,1568768⟩)
private def q111_254 : Point := (69,⟨[367,383,751,131071,149503,524287,776221],[1],649038039235822162440037261842231,110,776222⟩)
private def q111_255 : Point := (69,⟨[383,131071,149503,388111,524287,551233],[1],649037697957957230757017392834029,110,551234⟩)
private def q111_256 : Point := (69,⟨[367,383,751,131071,149503,388111,524287,786431],[],85070715301568129405133384695636160017,127,786432⟩)
private def q111_257 : Point := (71,⟨[191,367,383,751,131071,149503,195071],[],19807081861790705789905188511,95,195072⟩)
private def q111_258 : Point := (71,⟨[367,383,751,131071,149503,388111],[1],618972886402788283865221683,90,388112⟩)
private def q111_259 : Point := (71,⟨[191,383,751,131071,149503,372871],[1],309486410609404562580535899,89,372872⟩)
private def q111_260 : Point := (71,⟨[127,191,367,383,131071,149503,288383],[],4951778679058691851436979631,93,288384⟩)
private def q111_261 : Point := (71,⟨[191,367,383,131071,149503,190753],[1],77371404544264282077508269,87,190754⟩)
private def q111_262 : Point := (72,⟨[127,367,383,751,131071,223087],[1],302234300223609427518099,79,223088⟩)
private def q111_263 : Point := (72,⟨[127,191,367,383,751,131071,149503],[1],38685905077342397926672221,86,149504⟩)
private def q111_264 : Point := (72,⟨[73,191,367,383,131071,190753],[1],37779258822440302814379,76,190754⟩)
private def q111_265 : Point := (72,⟨[73,191,367,383,751,131071,195071],[],9671491380846682157970601,84,195072⟩)
private def q111_266 : Point := (73,⟨[73,127,191,367,383,751,131071],[1],18889728437864090009211,75,131072⟩)
private def q111_267 : Point := (73,⟨[73,127,191,367,751,98047],[1],36893906048274763269,66,98048⟩)
private def q111_268 : Point := (73,⟨[191,367,383,751,74167],[1],1152930777943255557,61,74168⟩)
private def q111_269 : Point := (73,⟨[73,191,367,383,751,48767],[],18446762904890262487,65,48768⟩)
private def q111_270 : Point := (62,⟨[127,3061,73327,524287,770047,1048447,4194271,1755763231,2147483647],[],49039857308872635242914305897480919172832672009903534533,186,2147483648⟩)
private def q111_271 : Point := (63,⟨[127,367,3061,8191,73327,149503,770047,4194271,2147477503],[],22835963099460979786920220706249793731332529333,155,2147477504⟩)
private def q111_272 : Point := (65,⟨[127,367,3061,73327,131071,149503,524287,770047,1048447],[],22300750539099905157547141017691789850987669,145,1048448⟩)
private def q111_273 : Point := (67,⟨[47,127,367,3061,8191,73327,131071,149503,524287],[],10633850464650769293909737782698769957,124,524288⟩)
private def q111_274 : Point := (67,⟨[47,73,3061,73327,131071,262111,372871],[],2535312840024388281333407007499,102,372872⟩)
private def q111_275 : Point := (69,⟨[47,73,127,367,3061,8191,73327,131071],[],9903630125608756047517327501,94,131072⟩)
private def q111_276 : Point := (70,⟨[47,73,127,367,3061,8191,73327],[],75559277991384486633331,77,73328⟩)
private def q111_277 : Point := (71,⟨[47,73,127,367,3061,4583,8191],[],4722519277135504005899,73,8192⟩)
private def q111_278 : Point := (67,⟨[47,73,367,6121,24571,524287,776221],[],19807040717190483158985375073,95,776222⟩)
private def q111_279 : Point := (68,⟨[73,127,191,367,6121,24571,524287,770047],[],10141230872102167199181094156741,104,770048⟩)
private def q111_280 : Point := (69,⟨[47,73,367,6121,24571,388111],[],18889526380074586280389,75,388112⟩)
private def q111_281 : Point := (70,⟨[47,73,127,191,367,6121,24571],[],1180598440656073235243,71,24572⟩)
private def q111_282 : Point := (67,⟨[47,73,6121,8191,524287,9388031,763576831],[],166153499719715270055694083348845759,118,763576832⟩)
private def q111_283 : Point := (66,⟨[47,191,8191,524287,12535807,38273023,763576831],[1],10889035764372145446088692281768163033549,134,763576832⟩)
private def q111_284 : Point := (67,⟨[47,127,8191,11743,524287,12535807,57110527],[1],166153501472108944634354600234080941,118,57110528⟩)
private def q111_285 : Point := (67,⟨[47,127,191,8191,11743,524287,12535807,38273023],[1],21267648005142009350234303023306438419,125,38273024⟩)
private def q111_286 : Point := (67,⟨[73,127,191,11743,524287,12535807,98554111],[1],10384593918470613763418670752108667,114,98554112⟩)
private def q111_287 : Point := (67,⟨[47,127,191,6121,8191,11743,16777183,38273023],[1],332307006781888302029706698429213013,119,38273024⟩)
private def q111_288 : Point := (67,⟨[47,73,191,6121,11743,16777183,24966167],[],5070602449861662585827370705751,103,24966168⟩)
private def q111_289 : Point := (67,⟨[47,127,191,6121,8191,16777183,41147471],[],10141205059461252550062936996169,104,41147472⟩)
private def q111_290 : Point := (68,⟨[47,73,127,191,6121,8191,11743,16777183],[1],633825331620077307407062906563,100,16777184⟩)
private def q111_291 : Point := (68,⟨[47,73,127,191,8191,11743,524287,12535807],[1],40564820405625306434955611442069,106,12535808⟩)
private def q111_292 : Point := (66,⟨[47,191,6121,1714477,532610821],[1],38685626259780649660849419,86,532610822⟩)
private def q111_293 : Point := (67,⟨[47,127,191,6121,1714477,2096893],[1],19342813166207298438984429,85,2096894⟩)
private def q111_294 : Point := (69,⟨[47,73,127,191,6121,8191,11743,524287],[1],19807042793721417431551339107,95,524288⟩)
private def q111_295 : Point := (69,⟨[47,73,127,191,6121,11743,1048447],[1],4835708418193191763575837,83,1048448⟩)
private def q111_296 : Point := (69,⟨[73,127,191,6121,8191,11743,770047],[1],618970464089113946357454861,90,770048⟩)
private def q111_297 : Point := (68,⟨[73,127,191,367,12241,262111,770047],[1],1237940493640552270370407269,91,770048⟩)
private def q111_298 : Point := (64,⟨[47,191,12241,2096893,38273023,1527277567],[1],10384593722368928432218686641298711,114,1527277568⟩)
private def q111_299 : Point := (65,⟨[47,191,12241,745741,2096893,38273023],[1],5070602406820480103320469706453,103,38273024⟩)
private def q111_300 : Point := (67,⟨[47,73,191,12241,745741,1048447],[1],4835705716567853763043137,83,1048448⟩)
private def q111_301 : Point := (68,⟨[47,73,191,8191,12241,745741],[1],37778986943934495661761,76,745742⟩)
private def q111_302 : Point := (68,⟨[73,191,8191,12241,372871,770047],[1],309485474144006524201357491,89,770048⟩)
private def q111_303 : Point := (65,⟨[47,367,388111,524287,1048447,38273023,100278271],[1],10889035817643720123372688925951338221453,134,100278272⟩)
private def q111_304 : Point := (66,⟨[47,367,12241,388111,524287,1048447,38273023],[1],1329228018338856062149347241363688163,121,38273024⟩)
private def q111_305 : Point := (64,⟨[367,12241,388111,1048573,38273023,197108221],[1],10633823986082102265638581678167012213,124,197108222⟩)
private def q111_306 : Point := (65,⟨[47,367,8191,388111,1048573,38273023,100278271],[1],170141184670183118838292124493593033511,128,100278272⟩)
private def q111_307 : Point := (65,⟨[47,12241,388111,1048573,38273023,96195103],[1],664614002336578712935550181312173319,120,96195104⟩)
private def q111_308 : Point := (66,⟨[47,73,8191,12241,388111,1048573,36077567],[],1298074234743885658678062860985077,111,36077568⟩)
private def q111_309 : Point := (66,⟨[47,367,8191,12241,388111,1048573,38273023],[1],20769187788924996101094861277834281,115,38273024⟩)
private def q111_310 : Point := (66,⟨[47,73,367,8191,388111,1048573,37604351],[],40564819881397585033981678921547,106,37604352⟩)
private def q111_311 : Point := (66,⟨[47,73,367,8191,524287,1566847,3104887],[1],20282410345782968290709536290771,105,3104888⟩)
private def q111_312 : Point := (67,⟨[47,73,367,12241,388111,524287,1048447],[1],2535301309717199306072644134213,102,1048448⟩)
private def q111_313 : Point := (67,⟨[47,73,367,8191,12241,388111,1048573],[1],39614082968871434989076375631,96,1048574⟩)
private def q111_314 : Point := (67,⟨[47,73,367,8191,388111,524287,1566847],[1],2535302109774743366272450121163,102,1566848⟩)
private def q111_315 : Point := (66,⟨[73,367,388111,770047,1048447,1566847],[1],10141204939754540080865592269733,104,1566848⟩)
private def q111_316 : Point := (68,⟨[73,367,8191,12241,388111,770047],[1],618971013471794968911919947,90,770048⟩)
private def q111_317 : Point := (68,⟨[47,73,367,8191,388111,391711],[1],1208926244356466106940437,81,391712⟩)
private def q111_318 : Point := (68,⟨[47,73,367,12241,388111,1048447],[1],4835712710246867280845499,83,1048448⟩)
private def q111_319 : Point := (68,⟨[47,73,367,8191,12241,388111,524287],[1],19807060373956508546489262789,95,524288⟩)
private def q111_320 : Point := (65,⟨[47,73,127,191,367,1048447,16777183,300834047],[],41538375028068425757615558053021431,116,300834048⟩)
private def q111_321 : Point := (65,⟨[47,191,367,391711,1048447,16777183,303792127],[1],5316912003764852559019351506789791133,123,303792128⟩)
private def q111_322 : Point := (65,⟨[47,73,191,391711,1048447,16777183,381820927],[1],1329228001835379168117340113041737227,121,381820928⟩)
private def q111_323 : Point := (65,⟨[47,127,191,367,1048447,16777183,171569417],[],324518554094043187640628814921417,109,171569418⟩)
private def q111_324 : Point := (65,⟨[127,367,391711,1048447,16777183,335524351],[1],83076750084688853949325313369382579,117,335524352⟩)
private def q111_325 : Point := (65,⟨[47,73,191,391711,1048447,16777183,143182847],[],166153499504154395231749033539849049,118,143182848⟩)
private def q111_326 : Point := (65,⟨[73,191,367,391711,1048447,16777183,146694143],[],1329227996255444932306631121946479641,121,146694144⟩)
private def q111_327 : Point := (64,⟨[47,73,127,524287,1048447,143558647,300834047],[],2658455993588698932272596314146874209,122,300834048⟩)
private def q111_328 : Point := (64,⟨[47,73,127,391711,524287,143558647,402603647],[],1329227997911245775063433950690679617,121,402603648⟩)
private def q111_329 : Point := (65,⟨[47,73,127,391711,524287,1048447,143558647],[1],10384593759475198438487558971117251,114,143558648⟩)
private def q111_330 : Point := (66,⟨[47,73,127,191,367,391711,1048447,16777183],[1],162259277992757027816815041488709,108,16777184⟩)
private def q111_331 : Point := (66,⟨[127,191,391711,524287,1048447,20146831],[1],81129639805173169490656896001203,107,20146832⟩)
private def q111_332 : Point := (64,⟨[73,127,391711,1048573,17944831,98554111,2147483647],[1],11150372605415174165422148642188417693076721,144,2147483648⟩)
private def q111_333 : Point := (64,⟨[73,127,391711,17944831,98554111,2147477503],[1],10633823972144278822039757429930330373,124,2147477504⟩)
private def q111_334 : Point := (64,⟨[47,73,127,8191,1048573,143558647,300834047],[],41538374904584160999618503565752483,116,300834048⟩)
private def q111_335 : Point := (64,⟨[47,8191,391711,1048573,143558647,303792127],[1],5316911987958866669484131516252269569,123,303792128⟩)
private def q111_336 : Point := (64,⟨[47,127,8191,391711,143558647,612366631],[1],1298074217963406521178380991657843,111,612366632⟩)
private def q111_337 : Point := (65,⟨[47,73,127,8191,391711,1048573,143558647],[1],162259277510396617002478748526537,108,143558648⟩)
private def q111_338 : Point := (66,⟨[47,73,127,8191,391711,1048573,17944831],[1],20282409830082670221050548932801,105,17944832⟩)
private def q111_339 : Point := (66,⟨[47,73,127,191,8191,391711,1048573,36077567],[],2596148530964280368235686625606229,112,36077568⟩)
private def q111_340 : Point := (66,⟨[47,73,191,367,391711,1048573,24966167],[],633825317123486797942858150099,100,24966168⟩)
private def q111_341 : Point := (66,⟨[47,127,191,367,8191,391711,1048573,38273023],[1],41538376561474138580216421866550537,116,38273024⟩)
private def q111_342 : Point := (66,⟨[127,191,8191,391711,1048573,20146831],[1],1267650622101117036134628196761,101,20146832⟩)
private def q111_343 : Point := (66,⟨[47,73,127,191,391711,1048573,18036581],[],158456326842439030019487803017,98,18036582⟩)
private def q111_344 : Point := (67,⟨[47,73,127,191,367,8191,391711,1048573],[1],79228167813857089792875749487,97,1048574⟩)
private def q111_345 : Point := (67,⟨[47,73,127,191,367,391711,524287,1048447],[1],5070602739505708666526109160101,103,1048448⟩)
private def q111_346 : Point := (67,⟨[73,127,191,367,8191,770047,783421],[1],2475880952170442688416299809,92,783422⟩)
private def q111_347 : Point := (63,⟨[47,73,127,2096893,17944831,200555743],[1],2535301201746838056475948420863,102,200555744⟩)
private def q111_348 : Point := (64,⟨[127,191,2096893,6267367,20146831],[1],4951760214511948207530070767,93,20146832⟩)
private def q111_349 : Point := (64,⟨[47,73,127,191,2096893,6267367,36077567],[],10141205141590752568359346239763,104,36077568⟩)
private def q111_350 : Point := (65,⟨[47,73,127,191,367,2096893,6267367],[1],309485028768470406492866889,89,6267368⟩)
private def q111_351 : Point := (66,⟨[47,73,127,191,367,783421,2096893],[1],38685634768607591405617107,86,2096894⟩)
private def q111_352 : Point := (67,⟨[47,73,127,191,367,783421,1048447],[1],19342826608817103870557553,85,1048448⟩)
private def q111_353 : Point := (68,⟨[47,73,127,191,367,8191,783421],[1],151115977014404064109809,78,783422⟩)
private def q111_354 : Point := (68,⟨[73,127,191,367,8191,391711,770047],[1],1237942056257920423274634219,91,770048⟩)
private def q111_355 : Point := (68,⟨[47,73,127,191,367,8191,391711,524287],[1],39614121685971021603872546853,96,524288⟩)
private def q111_356 : Point := (66,⟨[73,191,367,8191,12241,770047,780287,1048573],[],83076753025518645322719051041823419,117,1048574⟩)
private def q111_357 : Point := (66,⟨[73,127,191,367,8191,12241,770047,786431,1048573],[],10633824493735869016776507600144272069,124,1048574⟩)
private def q111_358 : Point := (66,⟨[73,127,191,367,524287,770047,1048447,1566847],[1],332307225855335564021052025654301877,119,1566848⟩)
private def q111_359 : Point := (67,⟨[73,127,191,367,12241,524287,770047,1048447],[1],2596151858921236495447033338950331,112,1048448⟩)
private def q111_360 : Point := (67,⟨[73,127,191,367,8191,12241,524287,770047,786431],[],5316917317485094084244687628001903511,123,786432⟩)
private def q111_361 : Point := (67,⟨[73,191,367,8191,12241,524287,770047,780287],[],41538416126955485216873220189309161,116,780288⟩)
private def q111_362 : Point := (66,⟨[73,127,191,367,12241,1048447,1048573,1155071],[],2596150506838760633460579924562619,112,1155072⟩)
private def q111_363 : Point := (66,⟨[47,73,127,191,367,1048447,1048573,1566847],[1],40564860898796147039731231791183,106,1566848⟩)
private def q111_364 : Point := (67,⟨[47,73,127,191,367,12241,1048447,1048573],[1],316913178033441450194786094849,99,1048574⟩)
private def q111_365 : Point := (68,⟨[47,127,367,8191,12241,524287,892351],[1],79228356847833673817364228051,97,892352⟩)
private def q111_366 : Point := (68,⟨[47,73,127,191,367,8191,12241,524287,786431],[],324519300668400009297484852893511,109,786432⟩)
private def q111_367 : Point := (68,⟨[73,127,191,367,8191,12241,524287,770047],[1],20282455743040752784076496074043,105,770048⟩)
private def q111_368 : Point := (68,⟨[47,73,127,191,367,12241,524287,1048447],[1],158456740133132283206103740331,98,1048448⟩)
private def q111_369 : Point := (69,⟨[47,73,127,191,367,8191,12241,524287],[1],1237944463030068789114944043,91,524288⟩)
private def q111_370 : Point := (69,⟨[47,73,191,8191,12241,372871],[1],18889518801798210547491,75,372872⟩)
private def q111_371 : Point := (69,⟨[47,73,367,8191,12241,388111],[1],37779041582103902149947,76,388112⟩)
private def q111_372 : Point := (69,⟨[47,73,127,191,367,8191,391711],[1],75558084953414869344219,77,391712⟩)
private def q111_373 : Point := (69,⟨[47,127,367,8191,12241,223087],[1],37778969576568505303101,76,223088⟩)
private def q111_374 : Point := (69,⟨[73,127,191,367,8191,12241,288767],[],4835713036061577204558743,83,288768⟩)
private def q111_375 : Point := (69,⟨[47,73,127,191,367,12241,262111],[1],75557989578695789617269,77,262112⟩)
private def q111_376 : Point := (69,⟨[47,73,127,191,367,12241,196583],[],18889473372411884545519,75,196584⟩)
private def q111_377 : Point := (69,⟨[73,127,191,367,8191,12241,770047],[1],38685788018853705668987589,86,770048⟩)
private def q111_378 : Point := (67,⟨[191,367,6121,13723,131071,195071,1048447],[],40564843258315587988029239816189,106,1048448⟩)
private def q111_379 : Point := (66,⟨[367,6121,13723,262111,388111,4194271],[1],10141205236375327097300219964921,104,4194272⟩)
private def q111_380 : Point := (65,⟨[191,367,13723,262111,524287,1554733,4194271],[1],664614043672094595284287697163528051,120,4194272⟩)
private def q111_381 : Point := (66,⟨[127,191,367,13723,131071,262111,524287,2350463],[],1329228693697604906023853388419088149,121,2350464⟩)
private def q111_382 : Point := (67,⟨[127,191,367,6121,13723,131071,524221],[1],39614118900782457432856914597,96,524222⟩)
private def q111_383 : Point := (67,⟨[127,191,367,6121,13723,131071,262111,524287],[1],10384603587620447073328114406199849,114,524288⟩)
private def q111_384 : Point := (67,⟨[367,6121,13723,131071,262111,388111],[1],316912739195190415204510421721,99,388112⟩)
private def q111_385 : Point := (64,⟨[191,6121,13723,131071,372871,1048447,6291437],[],1329228018868595058016350761935186079,121,6291438⟩)
private def q111_386 : Point := (66,⟨[191,6121,13723,131071,372871,524287,1048447],[1],332307374449696832622921516303531087,119,1048448⟩)
private def q111_387 : Point := (67,⟨[191,6121,8191,13723,131071,372871,524287],[1],2596153839075763253664086157948111,112,524288⟩)
private def q111_388 : Point := (62,⟨[367,6121,13723,1048447,1048573,33554167,198712831],[1],174224573321250709571130006135470449678797,138,198712832⟩)
private def q111_389 : Point := (63,⟨[367,13723,131071,388111,1048447,6291437,12535807],[],5444518104330204084679559931962592746881,133,12535808⟩)
private def q111_390 : Point := (64,⟨[367,6121,13723,388111,1048447,1048573,4194271],[1],42535297702723202841452879085917553141,126,4194272⟩)
private def q111_391 : Point := (64,⟨[367,6121,13723,131071,388111,1048447,6291437],[],2658456317698986527339132322597422743,122,6291438⟩)
private def q111_392 : Point := (64,⟨[367,6121,13723,131071,388111,1048573,6290681],[],2658456317648205236030495914973975281,122,6290682⟩)
private def q111_393 : Point := (62,⟨[367,6121,13723,524287,2096893,4194271,6209773],[1],680564758936493500322515531043815459743,130,6209774⟩)
private def q111_394 : Point := (63,⟨[367,6121,13723,524287,2096893,3104887,4194271],[1],340282434266124139277856739632195742317,129,4194272⟩)
private def q111_395 : Point := (64,⟨[367,6121,13723,131071,524287,2096893,3104887],[1],10633828606138029006539625293723635917,124,3104888⟩)
private def q111_396 : Point := (65,⟨[367,6121,13723,131071,388111,524287,2096893],[1],1329229003875772798094455776449311701,121,2096894⟩)
private def q111_397 : Point := (65,⟨[367,6121,13723,131071,388111,1048447,1048573],[1],1329228370125257266312088635824985941,121,1048574⟩)
private def q111_398 : Point := (66,⟨[367,6121,13723,131071,388111,524287,1048447],[1],664614818889920641083611741491316679,120,1048448⟩)
private def q111_399 : Point := (66,⟨[367,8191,13723,131071,388111,524287,783487],[1],664614604516219977461551759049889489,120,783488⟩)
private def q111_400 : Point := (66,⟨[367,6121,8191,131071,388111,524287,658703],[],83076805477452508772506811016817369,117,658704⟩)
private def q111_401 : Point := (66,⟨[367,6121,8191,13723,131071,388111,524287,786431],[],1361130716552681410640251681482980081299,131,786432⟩)
private def q111_402 : Point := (67,⟨[367,6121,8191,13723,131071,388111,524287],[1],5192308224953040040284214437692487,113,524288⟩)
private def q111_403 : Point := (67,⟨[367,6121,8191,131071,388111,658703],[],158456733578083203994199381287,98,658704⟩)
private def q111_404 : Point := (67,⟨[367,6121,8191,13723,131071,776221],[1],19807096249755793374450631611,95,776222⟩)
private def q111_405 : Point := (67,⟨[127,191,367,6121,8191,131071,524287,658703],[],5192313720730836037357090406700503,113,658704⟩)
private def q111_406 : Point := (67,⟨[127,191,367,8191,13723,131071,524287,783487],[1],41538519809410060506620170567886943,116,783488⟩)
private def q111_407 : Point := (67,⟨[191,367,6121,8191,13723,131071,524287,780287],[],664616313471722570774366548667999363,120,780288⟩)
private def q111_408 : Point := (68,⟨[127,191,367,6121,13723,131071,262111],[1],19807097234187471887207034327,95,262112⟩)
private def q111_409 : Point := (68,⟨[191,6121,8191,13723,131071,372871],[1],4951779920302741158304680753,93,372872⟩)
private def q111_410 : Point := (68,⟨[127,191,367,6121,8191,13723,131071,524287],[1],324520100210212779996377813602569,109,524288⟩)
private def q111_411 : Point := (68,⟨[191,367,6121,8191,13723,131071,195071],[],316913140224410944196461531517,99,195072⟩)
private def q111_412 : Point := (68,⟨[367,6121,13723,262111,388111],[1],2417870766189244113530151,82,388112⟩)
private def q111_413 : Point := (69,⟨[127,191,367,6121,8191,13723,131071],[1],618974150055623694648880887,90,131072⟩)
private def q111_414 : Point := (69,⟨[127,191,367,6121,13723,262111],[1],151117312252042571485737,78,262112⟩)
private def q111_415 : Point := (65,⟨[191,367,16381,74167,131071,524287,770047,783487],[1],2722260380742443077413465300223322825697,132,783488⟩)
private def q111_416 : Point := (65,⟨[47,191,367,16381,74167,131071,783487,1048573],[1],332307290011184071045829780671986963,119,1048574⟩)
private def q111_417 : Point := (66,⟨[191,367,6121,16381,74167,131071,524287,770047],[1],21267686369428585384119737918646970551,125,770048⟩)
private def q111_418 : Point := (66,⟨[47,191,367,16381,74167,131071,524287,783487],[1],166153803462509203514113903580555697,118,783488⟩)
private def q111_419 : Point := (67,⟨[47,191,367,6121,16381,131071,445001],[],4951773854122772924904327373,93,445002⟩)
private def q111_420 : Point := (67,⟨[47,191,367,6121,16381,74167,131071,524287],[1],1298078246344890004186273931560551,111,524288⟩)
private def q111_421 : Point := (67,⟨[191,367,6121,16381,74167,131071,288767],[],5070610261718557292254237888451,103,288768⟩)
private def q111_422 : Point := (64,⟨[367,6121,16381,131071,144383,149503,524287,3104887],[],43556146252159662070758120864687727838269,136,3104888⟩)
private def q111_423 : Point := (62,⟨[127,191,367,6121,16381,149503,1155061,4194271,16777183],[],2787593369517841174280031891583782394340377,142,16777184⟩)
private def q111_424 : Point := (64,⟨[127,191,367,6121,16381,131071,149503,524287,1155061],[],2722259961221679245701484408721918740953,132,1155062⟩)
private def q111_425 : Point := (66,⟨[127,191,367,6121,16381,131071,144383,149503,524287],[],340283378956669573755946589300908604459,129,524288⟩)
private def q111_426 : Point := (67,⟨[127,191,367,6121,16381,131071,144383,149503],[],649040275567903788871260567782357,110,149504⟩)
private def q111_427 : Point := (67,⟨[127,367,6121,16381,131071,144383,223087],[],5070638340011141016796661885083,103,223088⟩)
private def q111_428 : Point := (67,⟨[47,191,6121,16381,131071,149503,372871],[1],5070648673219792815296720909241,103,372872⟩)
private def q111_429 : Point := (67,⟨[47,367,6121,16381,131071,149503,388111],[1],10141298414418812199664474349697,104,388112⟩)
private def q111_430 : Point := (68,⟨[47,127,191,367,6121,16381,131071,149503],[1],633832784019409724350150225839,100,149504⟩)
private def q111_431 : Point := (68,⟨[73,127,191,367,6121,16381,131071,144383],[],316916316839508080691370885187,99,144384⟩)
private def q111_432 : Point := (69,⟨[47,73,127,191,367,6121,16381,131071],[1],309490734188724707046420249,89,131072⟩)
private def q111_433 : Point := (69,⟨[47,191,367,6121,16381,74167],[1],18889704746585674319463,75,74168⟩)
private def q111_434 : Point := (69,⟨[47,73,191,367,6121,16381,48767],[],302233153516174225312333,79,48768⟩)
private def q111_435 : Point := (69,⟨[73,127,367,6121,16381,53861],[],4722402181941469585489,73,53862⟩)
private def q111_436 : Point := (69,⟨[73,127,191,367,6121,8191,18047,131071],[],19807518605793931833781966913,95,131072⟩)
private def q111_437 : Point := (69,⟨[367,6121,8191,18541,53861],[],4722435764960454223609,73,53862⟩)
private def q111_438 : Point := (70,⟨[47,191,367,6121,8191,18541],[1],2361261721582406429439,72,18542⟩)
private def q111_439 : Point := (70,⟨[47,73,127,191,6121,8191,11743],[1],37779008050402579944861,76,11744⟩)
private def q111_440 : Point := (70,⟨[127,191,367,6121,8191,13723],[1],4722434024731814777097,73,13724⟩)
private def q111_441 : Point := (70,⟨[47,73,127,191,367,8191,12241],[1],2361196182682516997589,72,12242⟩)
private def q111_442 : Point := (70,⟨[47,73,127,191,367,6121,16381],[1],2361244929761157746919,72,16382⟩)
private def q111_443 : Point := (66,⟨[73,8807,12241,131071,388111,524287,770047],[],41538400082444093522870124000604063,116,770048⟩)
private def q111_444 : Point := (66,⟨[47,73,8807,12241,131071,524287,776221],[],5070605531188883368638735545693,103,776222⟩)
private def q111_445 : Point := (67,⟨[47,73,8807,12241,131071,388111,524287],[],2535306031806983723818021274063,102,524288⟩)
private def q111_446 : Point := (66,⟨[47,73,127,191,8807,131071,524287,783421],[],10141211422592367811807589727661,104,783422⟩)
private def q111_447 : Point := (68,⟨[47,73,127,191,8807,131071,391711],[],9671443662889793451193873,84,391712⟩)
private def q111_448 : Point := (68,⟨[47,8807,12241,149503,388111],[],75558222898434751076009,77,388112⟩)
private def q111_449 : Point := (69,⟨[47,73,127,191,8807,12241,131071],[],302233386035709902545663,79,131072⟩)
private def q111_450 : Point := (69,⟨[47,127,191,8807,12241,149503],[],4722401098776720466183,73,149504⟩)
private def q111_451 : Point := (70,⟨[47,73,127,191,8807,12241],[],2305875335014685953,62,12242⟩)
private def q111_452 : Point := (65,⟨[6121,9343,11743,131071,524287,770047,776221],[1],21267698291962678659654937129756285041,125,776222⟩)
private def q111_453 : Point := (66,⟨[47,6121,9343,131071,388111,524287,563663],[],10384626747296775463411375609162457,114,563664⟩)
private def q111_454 : Point := (66,⟨[6121,9343,11743,131071,388111,524287,770047],[1],10633862845493650876847363449799530731,124,770048⟩)
private def q111_455 : Point := (68,⟨[47,6121,9343,11743,131071,388111],[1],1237948534243159701611615013,91,388112⟩)
private def q111_456 : Point := (68,⟨[47,127,191,6121,9343,11743,131071,524287],[1],40565124717416508069612650374197,106,524288⟩)
private def q111_457 : Point := (69,⟨[47,127,191,6121,9343,70457],[],1180595015157300828913,71,70458⟩)
private def q111_458 : Point := (69,⟨[47,127,191,6121,9343,11743,131071],[1],77371982744978433700649931,87,131072⟩)
private def q111_459 : Point := (66,⟨[127,191,367,97927,131071,770047,896927],[],20282415236217626428660642403159,105,896928⟩)
private def q111_460 : Point := (67,⟨[47,127,191,367,9343,97927,131071,524287],[1],20282425502936485042961710070091,105,524288⟩)
private def q111_461 : Point := (67,⟨[127,191,367,9343,97927,131071,770047],[1],633826182795192753890705872293,100,770048⟩)
private def q111_462 : Point := (68,⟨[47,127,191,367,9343,97927,131071],[1],38685730340322161417242293,86,131072⟩)
private def q111_463 : Point := (68,⟨[47,191,9343,97927,372871],[1],2361201278062970969277,72,372872⟩)
private def q111_464 : Point := (63,⟨[127,191,367,9343,131071,144383,6267367,16777183],[],42535296759176457680393274059160883337,126,16777184⟩)
private def q111_465 : Point := (66,⟨[127,191,367,9343,131071,144383,391711,524287],[],83076875733567183278964774130165169,117,524288⟩)
private def q111_466 : Point := (67,⟨[367,9343,12241,131071,144383,388111],[],79228431914501014823050141231,97,388112⟩)
private def q111_467 : Point := (67,⟨[191,9343,12241,131071,144383,372871],[],39614211785480977485003297143,96,372872⟩)
private def q111_468 : Point := (67,⟨[47,367,9343,131071,146891,388111],[],309486098763772608052098629,89,388112⟩)
private def q111_469 : Point := (67,⟨[191,9343,12241,131071,288767,372871],[],79228697939909722234694854007,97,372872⟩)
private def q111_470 : Point := (65,⟨[47,191,9343,131071,391711,524287,745741],[1],1298079951869024094603406863794487,111,745742⟩)
private def q111_471 : Point := (65,⟨[367,9343,131071,388111,391711,524287,770047],[1],21267745071305790471702357970493561949,125,770048⟩)
private def q111_472 : Point := (68,⟨[47,367,9343,12241,131071,388111],[1],77372051418412438376055837,87,388112⟩)
private def q111_473 : Point := (68,⟨[127,191,367,9343,12241,131071,288767],[],9903613802846700986767253153,94,288768⟩)
private def q111_474 : Point := (68,⟨[47,191,367,9343,12241,131071,195071],[],2475899332465932304927385329,92,195072⟩)
private def q111_475 : Point := (68,⟨[47,191,9343,12241,131071,372871],[1],38686021635184321044620661,86,372872⟩)
private def q111_476 : Point := (68,⟨[127,191,367,9343,12241,131071,144383],[],4951789753318125785053057697,93,144384⟩)
private def q111_477 : Point := (68,⟨[47,127,191,367,9343,131071,146891],[],19342931011264386099646123,85,146892⟩)
private def q111_478 : Point := (69,⟨[47,127,191,367,9343,97927],[1],295150951318919985483,69,97928⟩)
private def q111_479 : Point := (69,⟨[47,127,191,367,9343,12241,131071],[1],4835765673367749220424019,83,131072⟩)
private def q111_480 : Point := (70,⟨[47,127,191,367,9343,12241],[1],36894245663554479789,66,12242⟩)
private def q111_481 : Point := (68,⟨[47,11743,12241,28031,388111],[],18889544405275519287857,75,388112⟩)
private def q111_482 : Point := (65,⟨[73,127,11743,36671,131071,391711,524287,770047],[],21267685101289380541660048837629747319,125,770048⟩)
private def q111_483 : Point := (68,⟨[47,73,127,11743,12241,36671,131071],[],77371833247507263648030647,87,131072⟩)
private def q111_484 : Point := (68,⟨[47,73,127,11743,12241,146683],[],2361202883158540978861,72,146684⟩)
private def q111_485 : Point := (68,⟨[47,73,191,11743,12241,48767,131071],[],154744713134132823256419127,88,131072⟩)
private def q111_486 : Point := (68,⟨[47,191,12241,70457,74167],[],147576126243574603231,68,74168⟩)
private def q111_487 : Point := (69,⟨[47,73,127,191,12241,70457],[],18447264503137246303,65,70458⟩)
private def q111_488 : Point := (69,⟨[47,73,191,11743,12241,48767],[],1180617475521914254537,71,48768⟩)
private def q111_489 : Point := (69,⟨[47,73,127,191,11743,24481],[1],18446772812296774731,65,24482⟩)
private def q111_490 : Point := (69,⟨[47,73,127,191,11743,97927],[1],73789351790767789677,67,97928⟩)
private def q111_491 : Point := (69,⟨[73,127,11743,12241,53861],[],18447183830031236221,65,53862⟩)
private def q111_492 : Point := (69,⟨[47,127,191,11743,12241,28031],[],1180599567234034261759,71,28032⟩)
private def q111_493 : Point := (69,⟨[47,191,11743,12241,74167],[1],73789110399745798107,67,74168⟩)
private def q111_494 : Point := (70,⟨[47,73,127,191,11743,12241],[1],9223763163078502491,64,12242⟩)
private def q111_495 : Point := (64,⟨[191,13723,24481,524287,745741,4194271],[1],81129642119831081995065054769251,107,4194272⟩)
private def q111_496 : Point := (63,⟨[24481,524287,776221,4194271,10072681],[1],324518587524233176683675106367727,109,10072682⟩)
private def q111_497 : Point := (64,⟨[367,13723,24481,524287,776221,4194271],[1],162259309870965241656341243098947,108,4194272⟩)
private def q111_498 : Point := (63,⟨[367,13723,24481,1048573,3104887,4194271],[1],1298074495248970513673089857142011,111,4194272⟩)
private def q111_499 : Point := (65,⟨[367,13723,24481,131071,524287,776221],[1],5070604642403241275811291896547,103,776222⟩)
private def q111_500 : Point := (65,⟨[367,13723,24481,131071,388111,1048573],[1],5070606339106311017787674435283,103,1048574⟩)
private def q111_501 : Point := (67,⟨[367,13723,24481,131071,388111],[1],4835720869320792179264271,83,388112⟩)
private def q111_502 : Point := (68,⟨[127,191,367,13723,24481,131071],[1],302233333059651635466177,79,131072⟩)
private def q111_503 : Point := (68,⟨[191,367,12241,18047,18541,131071],[],9671508946232618017580813,84,131072⟩)
private def q111_504 : Point := (70,⟨[127,191,367,12241,13723],[1],1152984560613038607,61,13724⟩)
private def q111_505 : Point := (70,⟨[73,127,191,367,12241,18047],[],36896150080715977193,66,18048⟩)
private def q111_506 : Point := (71,⟨[47,73,127,191,367,6121,8191],[1],1180694537554095788109,71,8192⟩)
private def q111_507 : Point := (71,⟨[47,73,127,191,6121,8807],[],1153031854066243993,61,8808⟩)
private def q111_508 : Point := (71,⟨[47,73,127,191,367,12241],[1],288267144754305579,59,12242⟩)
private def q111_509 : Point := (71,⟨[47,127,191,367,6121,9343],[1],18448629826535166309,65,9344⟩)
private def q111_510 : Point := (68,⟨[73,3061,6143,11743,388111,98554111],[],158456327393917047453419496109,98,98554112⟩)
private def q111_511 : Point := (68,⟨[47,127,191,3061,6143,8191,524287,1714477],[],40564823711419526368416558805921,106,1714478⟩)
private def q111_512 : Point := (69,⟨[47,73,127,191,3061,6143,8191,11743,524287],[],20282423685796638487734185092147,105,524288⟩)
private def q111_513 : Point := (69,⟨[47,73,3061,6143,8191,11743,388111],[],618970035162997951221690563,90,388112⟩)
private def q111_514 : Point := (69,⟨[47,73,127,191,3061,6143,11743,1048447],[],4951768316967431160930214477,93,1048448⟩)
private def q111_515 : Point := (66,⟨[127,191,367,3061,6143,13723,131071,262111,1048573],[],21267660306359113765653415318012620491,125,1048574⟩)
private def q111_516 : Point := (67,⟨[127,191,367,3061,6143,13723,131071,262111,524287],[],10633840294419273316071586963268063129,124,524288⟩)
private def q111_517 : Point := (65,⟨[191,3061,6143,8191,13723,131071,745741,1048573],[],10633827944894396486504259834444151679,124,1048574⟩)
private def q111_518 : Point := (67,⟨[191,3061,6143,8191,13723,131071,372871,524287],[],2658463086389327900423580632913496031,122,524288⟩)
private def q111_519 : Point := (65,⟨[367,3061,6143,13723,131071,524287,776221,1048447],[],1361130191801507406918250519135369196149,131,1048448⟩)
private def q111_520 : Point := (65,⟨[367,3061,6143,13723,131071,388111,1048447,1048573],[],1361130647256810594100623332761581011461,131,1048574⟩)
private def q111_521 : Point := (68,⟨[367,3061,6143,8191,13723,131071,388111],[],10141252277290364265117013729321,104,388112⟩)
private def q111_522 : Point := (68,⟨[127,191,367,3061,6143,13723,131071,262111],[],20282479432866489758608523505767,105,262112⟩)
private def q111_523 : Point := (63,⟨[191,367,3061,74167,131071,524287,770047,1048447,1572511],[],356812208655054805724027212112007255140174029,149,1572512⟩)
private def q111_524 : Point := (65,⟨[191,367,3061,8191,49141,74167,131071,524287,770047],[],87112494112743185345736706681077086595247,137,770048⟩)
private def q111_525 : Point := (67,⟨[47,191,367,3061,8191,49141,74167,131071],[],10141261549826775336402488834081,104,131072⟩)
private def q111_526 : Point := (62,⟨[47,191,3061,49141,131071,149503,524221,524287,745741],[],1393797602150028049240416767310120961706399,141,745742⟩)
private def q111_527 : Point := (62,⟨[47,367,3061,49141,131071,149503,388111,524221,1048573],[],2787596577415593916826342722558540428667567,142,1048574⟩)
private def q111_528 : Point := (62,⟨[367,3061,49141,131071,149503,388111,524221,524287,770047],[],22835983285038094216975491137393720765795164373,155,770048⟩)
private def q111_529 : Point := (65,⟨[47,191,3061,49141,131071,149503,262111,372871],[],664617914406426043958067990775448417,120,372872⟩)
private def q111_530 : Point := (65,⟨[47,367,3061,49141,131071,149503,262111,388111],[],1329235968794572758185291141847549289,121,388112⟩)
private def q111_531 : Point := (67,⟨[47,127,191,367,3061,8191,49141,131071,149503],[],2596180595634669784756145234356583,112,149504⟩)
private def q111_532 : Point := (68,⟨[47,73,127,191,367,3061,8191,49141,131071],[],1267674785665377245187043752353,101,131072⟩)
private def q111_533 : Point := (70,⟨[47,73,127,191,3061,6143,8191,11743],[],38685726874396348732152781,86,11744⟩)
private def q111_534 : Point := (70,⟨[127,191,367,3061,6143,8191,13723],[],4835775270208146509602937,83,13724⟩)
private def q111_535 : Point := (70,⟨[127,191,3061,6143,11743,13723],[],18890444652336323299703,75,13724⟩)
private def q111_536 : Point := (71,⟨[47,73,127,191,367,3061,6143,8191],[],1209031913727621560478589,81,8192⟩)
private def q111_537 : Point := (69,⟨[127,191,3061,8191,9343,11743,18047],[],309485919617499785223411797,89,18048⟩)
private def q111_538 : Point := (71,⟨[47,73,127,191,3061,8191,11743],[1],18892590041215862965401,75,11744⟩)
private def q111_539 : Point := (71,⟨[47,73,127,191,3061,8191,8807],[],4723013440432260499483,73,8808⟩)
private def q111_540 : Point := (72,⟨[47,73,127,191,367,3061,6143],[],147604921710123496579,68,6144⟩)
private def q111_541 : Point := (72,⟨[47,73,127,191,367,6121],[1],144145347033829299,58,6122⟩)
private def q111_542 : Point := (73,⟨[47,73,127,191,367,3061],[1],72084448173591159,57,3062⟩)
private def q111_543 : Point := (74,⟨[47,73,127,191,367,1531],[1],36053998743472089,56,1532⟩)
private def q111_544 : Point := (74,⟨[73,127,191,367,383,751],[1],144118290375934341,58,752⟩)
private def q111_545 : Point := (68,⟨[73,2251,8191,70351,131071,388111],[],1237944698175938014360939331,91,388112⟩)
private def q111_546 : Point := (69,⟨[73,127,191,2251,8191,70351,131071],[],77371742990159331774552397,87,131072⟩)
private def q111_547 : Point := (68,⟨[73,4397,8191,72031,131071,388111],[],2475890217165909915158282917,92,388112⟩)
private def q111_548 : Point := (69,⟨[73,127,191,4397,8191,72031,131071],[],154743537281327962392187979,88,131072⟩)
private def q111_549 : Point := (70,⟨[73,127,191,4397,8191,72031],[],1180608504408511130549,71,72032⟩)
private def q111_550 : Point := (70,⟨[73,127,191,2251,8191,70351],[],590304056504942601907,70,70352⟩)
private def q111_551 : Point := (67,⟨[73,127,733,4583,131071,144061,262111],[],39614284989511458165727147753,96,262112⟩)
private def q111_552 : Point := (68,⟨[73,127,733,4583,8191,131071,144061],[],1237951128907555782990683593,91,144062⟩)
private def q111_553 : Point := (69,⟨[73,127,733,8191,72031,73327],[],75558611113271188620917,77,73328⟩)
private def q111_554 : Point := (69,⟨[73,127,733,4583,8191,72031,131071],[],618979861075101176616863203,90,131072⟩)
private def q111_555 : Point := (70,⟨[73,127,733,4583,8191,72031],[],4722477596685011761693,73,72032⟩)
private def q111_556 : Point := (64,⟨[73,127,191,733,6143,16381,144061,1048573,4194271],[],21267652492104996560397388538887723289,125,4194272⟩)
private def q111_557 : Point := (65,⟨[73,191,6143,16381,131071,144061,524287,744727],[],2658456160947524528229881719746987527,122,744728⟩)
private def q111_558 : Point := (65,⟨[127,733,6143,16381,131071,144061,524287,892351],[],21267654011942090874624848364419424187,125,892352⟩)
private def q111_559 : Point := (66,⟨[73,127,191,733,6143,16381,131071,144061,524287],[],332307466331643684004269912562545491,119,524288⟩)
private def q111_560 : Point := (67,⟨[127,191,733,6143,16381,72031,131071,149503],[],649039422118004542810309159365833,110,149504⟩)
private def q111_561 : Point := (68,⟨[73,127,191,733,6143,16381,72031,131071],[],316915900113137071665134269103,99,131072⟩)
private def q111_562 : Point := (64,⟨[73,127,191,733,49141,131071,144061,524287,1048447],[],170141260059790459734968167684352498779,128,1048448⟩)
private def q111_563 : Point := (64,⟨[73,127,191,733,8191,49141,131071,144061,1048573],[],2658457188738913442003889058689789073,122,1048574⟩)
private def q111_564 : Point := (64,⟨[127,733,8191,49141,131071,144061,524287,892351],[],85070615836420111215474408626843584259,127,892352⟩)
private def q111_565 : Point := (65,⟨[73,127,191,733,8191,49141,131071,144061,524287],[],1329229862024254593402550879064493787,121,524288⟩)
private def q111_566 : Point := (62,⟨[127,191,733,72031,131071,149503,1048447,1572511,16777183],[],178405962900122149421914184248376402585635261,148,16777184⟩)
private def q111_567 : Point := (65,⟨[127,191,733,8191,49141,72031,131071,149503,524287],[],1361131722634352310474456922094012610847,131,524288⟩)
private def q111_568 : Point := (63,⟨[73,733,49141,72031,131071,524221,776221],[],2596150156225098798713022937383953,112,776222⟩)
private def q111_569 : Point := (62,⟨[73,733,72031,131071,262111,524287,776221,1572511],[],21778072125707277088161475488934665909071,135,1572512⟩)
private def q111_570 : Point := (62,⟨[73,733,72031,131071,262111,388111,1048573,1572511],[],21778079412988466346216322208115857829119,135,1572512⟩)
private def q111_571 : Point := (63,⟨[73,733,49141,72031,131071,262111,388111,1048573],[],680565414444583360446709936928276730389,130,1048574⟩)
private def q111_572 : Point := (64,⟨[73,733,49141,72031,131071,388111,524221],[],1298076750413450962892410853675723,111,524222⟩)
private def q111_573 : Point := (65,⟨[73,733,49141,72031,131071,262111,388111],[],649039613307402880339957196044793,110,388112⟩)
private def q111_574 : Point := (66,⟨[73,127,191,733,8191,49141,131071,144061],[],2535309595744801212699439198501,102,144062⟩)
private def q111_575 : Point := (66,⟨[73,127,191,733,49141,72031,131071,262111],[],40565080350718407023780160068791,106,262112⟩)
private def q111_576 : Point := (66,⟨[127,733,8191,49141,72031,131071,223087],[],20282526639286744424065350194639,105,223088⟩)
private def q111_577 : Point := (65,⟨[73,733,49141,144061,262111,388111],[],9903565365758089202591694773,94,388112⟩)
private def q111_578 : Point := (66,⟨[127,191,733,8191,49141,144061,149503],[],39614249695332438322114476541,96,149504⟩)
private def q111_579 : Point := (67,⟨[73,127,191,733,8191,49141,144061],[],19343024740368206641434331,85,144062⟩)
private def q111_580 : Point := (67,⟨[73,127,191,733,8191,49141,72031,131071],[],1267663597303182514018043085271,101,131072⟩)
private def q111_581 : Point := (68,⟨[73,127,191,733,8191,49141,72031],[],9671579505025387110940201,84,72032⟩)
private def q111_582 : Point := (70,⟨[73,127,191,733,2251,8191,24571],[],151123602973045137157651,78,24572⟩)
private def q111_583 : Point := (72,⟨[73,127,191,733,2251,6143],[],4612677129151258313,63,6144⟩)
private def q111_584 : Point := (72,⟨[73,127,191,2251,4397],[],4504276395937319,53,4398⟩)
private def q111_585 : Point := (73,⟨[73,127,191,733,2251],[1],2252650396785573,52,2252⟩)
private def q111_586 : Point := (68,⟨[73,191,751,6091,16381,70351],[],18889852752829374510121,75,70352⟩)
private def q111_587 : Point := (65,⟨[733,6007,8191,9343,131071,146683,194911],[],324519464689328697429940164839033,109,194912⟩)
private def q111_588 : Point := (71,⟨[73,191,733,6007,6091],[1],288310733832708813,59,6092⟩)
private def q111_589 : Point := (60,⟨[191,733,6091,9343,524287,786271,2096893,4194271,6152191,2147483647],[],98079714661892170478924951836008603452433834471898775101,187,2147483648⟩)
private def q111_590 : Point := (65,⟨[191,733,751,6091,8191,9343,131071,524287,786271],[],680565981039681101693131040182052543281,130,786272⟩)
private def q111_591 : Point := (67,⟨[191,733,751,8191,9343,24571,194911],[],9903594696502488845903838913,94,194912⟩)
private def q111_592 : Point := (71,⟨[73,191,733,751,6091,6143],[],73807819837338771929,67,6144⟩)
private def q111_593 : Point := (72,⟨[73,191,733,1523,6007],[1],72089516931081189,57,6008⟩)
private def q111_594 : Point := (73,⟨[73,191,733,751,1523],[1],9012689731187277,54,1524⟩)
private def q111_595 : Point := (75,⟨[73,127,191,367,563],[1],282090711015951,49,564⟩)
private def q111_596 : Point := (65,⟨[73,127,191,1471,131071,144061,524287,783487],[],5192298676970288820228912731501413,113,783488⟩)
private def q111_597 : Point := (65,⟨[127,1471,6121,131071,144061,524287,892351],[],2596149742731359367246885226935803,112,892352⟩)
private def q111_598 : Point := (67,⟨[73,127,191,1471,6121,131071,144061],[],77371525879084242040747117,87,144062⟩)
private def q111_599 : Point := (64,⟨[73,2251,16381,131071,388111,16777183,36021847],[],21267648428781192854665040153114482271,125,36021848⟩)
private def q111_600 : Point := (65,⟨[73,1471,2251,3061,16381,131071,388111,16777183],[],2658456127398863508683460093361490483,122,16777184⟩)
private def q111_601 : Point := (67,⟨[73,1471,2251,3061,16381,131071,388111],[],158456644801386711266334765101,98,388112⟩)
private def q111_602 : Point := (69,⟨[73,127,191,1471,2251,3061,16381],[],75558787354754467057597,77,16382⟩)
private def q111_603 : Point := (70,⟨[73,127,191,1471,2251,6121],[],9223667075399603557,64,6122⟩)
private def q111_604 : Point := (61,⟨[127,191,9007,9343,24481,524221,12050431,67108351],[],5444518016505100243077696862069573201069,133,67108352⟩)
private def q111_605 : Point := (62,⟨[127,191,9007,9343,24481,131071,524221,12050431],[],10633824409444064479552430149987160749,124,12050432⟩)
private def q111_606 : Point := (62,⟨[127,191,9007,9343,24481,131071,262111,524287,12050431],[],2787593266658709928597328814589927913671633,142,12050432⟩)
private def q111_607 : Point := (63,⟨[127,191,1471,9007,9343,24481,131071,262111,524287],[],340282409422116296501483696828917070353,129,524288⟩)
private def q111_608 : Point := (60,⟨[1471,8191,9343,24481,131071,776221,16777183,73785343],[],89202980976202123619422374770331213329324189,147,73785344⟩)
private def q111_609 : Point := (61,⟨[1471,8191,9007,9343,24481,131071,776221,16777183],[],10889035911273767846279949251660634530861,134,16777184⟩)
private def q111_610 : Point := (59,⟨[9007,9343,24481,388111,524287,1048447,4194271,24100861],[],11417982076035904356378086604841664317695595133,154,24100862⟩)
private def q111_611 : Point := (61,⟨[1471,9007,9343,24481,388111,524287,1048447,4194271],[],696898406818279865944713153431410114822463,140,4194272⟩)
private def q111_612 : Point := (57,⟨[8191,9343,24481,388111,1048573,24100861,33554167,73785343],[],11692013140289060580583123513268614963490346132383,164,73785344⟩)
private def q111_613 : Point := (61,⟨[1471,8191,9007,9343,24481,388111,1048573,4194271],[],10889037607783622592690215356750445528381,134,4194272⟩)
private def q111_614 : Point := (62,⟨[1471,8191,9007,9343,24481,131071,524287,776221],[],340282392509755059763166185485692031629,129,776222⟩)
private def q111_615 : Point := (64,⟨[1471,8191,9007,9343,24481,131071,388111],[],324519615108846826794521066699297,109,388112⟩)
private def q111_616 : Point := (60,⟨[6121,9343,16381,144103,388111,524287,4194271,12050431],[],356811951986875532826759119394875086215927821,149,12050432⟩)
private def q111_617 : Point := (62,⟨[1471,6121,9343,16381,131071,144103,388111,524287],[],1361130015060584308655683259817897785261,131,524288⟩)
private def q111_618 : Point := (67,⟨[127,191,1471,8191,9007,9343,12241],[],77375455686535558477110049,87,12242⟩)
private def q111_619 : Point := (59,⟨[191,1471,18013,18541,24481,2096893,16777183,67108351],[],1393796594648032234604678051448595186162549,141,67108352⟩)
private def q111_620 : Point := (61,⟨[191,1471,18013,18541,24481,131071,524287,2096893],[],85070599273333391688406243105873581781,127,2096894⟩)
private def q111_621 : Point := (62,⟨[191,1471,18013,18541,24481,131071,524287,1048447],[],42535319921583301825860671176652236999,126,1048448⟩)
private def q111_622 : Point := (63,⟨[191,1471,8191,18541,24481,144103,524287],[],20282454414090410102120239361467,105,524288⟩)
private def q111_623 : Point := (67,⟨[73,127,191,1471,8191,12241,18013],[],1209053774705183350430101,81,18014⟩)
private def q111_624 : Point := (68,⟨[73,127,191,1471,8191,9007,12241],[],604560447941463744924439,80,12242⟩)
private def q111_625 : Point := (72,⟨[73,127,191,563,1471,3061],[],1153659027523673081,61,3062⟩)
private def q111_626 : Point := (68,⟨[73,191,761,6007,12241,94207],[],18889989275613498100199,75,94208⟩)
private def q111_627 : Point := (69,⟨[23,191,761,6007,6121,9343],[],295151737153927902481,69,9344⟩)
private def q111_628 : Point := (61,⟨[73,12241,94207,131071,524287,2325613,6152191,33548287],[],713623862392402034464162020465608872740166619,150,33548288⟩)
private def q111_629 : Point := (64,⟨[73,751,12241,16381,94207,131071,524287,1162807],[],21267661646401141358451265041093622163,125,1162808⟩)
private def q111_630 : Point := (65,⟨[73,191,751,761,12241,16381,94207,131071,524287],[],2658459992041716551063288942178709859,122,524288⟩)
private def q111_631 : Point := (64,⟨[23,73,16381,97927,131071,290701,6152191],[],162259311372775796469940171201921,108,6152192⟩)
private def q111_632 : Point := (63,⟨[23,73,761,16381,97927,131071,573763,16777183],[],664614068046429854437477728016936439,120,16777184⟩)
private def q111_633 : Point := (64,⟨[23,73,761,16381,97927,131071,524287,573763],[],20769190864393537883771184089058071,115,573764⟩)
private def q111_634 : Point := (65,⟨[23,73,191,751,761,16381,97927,131071,524287],[],5192306765649708098267093585537197,113,524288⟩)
private def q111_635 : Point := (65,⟨[23,73,751,16381,97927,131071,290701],[],19807048064820260481009947281,95,290702⟩)
private def q111_636 : Point := (54,⟨[23,191,761,149503,1048573,33548287,49217527,200555743,1073733343],[],47890485722658235305652641657650753635845061391163259,176,1073733344⟩)
private def q111_637 : Point := (54,⟨[23,191,761,149503,1048573,33548287,33554167,49217527,1604445943],[],11972621434352866310457346196331796558324995754729771,174,1604445944⟩)
private def q111_638 : Point := (55,⟨[23,149503,1048573,6152191,6267367,33548287,33554167,148839421],[],5986310751725992880689521955575783903329084764720657,173,148839422⟩)
private def q111_639 : Point := (56,⟨[23,149503,1048573,6152191,6267367,33548287,33554167,74419711],[],2993155395972960291003629372235361468412339672330587,172,74419712⟩)
private def q111_640 : Point := (57,⟨[23,191,761,149503,1048573,6152191,6267367,33548287,33554167],[],5846006711314234360002668283457618167788934086467,163,33554168⟩)
private def q111_641 : Point := (58,⟨[23,191,761,16381,149503,1048573,6152191,6267367,33554167],[],2854495549595079863577049676226963338144523721,152,33554168⟩)
private def q111_642 : Point := (62,⟨[23,191,751,761,16381,131071,149503,783421,1048573],[],170141293684890662333634227491622820139,128,1048574⟩)
private def q111_643 : Point := (65,⟨[23,191,751,761,16381,131071,149503,391711],[],81130026646803224654604750537613,107,391712⟩)
private def q111_644 : Point := (67,⟨[23,73,191,751,761,12241,16381,131071],[],1237957404023928860411699173,91,131072⟩)
private def q111_645 : Point := (67,⟨[73,191,751,761,12241,16381,94207],[],38686053380588040452288867,86,94208⟩)
private def q111_646 : Point := (67,⟨[191,751,761,8191,24481,26863],[],151116426895414585709561,78,26864⟩)
private def q111_647 : Point := (68,⟨[23,73,191,751,761,12241,16381],[],9444937507335176052763,74,16382⟩)
private def q111_648 : Point := (72,⟨[23,73,191,751,761,3061],[],144180029514154483,58,3062⟩)
private def q111_649 : Point := (60,⟨[73,191,194911,391711,524287,4194271,6152191,24100861],[],89202990217844567192740464894113238731837317,147,24100862⟩)
private def q111_650 : Point := (62,⟨[73,191,1471,194911,391711,524287,4194271,6152191],[],5444519123630037878751353483149028334487,133,6152192⟩)
private def q111_651 : Point := (65,⟨[751,1471,12241,131071,194911,223087],[],19807052686862496003785753519,95,223088⟩)
private def q111_652 : Point := (65,⟨[73,191,751,1471,12241,131071,194911,524287],[],649039173843805200565260638924617,110,524288⟩)
private def q111_653 : Point := (66,⟨[751,1471,6091,12241,131071,223087],[],618973572121016582743195739,90,223088⟩)
private def q111_654 : Point := (66,⟨[73,191,751,1471,12241,131071,194911],[],1237946342067999398354833591,91,194912⟩)
private def q111_655 : Point := (67,⟨[191,751,1471,6091,12241,149503],[],604469657153083991468011,80,149504⟩)
private def q111_656 : Point := (67,⟨[73,191,751,1471,6091,97927],[],2361201280129956308347,72,97928⟩)
private def q111_657 : Point := (60,⟨[191,751,1471,1523,24481,149503,1048573,2096893,4194271],[],2787593822103675790947656806763866035562757,142,4194272⟩)
private def q111_658 : Point := (63,⟨[1471,1523,8191,24481,131071,149503,524287,573763],[],680565496807779673946923091333837844103,130,573764⟩)
private def q111_659 : Point := (60,⟨[1523,24481,131071,223087,262111,1048573,6152191,12050431],[],5708991089618356828923771878215797136985052841,153,12050432⟩)
private def q111_660 : Point := (65,⟨[751,1471,1523,8191,24481,131071,223087],[],2535318890750571895375061883277,102,223088⟩)
private def q111_661 : Point := (70,⟨[73,191,751,1471,3061,6091],[],73806377388031863121,67,6092⟩)
private def q111_662 : Point := (70,⟨[73,191,751,1471,1523,6121],[],36903218383539182093,66,6122⟩)
private def q111_663 : Point := (73,⟨[73,191,383,751,1471,1523],[],2309088815699314939,62,1524⟩)
private def q111_664 : Point := (74,⟨[73,127,191,383,751,1471],[1],577651240171660533,60,1472⟩)
private def q111_665 : Point := (75,⟨[23,73,127,191,383,563],[],2256981901307459,52,564⟩)
private def q111_666 : Point := (76,⟨[23,73,127,191,281],[1],8823654252453,44,282⟩)
private def q111_667 : Point := (76,⟨[47,73,127,191,367],[1,1],70647940059057,47,368⟩)
private def q111_668 : Point := (68,⟨[127,733,1123,9343,195967,524287,786431],[],20282411138968527641174974382857,105,786432⟩)
private def q111_669 : Point := (69,⟨[127,733,1123,9343,195967,524287],[1],77371356694872891485107941,87,524288⟩)
private def q111_670 : Point := (70,⟨[127,733,1123,1531,9343,131071],[1],151115837475799685940729,78,131072⟩)
private def q111_671 : Point := (71,⟨[127,733,1123,1531,9343],[1],1152931140189665799,61,9344⟩)
private def q111_672 : Point := (65,⟨[73,127,733,3371,12241,131071,262111,524287],[],1298076474107077165886984351451367,111,524288⟩)
private def q111_673 : Point := (61,⟨[73,127,733,3371,524287,783421,2096893,4194271],[],21267649152147852283402248535216741201,125,4194272⟩)
private def q111_674 : Point := (63,⟨[73,127,733,3371,131071,524287,783421,1048447],[],332307255707044410879765463027320379,119,1048448⟩)
private def q111_675 : Point := (64,⟨[73,127,733,3371,8191,131071,524287,783421],[],2596152911397906398240596718438587,112,783422⟩)
private def q111_676 : Point := (65,⟨[73,127,733,3371,8191,131071,391711,524287],[],1298078112632397284679913330350217,111,524288⟩)
private def q111_677 : Point := (66,⟨[73,127,733,3371,12241,131071,262111],[],2475889110557914207079298841,92,262112⟩)
private def q111_678 : Point := (67,⟨[127,733,3371,8191,12241,149503],[],1208935979193287370650161,81,149504⟩)
private def q111_679 : Point := (67,⟨[73,127,733,3371,8191,12241,131071],[],77371829891076205386979321,87,131072⟩)
private def q111_680 : Point := (67,⟨[73,127,733,3371,8191,97927],[],4722389532521117308897,73,97928⟩)
private def q111_681 : Point := (66,⟨[127,4397,12241,16381,82051],[],2361209362388617673893,72,82052⟩)
private def q111_682 : Point := (63,⟨[281,18541,70351,131071,262111,391711],[],1267653325212633896089817558677,101,391712⟩)
private def q111_683 : Point := (64,⟨[281,8191,18541,70351,131071,391711],[],39614317547972745298257973237,96,391712⟩)
private def q111_684 : Point := (67,⟨[73,127,281,4397,12241,16381],[],590309534931660971159,70,16382⟩)
private def q111_685 : Point := (67,⟨[281,4397,8191,12241,18541],[],590313732874901432879,70,18542⟩)
private def q111_686 : Point := (70,⟨[73,127,281,4397,6121],[],18019588513978859,55,6122⟩)
private def q111_687 : Point := (67,⟨[127,281,733,6143,8191,9343,12241],[],38687247054999548054678693,86,12242⟩)
private def q111_688 : Point := (63,⟨[281,733,12241,16381,49141,74167,131071],[],5070631399555370598348071930797,103,131072⟩)
private def q111_689 : Point := (58,⟨[127,733,16381,131071,391711,524287,1312813,6290047],[],87112295521663423347323074027206925593899,137,6290048⟩)
private def q111_690 : Point := (60,⟨[127,733,16381,49141,131071,391711,524287,656407],[],340282717681057164115392767000631515483,129,656408⟩)
private def q111_691 : Point := (61,⟨[127,733,16381,49141,82051,131071,391711,524287],[],42535404510385205174277684310448877719,126,524288⟩)
private def q111_692 : Point := (62,⟨[127,733,16381,49141,82051,131071,391711],[],81130000382205176123530975039337,107,391712⟩)
private def q111_693 : Point := (63,⟨[127,733,16381,49141,82051,97927],[],154743190773049133784636479,88,97928⟩)
private def q111_694 : Point := (60,⟨[127,281,733,16381,97927,131071,149503,524287,6290047],[],696898451348908490288387850416760096927673,140,6290048⟩)
private def q111_695 : Point := (62,⟨[127,281,733,16381,49141,97927,131071,149503],[],10384617617335945206553880567524237,114,149504⟩)
private def q111_696 : Point := (64,⟨[127,733,12241,16381,49141,82051],[],19343096370284951511408857,85,82052⟩)
private def q111_697 : Point := (66,⟨[73,127,281,733,12241,16381,24571],[],2417965718034269270521021,82,24572⟩)
private def q111_698 : Point := (62,⟨[281,733,18541,24481,24571,131071,262111,524287],[],10633824955884819982526718069882033397,124,524288⟩)
private def q111_699 : Point := (58,⟨[281,733,18541,24481,786271,1048573,2096893,4194271],[],174224574236952957670829819282386082401369,138,4194272⟩)
private def q111_700 : Point := (60,⟨[281,733,18541,24481,131071,786271,1048447,1048573],[],2722260919729487546460269359850220277651,132,1048574⟩)
private def q111_701 : Point := (63,⟨[281,733,18541,24481,24571,131071,262111],[],20282450176877969475738895051531,105,262112⟩)
private def q111_702 : Point := (68,⟨[73,127,281,733,6143,8191,12241],[],302276467410357166647923,79,12242⟩)
private def q111_703 : Point := (71,⟨[73,127,281,733,6121],[1],9011843334600753,54,6122⟩)
private def q111_704 : Point := (73,⟨[73,127,281,733,1531],[1],2254065045788883,52,1532⟩)
private def q111_705 : Point := (73,⟨[73,127,383,733,1123],[1],2253530622832077,52,1124⟩)
private def q111_706 : Point := (69,⟨[73,367,1123,3061,6091,8191],[],1180838920275936346541,71,8192⟩)
private def q111_707 : Point := (65,⟨[367,1123,1523,8191,9343,97927,131071],[],158456910809667392277643787071,98,131072⟩)
private def q111_708 : Point := (61,⟨[367,1523,8191,9343,131071,524287,783421,1149943],[],680564968828669100814062997554632304911,130,1149944⟩)
private def q111_709 : Point := (64,⟨[367,1523,8191,9343,131071,143743,391711],[],81129995279720987175001701209923,107,391712⟩)
private def q111_710 : Point := (65,⟨[367,1523,8191,9343,12241,131071,143743],[],2535318824896580907886671103213,102,143744⟩)
private def q111_711 : Point := (67,⟨[1123,1523,6121,8191,9343,11743],[],2417895339144414399071167,82,11744⟩)
private def q111_712 : Point := (68,⟨[367,1123,1523,6121,8191,9343],[],75565663754236573657423,77,9344⟩)
private def q111_713 : Point := (70,⟨[73,367,1123,1523,6121],[],72081545006098183,57,6122⟩)
private def q111_714 : Point := (74,⟨[73,281,367,383,761],[],563912599771561,50,762⟩)
private def q111_715 : Point := (74,⟨[73,127,281,383,733],[1],563884332160119,50,734⟩)
private def q111_716 : Point := (77,⟨[47,73,127,137],[1,1],138076776297,38,138⟩)
private def q111_717 : Point := (77,⟨[23,73,127,281],[1,1],138591428049,38,282⟩)
private def q111_718 : Point := (77,⟨[23,47,73,127,191],[1,1],4427527578633,43,192⟩)
private def q111_719 : Point := (78,⟨[47,73,137],[1,1],1087218711,31,138⟩)
private def q111_720 : Point := (80,⟨[37,23,47],[1,1,1],277539183,29,48⟩)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_0 : Pass false q3_0 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_1 : Pass false q3_1 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_2 : Pass false q3_2 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_3 : Pass false q3_3 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_4 : Pass false q3_4 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_5 : Slice false [q3_1,q3_0,q3_2,q3_3] q3_5 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_6 : Pass false q3_6 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_7 : Slice false [q3_5,q3_4,q3_6] q3_7 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c3_8 : Slice false [q3_7] q3_8 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_0 : Pass false q21_0 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_1 : Pass false q21_1 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_2 : Slice false [q21_1] q21_2 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_3 : Pass false q21_3 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_4 : Pass false q21_4 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_5 : Pass false q21_5 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_6 : Slice false [q21_4] q21_6 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_7 : Pass false q21_7 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_8 : Slice false [q21_7] q21_8 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_9 : Slice false [q21_8] q21_9 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_10 : Slice false [q21_9] q21_10 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_11 : Slice false [q21_3,q21_2] q21_11 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_12 : Slice false [q21_6,q21_5] q21_12 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_13 : Slice false [q21_10,q21_12,q21_11] q21_13 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_14 : Pass false q21_14 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_15 : Slice false [q21_14] q21_15 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_16 : Pass false q21_16 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_17 : Pass false q21_17 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_18 : Pass false q21_18 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_19 : Pass false q21_19 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_20 : Slice false [q21_17,q21_18,q21_19] q21_20 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_21 : Pass false q21_21 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_22 : Slice false [q21_21] q21_22 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_23 : Pass false q21_23 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_24 : Pass false q21_24 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_25 : Slice false [q21_24] q21_25 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_26 : Slice false [q21_25] q21_26 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_27 : Slice false [q21_23,q21_26] q21_27 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_28 : Slice false [q21_22] q21_28 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_29 : Slice false [q21_28,q21_27] q21_29 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_30 : Slice false [q21_29] q21_30 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_31 : Pass false q21_31 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_32 : Slice false [q21_15,q21_16] q21_32 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_33 : Slice false [q21_20,q21_30] q21_33 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_34 : Pass false q21_34 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_35 : Pass false q21_35 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_36 : Pass false q21_36 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_37 : Slice false [q21_36] q21_37 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_38 : Pass false q21_38 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_39 : Slice false [q21_33,q21_32,q21_31,q21_34] q21_39 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_40 : Slice false [q21_35,q21_37] q21_40 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_41 : Pass false q21_41 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_42 : Pass false q21_42 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_43 : Pass false q21_43 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_44 : Slice false [q21_42,q21_43] q21_44 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_45 : Pass false q21_45 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_46 : Slice false [q21_45] q21_46 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_47 : Pass false q21_47 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_48 : Pass false q21_48 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_49 : Pass false q21_49 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_50 : Pass false q21_50 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_51 : Slice false [q21_49] q21_51 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_52 : Slice false [q21_50] q21_52 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_53 : Slice false [q21_52,q21_51] q21_53 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_54 : Slice false [q21_53] q21_54 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_55 : Slice false [q21_48,q21_47] q21_55 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_56 : Slice false [q21_54,q21_55] q21_56 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_57 : Pass false q21_57 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_58 : Slice false [q21_57] q21_58 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_59 : Pass false q21_59 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_60 : Pass false q21_60 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_61 : Slice false [q21_59,q21_58] q21_61 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_62 : Pass false q21_62 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_63 : Pass false q21_63 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_64 : Slice false [q21_63] q21_64 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_65 : Slice false [q21_64] q21_65 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_66 : Slice false [q21_62,q21_61,q21_60] q21_66 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_67 : Pass false q21_67 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_68 : Slice false [q21_66,q21_65] q21_68 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_69 : Pass false q21_69 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_70 : Slice false [q21_67] q21_70 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_71 : Pass false q21_71 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_72 : Pass false q21_72 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_73 : Slice false [q21_72,q21_71] q21_73 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_74 : Pass false q21_74 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_75 : Slice false [q21_70,q21_69,q21_68] q21_75 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_76 : Pass false q21_76 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_77 : Slice false [q21_76] q21_77 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_78 : Slice false [q21_77] q21_78 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_79 : Slice false [q21_73,q21_75,q21_74] q21_79 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_80 : Slice false [q21_78,q21_79] q21_80 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_81 : Pass false q21_81 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_82 : Pass false q21_82 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_83 : Slice false [q21_82] q21_83 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_84 : Slice false [q21_83] q21_84 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_85 : Slice false [q21_81] q21_85 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_86 : Pass false q21_86 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_87 : Pass false q21_87 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_88 : Slice false [q21_87] q21_88 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_89 : Pass false q21_89 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_90 : Pass false q21_90 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_91 : Pass false q21_91 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_92 : Slice false [q21_89,q21_88] q21_92 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_93 : Slice false [q21_90,q21_92,q21_91] q21_93 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_94 : Slice false [q21_86] q21_94 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_95 : Pass false q21_95 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_96 : Pass false q21_96 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_97 : Pass false q21_97 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_98 : Pass false q21_98 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_99 : Slice false [q21_95,q21_94,q21_93,q21_97,q21_96] q21_99 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_100 : Pass false q21_100 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_101 : Pass false q21_101 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_102 : Slice false [q21_98] q21_102 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_103 : Slice false [q21_102,q21_101,q21_100,q21_99] q21_103 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_104 : Pass false q21_104 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_105 : Slice false [q21_104] q21_105 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_106 : Pass false q21_106 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_107 : Pass false q21_107 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_108 : Slice false [q21_106,q21_107] q21_108 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_109 : Slice false [q21_108] q21_109 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_110 : Slice false [q21_103] q21_110 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_111 : Pass false q21_111 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_112 : Slice false [q21_111] q21_112 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_113 : Slice false [q21_84,q21_85] q21_113 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_114 : Slice false [q21_105,q21_110,q21_109,q21_113,q21_112] q21_114 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_115 : Slice false [q21_80] q21_115 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_116 : Pass false q21_116 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_117 : Slice false [q21_114,q21_115] q21_117 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_118 : Pass false q21_118 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_119 : Slice false [q21_116,q21_117] q21_119 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_120 : Slice false [q21_44,q21_41,q21_46] q21_120 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_121 : Slice false [q21_0,q21_13,q21_40,q21_39,q21_38] q21_121 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_122 : Slice false [q21_56,q21_120,q21_119,q21_118] q21_122 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_123 : Pass false q21_123 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_124 : Pass false q21_124 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_125 : Slice false [q21_124] q21_125 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_126 : Slice false [q21_125] q21_126 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_127 : Pass false q21_127 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_128 : Slice false [q21_127,q21_126] q21_128 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_129 : Pass false q21_129 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_130 : Slice false [q21_128] q21_130 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_131 : Pass false q21_131 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_132 : Slice false [q21_129,q21_130,q21_131] q21_132 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_133 : Slice false [q21_123] q21_133 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_134 : Slice false [q21_132,q21_133] q21_134 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c21_135 : Slice false [q21_122,q21_121,q21_134] q21_135 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_0 : Pass true q111_0 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_1 : Pass true q111_1 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_2 : Pass true q111_2 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_3 : Slice true [q111_1,q111_0] q111_3 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_4 : Slice true [q111_3,q111_2] q111_4 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_5 : Pass true q111_5 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_6 : Slice true [q111_5] q111_6 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_7 : Pass true q111_7 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_8 : Slice true [q111_7,q111_6] q111_8 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_9 : Slice true [q111_4,q111_8] q111_9 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_10 : Slice true [q111_9] q111_10 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_11 : Pass true q111_11 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_12 : Pass true q111_12 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_13 : Slice true [q111_12] q111_13 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_14 : Pass true q111_14 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_15 : Slice true [q111_14] q111_15 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_16 : Slice true [q111_13,q111_15] q111_16 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_17 : Slice true [q111_16] q111_17 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_18 : Pass true q111_18 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_19 : Pass true q111_19 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_20 : Pass true q111_20 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_21 : Pass true q111_21 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_22 : Pass true q111_22 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_23 : Pass true q111_23 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_24 : Pass true q111_24 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_25 : Slice true [q111_24] q111_25 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_26 : Pass true q111_26 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_27 : Pass true q111_27 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_28 : Pass true q111_28 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_29 : Slice true [q111_27] q111_29 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_30 : Pass true q111_30 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_31 : Pass true q111_31 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_32 : Slice true [q111_29,q111_28] q111_32 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_33 : Slice true [q111_25,q111_26] q111_33 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_34 : Pass true q111_34 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_35 : Pass true q111_35 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_36 : Slice true [q111_35] q111_36 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_37 : Slice true [q111_36] q111_37 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_38 : Pass true q111_38 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_39 : Pass true q111_39 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_40 : Slice true [q111_23,q111_22] q111_40 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_41 : Slice true [q111_33,q111_32,q111_31,q111_30] q111_41 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_42 : Slice true [q111_34] q111_42 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_43 : Pass true q111_43 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_44 : Slice true [q111_37,q111_43,q111_42,q111_41,q111_40,q111_39,q111_38] q111_44 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_45 : Slice true [q111_19] q111_45 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_46 : Pass true q111_46 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_47 : Slice true [q111_20] q111_47 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_48 : Slice true [q111_21] q111_48 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_49 : Pass true q111_49 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_50 : Pass true q111_50 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_51 : Pass true q111_51 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_52 : Pass true q111_52 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_53 : Slice true [q111_49,q111_48,q111_47,q111_46,q111_45,q111_44] q111_53 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_54 : Slice true [q111_51] q111_54 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_55 : Slice true [q111_50] q111_55 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_56 : Slice true [q111_18] q111_56 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_57 : Pass true q111_57 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_58 : Pass true q111_58 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_59 : Pass true q111_59 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_60 : Pass true q111_60 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_61 : Slice true [q111_58] q111_61 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_62 : Slice true [q111_59,q111_61,q111_60] q111_62 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_63 : Pass true q111_63 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_64 : Pass true q111_64 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_65 : Pass true q111_65 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_66 : Pass true q111_66 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_67 : Pass true q111_67 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_68 : Slice true [q111_67,q111_66] q111_68 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_69 : Pass true q111_69 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_70 : Pass true q111_70 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_71 : Slice true [q111_69,q111_68] q111_71 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_72 : Pass true q111_72 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_73 : Pass true q111_73 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_74 : Pass true q111_74 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_75 : Slice true [q111_74] q111_75 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_76 : Slice true [q111_75] q111_76 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_77 : Pass true q111_77 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_78 : Pass true q111_78 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_79 : Pass true q111_79 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_80 : Slice true [q111_77] q111_80 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_81 : Slice true [q111_76] q111_81 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_82 : Slice true [q111_71,q111_70,q111_72] q111_82 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_83 : Slice true [q111_80,q111_79,q111_78,q111_81] q111_83 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_84 : Pass true q111_84 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_85 : Slice true [q111_57,q111_56,q111_55,q111_54,q111_53,q111_52] q111_85 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_86 : Slice true [q111_73,q111_84,q111_83,q111_82] q111_86 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_87 : Slice true [q111_65,q111_64,q111_63,q111_62] q111_87 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_88 : Pass true q111_88 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_89 : Slice true [q111_88,q111_87,q111_86,q111_85] q111_89 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_90 : Pass true q111_90 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_91 : Pass true q111_91 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_92 : Slice true [q111_91] q111_92 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_93 : Slice true [q111_92] q111_93 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_94 : Pass true q111_94 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_95 : Pass true q111_95 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_96 : Slice true [q111_95,q111_94] q111_96 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_97 : Pass true q111_97 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_98 : Slice true [q111_97,q111_96] q111_98 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_99 : Pass true q111_99 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_100 : Pass true q111_100 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_101 : Slice true [q111_99,q111_98] q111_101 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_102 : Slice true [q111_100] q111_102 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_103 : Slice true [q111_102,q111_101] q111_103 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_104 : Pass true q111_104 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_105 : Slice true [q111_93,q111_104,q111_103] q111_105 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_106 : Pass true q111_106 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_107 : Slice true [q111_106] q111_107 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_108 : Pass true q111_108 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_109 : Slice true [q111_108,q111_107] q111_109 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_110 : Pass true q111_110 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_111 : Pass true q111_111 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_112 : Slice true [q111_111] q111_112 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_113 : Pass true q111_113 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_114 : Pass true q111_114 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_115 : Pass true q111_115 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_116 : Slice true [q111_115,q111_114,q111_113] q111_116 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_117 : Pass true q111_117 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_118 : Pass true q111_118 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_119 : Pass true q111_119 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_120 : Pass true q111_120 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_121 : Slice true [q111_119,q111_118] q111_121 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_122 : Pass true q111_122 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_123 : Slice true [q111_122,q111_121,q111_120] q111_123 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_124 : Slice true [q111_117,q111_116] q111_124 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_125 : Pass true q111_125 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_126 : Slice true [q111_125] q111_126 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_127 : Slice true [q111_112] q111_127 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_128 : Slice true [q111_124,q111_123,q111_126] q111_128 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_129 : Pass true q111_129 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_130 : Pass true q111_130 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_131 : Pass true q111_131 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_132 : Slice true [q111_131,q111_130] q111_132 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_133 : Pass true q111_133 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_134 : Slice true [q111_129] q111_134 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_135 : Slice true [q111_132] q111_135 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_136 : Pass true q111_136 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_137 : Pass true q111_137 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_138 : Pass true q111_138 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_139 : Pass true q111_139 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_140 : Slice true [q111_137] q111_140 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_141 : Pass true q111_141 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_142 : Slice true [q111_141] q111_142 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_143 : Slice true [q111_142] q111_143 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_144 : Slice true [q111_139,q111_138,q111_140] q111_144 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_145 : Slice true [q111_143] q111_145 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_146 : Slice true [q111_136] q111_146 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_147 : Pass true q111_147 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_148 : Slice true [q111_145,q111_144,q111_147,q111_146] q111_148 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_149 : Pass true q111_149 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_150 : Slice true [q111_110,q111_109,q111_128,q111_127] q111_150 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_151 : Slice true [q111_135,q111_134,q111_133] q111_151 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_152 : Slice true [q111_17,q111_90,q111_89] q111_152 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_153 : Slice true [q111_148,q111_149] q111_153 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_154 : Pass true q111_154 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_155 : Pass true q111_155 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_156 : Pass true q111_156 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_157 : Pass true q111_157 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_158 : Slice true [q111_157] q111_158 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_159 : Slice true [q111_158] q111_159 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_160 : Pass true q111_160 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_161 : Slice true [q111_159,q111_160] q111_161 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_162 : Pass true q111_162 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_163 : Pass true q111_163 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_164 : Pass true q111_164 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_165 : Pass true q111_165 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_166 : Pass true q111_166 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_167 : Slice true [q111_166] q111_167 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_168 : Pass true q111_168 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_169 : Pass true q111_169 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_170 : Pass true q111_170 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_171 : Pass true q111_171 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_172 : Slice true [q111_170,q111_169] q111_172 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_173 : Pass true q111_173 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_174 : Slice true [q111_171,q111_172] q111_174 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_175 : Slice true [q111_173,q111_174] q111_175 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_176 : Pass true q111_176 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_177 : Slice true [q111_176,q111_175] q111_177 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_178 : Pass true q111_178 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_179 : Pass true q111_179 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_180 : Slice true [q111_179] q111_180 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_181 : Slice true [q111_180] q111_181 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_182 : Slice true [q111_164] q111_182 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_183 : Slice true [q111_165,q111_168,q111_167] q111_183 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_184 : Slice true [q111_181,q111_178,q111_177,q111_183,q111_182] q111_184 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_185 : Pass true q111_185 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_186 : Slice true [q111_161,q111_163,q111_162] q111_186 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_187 : Slice true [q111_184,q111_185,q111_186] q111_187 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_188 : Slice true [q111_155,q111_156] q111_188 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_189 : Slice true [q111_105,q111_154,q111_153,q111_152,q111_151,q111_150] q111_189 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_190 : Pass true q111_190 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_191 : Slice true [q111_190] q111_191 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_192 : Pass true q111_192 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_193 : Pass true q111_193 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_194 : Pass true q111_194 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_195 : Slice true [q111_194] q111_195 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_196 : Pass true q111_196 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_197 : Pass true q111_197 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_198 : Slice true [q111_192,q111_193] q111_198 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_199 : Slice true [q111_195] q111_199 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_200 : Slice true [q111_196,q111_197] q111_200 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_201 : Pass true q111_201 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_202 : Pass true q111_202 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_203 : Slice true [q111_201,q111_202] q111_203 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_204 : Pass true q111_204 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_205 : Slice true [q111_200,q111_199,q111_198] q111_205 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_206 : Slice true [q111_203,q111_204,q111_205] q111_206 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_207 : Pass true q111_207 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_208 : Slice true [q111_207] q111_208 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_209 : Slice true [q111_191] q111_209 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_210 : Slice true [q111_208] q111_210 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_211 : Pass true q111_211 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_212 : Pass true q111_212 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_213 : Slice true [q111_211,q111_212] q111_213 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_214 : Pass true q111_214 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_215 : Slice true [q111_214] q111_215 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_216 : Pass true q111_216 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_217 : Slice true [q111_216] q111_217 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_218 : Pass true q111_218 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_219 : Pass true q111_219 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_220 : Slice true [q111_218] q111_220 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_221 : Slice true [q111_217] q111_221 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_222 : Pass true q111_222 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_223 : Slice true [q111_222] q111_223 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_224 : Pass true q111_224 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_225 : Slice true [q111_224] q111_225 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_226 : Pass true q111_226 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_227 : Slice true [q111_225] q111_227 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_228 : Pass true q111_228 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_229 : Slice true [q111_226,q111_228,q111_227] q111_229 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_230 : Slice true [q111_221,q111_220,q111_219] q111_230 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_231 : Pass true q111_231 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_232 : Slice true [q111_223,q111_231,q111_230,q111_229] q111_232 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_233 : Pass true q111_233 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_234 : Slice true [q111_232] q111_234 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_235 : Slice true [q111_233] q111_235 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_236 : Pass true q111_236 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_237 : Pass true q111_237 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_238 : Pass true q111_238 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_239 : Pass true q111_239 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_240 : Pass true q111_240 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_241 : Pass true q111_241 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_242 : Pass true q111_242 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_243 : Slice true [q111_241] q111_243 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_244 : Pass true q111_244 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_245 : Slice true [q111_244,q111_243,q111_242] q111_245 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_246 : Pass true q111_246 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_247 : Pass true q111_247 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_248 : Pass true q111_248 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_249 : Slice true [q111_247,q111_246,q111_248] q111_249 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_250 : Slice true [q111_249] q111_250 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_251 : Slice true [q111_250] q111_251 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_252 : Pass true q111_252 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_253 : Pass true q111_253 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_254 : Slice true [q111_251] q111_254 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_255 : Pass true q111_255 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_256 : Slice true [q111_252,q111_253] q111_256 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_257 : Pass true q111_257 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_258 : Slice true [q111_256,q111_255,q111_254] q111_258 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_259 : Slice true [q111_245] q111_259 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_260 : Slice true [q111_239,q111_240] q111_260 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_261 : Slice true [q111_238] q111_261 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_262 : Pass true q111_262 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_263 : Slice true [q111_261,q111_260,q111_259,q111_258,q111_257] q111_263 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_264 : Pass true q111_264 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_265 : Pass true q111_265 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_266 : Slice true [q111_265,q111_264,q111_263,q111_262] q111_266 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_267 : Slice true [q111_237,q111_236,q111_235,q111_234] q111_267 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_268 : Slice true [q111_215] q111_268 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_269 : Pass true q111_269 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_270 : Pass true q111_270 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_271 : Pass true q111_271 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_272 : Slice true [q111_270] q111_272 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_273 : Slice true [q111_271,q111_272] q111_273 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_274 : Pass true q111_274 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_275 : Slice true [q111_274,q111_273] q111_275 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_276 : Slice true [q111_275] q111_276 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_277 : Slice true [q111_276] q111_277 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_278 : Pass true q111_278 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_279 : Pass true q111_279 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_280 : Slice true [q111_278] q111_280 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_281 : Slice true [q111_279,q111_280] q111_281 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_282 : Pass true q111_282 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_283 : Pass true q111_283 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_284 : Pass true q111_284 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_285 : Slice true [q111_283] q111_285 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_286 : Pass true q111_286 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_287 : Pass true q111_287 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_288 : Pass true q111_288 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_289 : Pass true q111_289 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_290 : Slice true [q111_289,q111_288,q111_287] q111_290 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_291 : Slice true [q111_286,q111_285,q111_284] q111_291 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_292 : Pass true q111_292 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_293 : Slice true [q111_292] q111_293 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_294 : Slice true [q111_282,q111_291,q111_290] q111_294 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_295 : Slice true [q111_293] q111_295 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_296 : Pass true q111_296 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_297 : Pass true q111_297 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_298 : Pass true q111_298 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_299 : Slice true [q111_298] q111_299 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_300 : Slice true [q111_299] q111_300 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_301 : Slice true [q111_300] q111_301 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_302 : Pass true q111_302 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_303 : Pass true q111_303 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_304 : Slice true [q111_303] q111_304 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_305 : Pass true q111_305 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_306 : Pass true q111_306 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_307 : Pass true q111_307 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_308 : Pass true q111_308 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_309 : Slice true [q111_305,q111_307,q111_306] q111_309 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_310 : Pass true q111_310 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_311 : Pass true q111_311 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_312 : Slice true [q111_304] q111_312 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_313 : Slice true [q111_310,q111_309,q111_308] q111_313 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_314 : Slice true [q111_311] q111_314 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_315 : Pass true q111_315 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_316 : Slice true [q111_315] q111_316 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_317 : Pass true q111_317 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_318 : Pass true q111_318 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_319 : Slice true [q111_314,q111_313,q111_312] q111_319 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_320 : Pass true q111_320 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_321 : Pass true q111_321 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_322 : Pass true q111_322 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_323 : Pass true q111_323 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_324 : Pass true q111_324 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_325 : Pass true q111_325 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_326 : Pass true q111_326 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_327 : Pass true q111_327 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_328 : Pass true q111_328 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_329 : Slice true [q111_328,q111_327] q111_329 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_330 : Slice true [q111_326,q111_325,q111_324,q111_323,q111_322,q111_321,q111_320] q111_330 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_331 : Pass true q111_331 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_332 : Pass true q111_332 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_333 : Pass true q111_333 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_334 : Pass true q111_334 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_335 : Pass true q111_335 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_336 : Pass true q111_336 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_337 : Slice true [q111_336,q111_335,q111_334] q111_337 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_338 : Slice true [q111_333,q111_332,q111_337] q111_338 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_339 : Pass true q111_339 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_340 : Pass true q111_340 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_341 : Pass true q111_341 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_342 : Pass true q111_342 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_343 : Pass true q111_343 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_344 : Slice true [q111_343,q111_342,q111_341,q111_340,q111_339,q111_338] q111_344 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_345 : Slice true [q111_329,q111_331,q111_330] q111_345 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_346 : Pass true q111_346 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_347 : Pass true q111_347 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_348 : Pass true q111_348 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_349 : Pass true q111_349 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_350 : Slice true [q111_347,q111_349,q111_348] q111_350 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_351 : Slice true [q111_350] q111_351 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_352 : Slice true [q111_351] q111_352 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_353 : Slice true [q111_352] q111_353 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_354 : Slice true [q111_346] q111_354 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_355 : Slice true [q111_345,q111_344] q111_355 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_356 : Pass true q111_356 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_357 : Pass true q111_357 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_358 : Pass true q111_358 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_359 : Slice true [q111_358] q111_359 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_360 : Slice true [q111_357] q111_360 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_361 : Slice true [q111_356] q111_361 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_362 : Pass true q111_362 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_363 : Pass true q111_363 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_364 : Slice true [q111_363,q111_362] q111_364 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_365 : Pass true q111_365 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_366 : Pass true q111_366 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_367 : Slice true [q111_361,q111_360,q111_359] q111_367 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_368 : Slice true [q111_364] q111_368 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_369 : Slice true [q111_368,q111_367,q111_366,q111_365] q111_369 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_370 : Slice true [q111_302,q111_301] q111_370 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_371 : Slice true [q111_319,q111_318,q111_317,q111_316] q111_371 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_372 : Slice true [q111_355,q111_354,q111_353] q111_372 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_373 : Pass true q111_373 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_374 : Pass true q111_374 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_375 : Slice true [q111_297] q111_375 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_376 : Pass true q111_376 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_377 : Pass true q111_377 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_378 : Pass true q111_378 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_379 : Pass true q111_379 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_380 : Pass true q111_380 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_381 : Pass true q111_381 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_382 : Pass true q111_382 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_383 : Slice true [q111_380,q111_381] q111_383 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_384 : Slice true [q111_379] q111_384 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_385 : Pass true q111_385 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_386 : Slice true [q111_385] q111_386 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_387 : Slice true [q111_386] q111_387 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_388 : Pass true q111_388 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_389 : Pass true q111_389 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_390 : Slice true [q111_388] q111_390 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_391 : Slice true [q111_389] q111_391 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_392 : Pass true q111_392 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_393 : Pass true q111_393 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_394 : Slice true [q111_393] q111_394 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_395 : Slice true [q111_394] q111_395 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_396 : Slice true [q111_395] q111_396 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_397 : Slice true [q111_392,q111_391,q111_390] q111_397 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_398 : Slice true [q111_397,q111_396] q111_398 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_399 : Pass true q111_399 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_400 : Pass true q111_400 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_401 : Pass true q111_401 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_402 : Slice true [q111_401,q111_400,q111_399,q111_398] q111_402 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_403 : Pass true q111_403 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_404 : Pass true q111_404 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_405 : Pass true q111_405 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_406 : Pass true q111_406 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_407 : Pass true q111_407 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_408 : Slice true [q111_384,q111_383,q111_382] q111_408 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_409 : Slice true [q111_387] q111_409 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_410 : Slice true [q111_407,q111_406,q111_405] q111_410 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_411 : Slice true [q111_378] q111_411 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_412 : Pass true q111_412 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_413 : Slice true [q111_404,q111_403,q111_402,q111_411,q111_410,q111_409,q111_408] q111_413 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_414 : Slice true [q111_412] q111_414 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_415 : Pass true q111_415 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_416 : Pass true q111_416 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_417 : Slice true [q111_415] q111_417 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_418 : Slice true [q111_416] q111_418 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_419 : Pass true q111_419 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_420 : Slice true [q111_418,q111_417] q111_420 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_421 : Pass true q111_421 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_422 : Pass true q111_422 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_423 : Pass true q111_423 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_424 : Slice true [q111_423] q111_424 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_425 : Slice true [q111_424] q111_425 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_426 : Slice true [q111_422,q111_425] q111_426 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_427 : Pass true q111_427 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_428 : Pass true q111_428 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_429 : Pass true q111_429 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_430 : Slice true [q111_429,q111_428] q111_430 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_431 : Slice true [q111_427,q111_426] q111_431 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_432 : Slice true [q111_431,q111_430] q111_432 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_433 : Slice true [q111_421,q111_420,q111_419] q111_433 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_434 : Pass true q111_434 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_435 : Pass true q111_435 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_436 : Pass true q111_436 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_437 : Pass true q111_437 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_438 : Slice true [q111_437] q111_438 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_439 : Slice true [q111_296,q111_295,q111_294] q111_439 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_440 : Slice true [q111_414,q111_413] q111_440 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_441 : Slice true [q111_377,q111_376,q111_375,q111_374,q111_373,q111_372,q111_371,q111_370,q111_369] q111_441 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_442 : Slice true [q111_435,q111_434,q111_433,q111_432] q111_442 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_443 : Pass true q111_443 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_444 : Pass true q111_444 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_445 : Slice true [q111_444,q111_443] q111_445 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_446 : Pass true q111_446 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_447 : Slice true [q111_446] q111_447 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_448 : Pass true q111_448 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_449 : Slice true [q111_445,q111_447] q111_449 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_450 : Slice true [q111_448] q111_450 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_451 : Slice true [q111_450,q111_449] q111_451 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_452 : Pass true q111_452 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_453 : Pass true q111_453 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_454 : Slice true [q111_452] q111_454 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_455 : Slice true [q111_454,q111_453] q111_455 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_456 : Pass true q111_456 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_457 : Pass true q111_457 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_458 : Slice true [q111_456,q111_455] q111_458 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_459 : Pass true q111_459 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_460 : Pass true q111_460 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_461 : Slice true [q111_459] q111_461 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_462 : Slice true [q111_461,q111_460] q111_462 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_463 : Pass true q111_463 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_464 : Pass true q111_464 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_465 : Slice true [q111_464] q111_465 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_466 : Pass true q111_466 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_467 : Pass true q111_467 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_468 : Pass true q111_468 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_469 : Pass true q111_469 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_470 : Pass true q111_470 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_471 : Pass true q111_471 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_472 : Slice true [q111_471] q111_472 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_473 : Slice true [q111_469] q111_473 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_474 : Pass true q111_474 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_475 : Slice true [q111_470] q111_475 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_476 : Slice true [q111_465,q111_467,q111_466] q111_476 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_477 : Slice true [q111_468] q111_477 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_478 : Slice true [q111_463,q111_462] q111_478 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_479 : Slice true [q111_477,q111_476,q111_475,q111_474,q111_473,q111_472] q111_479 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_480 : Slice true [q111_479,q111_478] q111_480 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_481 : Pass true q111_481 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_482 : Pass true q111_482 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_483 : Slice true [q111_482] q111_483 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_484 : Pass true q111_484 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_485 : Pass true q111_485 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_486 : Pass true q111_486 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_487 : Slice true [q111_486] q111_487 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_488 : Slice true [q111_485] q111_488 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_489 : Pass true q111_489 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_490 : Pass true q111_490 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_491 : Pass true q111_491 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_492 : Slice true [q111_481] q111_492 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_493 : Pass true q111_493 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_494 : Slice true [q111_484,q111_483,q111_493,q111_492,q111_491,q111_490,q111_489,q111_488,q111_487] q111_494 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_495 : Pass true q111_495 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_496 : Pass true q111_496 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_497 : Slice true [q111_496] q111_497 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_498 : Pass true q111_498 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_499 : Slice true [q111_497] q111_499 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_500 : Slice true [q111_498] q111_500 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_501 : Slice true [q111_500,q111_499] q111_501 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_502 : Slice true [q111_495,q111_501] q111_502 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_503 : Pass true q111_503 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_504 : Slice true [q111_502] q111_504 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_505 : Slice true [q111_503] q111_505 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_506 : Slice true [q111_436,q111_442,q111_441,q111_440,q111_439,q111_438] q111_506 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_507 : Slice true [q111_451] q111_507 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_508 : Slice true [q111_505,q111_504] q111_508 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_509 : Slice true [q111_458,q111_457,q111_480] q111_509 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_510 : Pass true q111_510 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_511 : Pass true q111_511 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_512 : Slice true [q111_511] q111_512 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_513 : Slice true [q111_510] q111_513 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_514 : Pass true q111_514 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_515 : Pass true q111_515 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_516 : Slice true [q111_515] q111_516 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_517 : Pass true q111_517 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_518 : Slice true [q111_517] q111_518 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_519 : Pass true q111_519 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_520 : Pass true q111_520 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_521 : Slice true [q111_519,q111_520] q111_521 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_522 : Slice true [q111_516] q111_522 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_523 : Pass true q111_523 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_524 : Slice true [q111_523] q111_524 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_525 : Slice true [q111_524] q111_525 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_526 : Pass true q111_526 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_527 : Pass true q111_527 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_528 : Pass true q111_528 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_529 : Slice true [q111_526] q111_529 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_530 : Slice true [q111_528,q111_527] q111_530 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_531 : Slice true [q111_530,q111_529] q111_531 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_532 : Slice true [q111_531] q111_532 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_533 : Slice true [q111_514,q111_513,q111_512] q111_533 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_534 : Slice true [q111_518,q111_522,q111_521] q111_534 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_535 : Pass true q111_535 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_536 : Slice true [q111_525,q111_532,q111_534,q111_533] q111_536 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_537 : Pass true q111_537 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_538 : Pass true q111_538 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_539 : Pass true q111_539 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_540 : Slice true [q111_535,q111_536] q111_540 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_541 : Slice true [q111_281,q111_494,q111_509,q111_508,q111_507,q111_506] q111_541 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_542 : Slice true [q111_277,q111_537,q111_539,q111_538,q111_541,q111_540] q111_542 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_543 : Slice true [q111_542] q111_543 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_544 : Slice true [q111_269,q111_268,q111_267,q111_266] q111_544 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_545 : Pass true q111_545 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_546 : Slice true [q111_545] q111_546 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_547 : Pass true q111_547 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_548 : Slice true [q111_547] q111_548 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_549 : Slice true [q111_548] q111_549 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_550 : Slice true [q111_546] q111_550 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_551 : Pass true q111_551 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_552 : Slice true [q111_551] q111_552 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_553 : Pass true q111_553 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_554 : Slice true [q111_552] q111_554 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_555 : Slice true [q111_554,q111_553] q111_555 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_556 : Pass true q111_556 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_557 : Pass true q111_557 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_558 : Pass true q111_558 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_559 : Slice true [q111_556,q111_558,q111_557] q111_559 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_560 : Pass true q111_560 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_561 : Slice true [q111_559,q111_560] q111_561 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_562 : Pass true q111_562 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_563 : Pass true q111_563 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_564 : Pass true q111_564 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_565 : Slice true [q111_564,q111_563,q111_562] q111_565 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_566 : Pass true q111_566 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_567 : Slice true [q111_566] q111_567 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_568 : Pass true q111_568 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_569 : Pass true q111_569 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_570 : Pass true q111_570 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_571 : Slice true [q111_570] q111_571 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_572 : Slice true [q111_568] q111_572 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_573 : Slice true [q111_569,q111_571,q111_572] q111_573 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_574 : Slice true [q111_565] q111_574 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_575 : Slice true [q111_573] q111_575 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_576 : Pass true q111_576 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_577 : Pass true q111_577 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_578 : Pass true q111_578 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_579 : Slice true [q111_577,q111_578] q111_579 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_580 : Slice true [q111_567,q111_576,q111_575,q111_574] q111_580 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_581 : Slice true [q111_580,q111_579] q111_581 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_582 : Slice true [q111_581] q111_582 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_583 : Slice true [q111_561,q111_582] q111_583 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_584 : Slice true [q111_550,q111_549] q111_584 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_585 : Slice true [q111_555,q111_584,q111_583] q111_585 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_586 : Pass true q111_586 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_587 : Pass true q111_587 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_588 : Slice true [q111_587] q111_588 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_589 : Pass true q111_589 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_590 : Slice true [q111_589] q111_590 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_591 : Pass true q111_591 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_592 : Slice true [q111_590,q111_591] q111_592 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_593 : Slice true [q111_588] q111_593 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_594 : Slice true [q111_592,q111_586,q111_593] q111_594 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_595 : Slice true [q111_585] q111_595 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_596 : Pass true q111_596 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_597 : Pass true q111_597 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_598 : Slice true [q111_597,q111_596] q111_598 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_599 : Pass true q111_599 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_600 : Slice true [q111_599] q111_600 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_601 : Slice true [q111_600] q111_601 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_602 : Slice true [q111_601] q111_602 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_603 : Slice true [q111_598] q111_603 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_604 : Pass true q111_604 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_605 : Slice true [q111_604] q111_605 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_606 : Pass true q111_606 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_607 : Slice true [q111_606] q111_607 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_608 : Pass true q111_608 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_609 : Slice true [q111_608] q111_609 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_610 : Pass true q111_610 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_611 : Slice true [q111_610] q111_611 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_612 : Pass true q111_612 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_613 : Slice true [q111_612] q111_613 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_614 : Slice true [q111_609] q111_614 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_615 : Slice true [q111_611,q111_613,q111_614] q111_615 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_616 : Pass true q111_616 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_617 : Slice true [q111_616] q111_617 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_618 : Slice true [q111_605,q111_607,q111_615] q111_618 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_619 : Pass true q111_619 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_620 : Slice true [q111_619] q111_620 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_621 : Slice true [q111_620] q111_621 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_622 : Pass true q111_622 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_623 : Slice true [q111_622,q111_621] q111_623 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_624 : Slice true [q111_623] q111_624 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_625 : Slice true [q111_617,q111_618,q111_624] q111_625 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_626 : Pass true q111_626 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_627 : Pass true q111_627 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_628 : Pass true q111_628 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_629 : Slice true [q111_628] q111_629 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_630 : Slice true [q111_629] q111_630 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_631 : Pass true q111_631 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_632 : Pass true q111_632 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_633 : Slice true [q111_632] q111_633 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_634 : Slice true [q111_633] q111_634 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_635 : Slice true [q111_631] q111_635 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_636 : Pass true q111_636 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_637 : Pass true q111_637 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_638 : Pass true q111_638 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_639 : Slice true [q111_638] q111_639 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_640 : Slice true [q111_637,q111_636,q111_639] q111_640 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_641 : Pass true q111_641 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_642 : Slice true [q111_640,q111_641] q111_642 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_643 : Slice true [q111_642] q111_643 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_644 : Slice true [q111_643] q111_644 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_645 : Slice true [q111_630] q111_645 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_646 : Pass true q111_646 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_647 : Slice true [q111_635,q111_634,q111_645,q111_644] q111_647 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_648 : Slice true [q111_626,q111_627,q111_646,q111_647] q111_648 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_649 : Pass true q111_649 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_650 : Slice true [q111_649] q111_650 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_651 : Pass true q111_651 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_652 : Pass true q111_652 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_653 : Pass true q111_653 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_654 : Slice true [q111_650,q111_652,q111_651] q111_654 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_655 : Pass true q111_655 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_656 : Pass true q111_656 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_657 : Pass true q111_657 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_658 : Pass true q111_658 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_659 : Pass true q111_659 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_660 : Slice true [q111_659] q111_660 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_661 : Slice true [q111_654,q111_653,q111_656,q111_655] q111_661 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_662 : Slice true [q111_657,q111_658,q111_660] q111_662 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_663 : Slice true [q111_662,q111_661] q111_663 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_664 : Slice true [q111_663] q111_664 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_665 : Slice true [q111_602,q111_603,q111_625] q111_665 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_666 : Slice true [q111_206,q111_210,q111_209,q111_213] q111_666 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_667 : Slice true [q111_594,q111_544,q111_543,q111_595] q111_667 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_668 : Pass true q111_668 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_669 : Slice true [q111_668] q111_669 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_670 : Pass true q111_670 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_671 : Slice true [q111_669,q111_670] q111_671 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_672 : Pass true q111_672 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_673 : Pass true q111_673 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_674 : Slice true [q111_673] q111_674 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_675 : Slice true [q111_674] q111_675 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_676 : Slice true [q111_675] q111_676 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_677 : Slice true [q111_672] q111_677 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_678 : Pass true q111_678 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_679 : Slice true [q111_676,q111_677] q111_679 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_680 : Pass true q111_680 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_681 : Pass true q111_681 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_682 : Pass true q111_682 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_683 : Pass true q111_683 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_684 : Slice true [q111_681] q111_684 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_685 : Slice true [q111_682,q111_683] q111_685 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_686 : Slice true [q111_685,q111_684] q111_686 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_687 : Pass true q111_687 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_688 : Pass true q111_688 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_689 : Pass true q111_689 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_690 : Slice true [q111_689] q111_690 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_691 : Slice true [q111_690] q111_691 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_692 : Slice true [q111_691] q111_692 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_693 : Pass true q111_693 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_694 : Pass true q111_694 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_695 : Slice true [q111_694] q111_695 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_696 : Slice true [q111_692,q111_693] q111_696 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_697 : Slice true [q111_695,q111_688,q111_696] q111_697 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_698 : Pass true q111_698 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_699 : Pass true q111_699 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_700 : Slice true [q111_699] q111_700 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_701 : Slice true [q111_698] q111_701 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_702 : Slice true [q111_697,q111_700,q111_701] q111_702 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_703 : Slice true [q111_687,q111_702] q111_703 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_704 : Slice true [q111_686,q111_680,q111_679,q111_678,q111_703] q111_704 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_705 : Slice true [q111_671] q111_705 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_706 : Pass true q111_706 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_707 : Pass true q111_707 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_708 : Pass true q111_708 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_709 : Slice true [q111_708] q111_709 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_710 : Slice true [q111_709] q111_710 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_711 : Pass true q111_711 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_712 : Slice true [q111_710,q111_707,q111_711] q111_712 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_713 : Slice true [q111_712] q111_713 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_714 : Pass true q111_714 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_715 : Slice true [q111_705,q111_704] q111_715 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_716 : Slice true [q111_188,q111_187,q111_11,q111_10,q111_189] q111_716 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_717 : Slice true [q111_706,q111_713,q111_715,q111_714] q111_717 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_718 : Slice true [q111_648,q111_664,q111_665,q111_667,q111_666] q111_718 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_719 : Pass true q111_719 := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem c111_720 : Slice true [q111_718,q111_717,q111_716,q111_719] q111_720 := by decide +kernel

private theorem t3_5 : Pass false q3_5 :=
  linkSlices false q3_5 [⟨q3_1,c3_1⟩,⟨q3_0,c3_0⟩,⟨q3_2,c3_2⟩,⟨q3_3,c3_3⟩] c3_5

private theorem t3_7 : Pass false q3_7 :=
  linkSlices false q3_7 [⟨q3_5,t3_5⟩,⟨q3_4,c3_4⟩,⟨q3_6,c3_6⟩] c3_7

private theorem t3_8 : Pass false q3_8 :=
  linkSlices false q3_8 [⟨q3_7,t3_7⟩] c3_8

private theorem t21_2 : Pass false q21_2 :=
  linkSlices false q21_2 [⟨q21_1,c21_1⟩] c21_2

private theorem t21_6 : Pass false q21_6 :=
  linkSlices false q21_6 [⟨q21_4,c21_4⟩] c21_6

private theorem t21_8 : Pass false q21_8 :=
  linkSlices false q21_8 [⟨q21_7,c21_7⟩] c21_8

private theorem t21_9 : Pass false q21_9 :=
  linkSlices false q21_9 [⟨q21_8,t21_8⟩] c21_9

private theorem t21_10 : Pass false q21_10 :=
  linkSlices false q21_10 [⟨q21_9,t21_9⟩] c21_10

private theorem t21_11 : Pass false q21_11 :=
  linkSlices false q21_11 [⟨q21_3,c21_3⟩,⟨q21_2,t21_2⟩] c21_11

private theorem t21_12 : Pass false q21_12 :=
  linkSlices false q21_12 [⟨q21_6,t21_6⟩,⟨q21_5,c21_5⟩] c21_12

private theorem t21_13 : Pass false q21_13 :=
  linkSlices false q21_13 [⟨q21_10,t21_10⟩,⟨q21_12,t21_12⟩,⟨q21_11,t21_11⟩] c21_13

private theorem t21_15 : Pass false q21_15 :=
  linkSlices false q21_15 [⟨q21_14,c21_14⟩] c21_15

private theorem t21_20 : Pass false q21_20 :=
  linkSlices false q21_20 [⟨q21_17,c21_17⟩,⟨q21_18,c21_18⟩,⟨q21_19,c21_19⟩] c21_20

private theorem t21_22 : Pass false q21_22 :=
  linkSlices false q21_22 [⟨q21_21,c21_21⟩] c21_22

private theorem t21_25 : Pass false q21_25 :=
  linkSlices false q21_25 [⟨q21_24,c21_24⟩] c21_25

private theorem t21_26 : Pass false q21_26 :=
  linkSlices false q21_26 [⟨q21_25,t21_25⟩] c21_26

private theorem t21_27 : Pass false q21_27 :=
  linkSlices false q21_27 [⟨q21_23,c21_23⟩,⟨q21_26,t21_26⟩] c21_27

private theorem t21_28 : Pass false q21_28 :=
  linkSlices false q21_28 [⟨q21_22,t21_22⟩] c21_28

private theorem t21_29 : Pass false q21_29 :=
  linkSlices false q21_29 [⟨q21_28,t21_28⟩,⟨q21_27,t21_27⟩] c21_29

private theorem t21_30 : Pass false q21_30 :=
  linkSlices false q21_30 [⟨q21_29,t21_29⟩] c21_30

private theorem t21_32 : Pass false q21_32 :=
  linkSlices false q21_32 [⟨q21_15,t21_15⟩,⟨q21_16,c21_16⟩] c21_32

private theorem t21_33 : Pass false q21_33 :=
  linkSlices false q21_33 [⟨q21_20,t21_20⟩,⟨q21_30,t21_30⟩] c21_33

private theorem t21_37 : Pass false q21_37 :=
  linkSlices false q21_37 [⟨q21_36,c21_36⟩] c21_37

private theorem t21_39 : Pass false q21_39 :=
  linkSlices false q21_39 [⟨q21_33,t21_33⟩,⟨q21_32,t21_32⟩,⟨q21_31,c21_31⟩,⟨q21_34,c21_34⟩] c21_39

private theorem t21_40 : Pass false q21_40 :=
  linkSlices false q21_40 [⟨q21_35,c21_35⟩,⟨q21_37,t21_37⟩] c21_40

private theorem t21_44 : Pass false q21_44 :=
  linkSlices false q21_44 [⟨q21_42,c21_42⟩,⟨q21_43,c21_43⟩] c21_44

private theorem t21_46 : Pass false q21_46 :=
  linkSlices false q21_46 [⟨q21_45,c21_45⟩] c21_46

private theorem t21_51 : Pass false q21_51 :=
  linkSlices false q21_51 [⟨q21_49,c21_49⟩] c21_51

private theorem t21_52 : Pass false q21_52 :=
  linkSlices false q21_52 [⟨q21_50,c21_50⟩] c21_52

private theorem t21_53 : Pass false q21_53 :=
  linkSlices false q21_53 [⟨q21_52,t21_52⟩,⟨q21_51,t21_51⟩] c21_53

private theorem t21_54 : Pass false q21_54 :=
  linkSlices false q21_54 [⟨q21_53,t21_53⟩] c21_54

private theorem t21_55 : Pass false q21_55 :=
  linkSlices false q21_55 [⟨q21_48,c21_48⟩,⟨q21_47,c21_47⟩] c21_55

private theorem t21_56 : Pass false q21_56 :=
  linkSlices false q21_56 [⟨q21_54,t21_54⟩,⟨q21_55,t21_55⟩] c21_56

private theorem t21_58 : Pass false q21_58 :=
  linkSlices false q21_58 [⟨q21_57,c21_57⟩] c21_58

private theorem t21_61 : Pass false q21_61 :=
  linkSlices false q21_61 [⟨q21_59,c21_59⟩,⟨q21_58,t21_58⟩] c21_61

private theorem t21_64 : Pass false q21_64 :=
  linkSlices false q21_64 [⟨q21_63,c21_63⟩] c21_64

private theorem t21_65 : Pass false q21_65 :=
  linkSlices false q21_65 [⟨q21_64,t21_64⟩] c21_65

private theorem t21_66 : Pass false q21_66 :=
  linkSlices false q21_66 [⟨q21_62,c21_62⟩,⟨q21_61,t21_61⟩,⟨q21_60,c21_60⟩] c21_66

private theorem t21_68 : Pass false q21_68 :=
  linkSlices false q21_68 [⟨q21_66,t21_66⟩,⟨q21_65,t21_65⟩] c21_68

private theorem t21_70 : Pass false q21_70 :=
  linkSlices false q21_70 [⟨q21_67,c21_67⟩] c21_70

private theorem t21_73 : Pass false q21_73 :=
  linkSlices false q21_73 [⟨q21_72,c21_72⟩,⟨q21_71,c21_71⟩] c21_73

private theorem t21_75 : Pass false q21_75 :=
  linkSlices false q21_75 [⟨q21_70,t21_70⟩,⟨q21_69,c21_69⟩,⟨q21_68,t21_68⟩] c21_75

private theorem t21_77 : Pass false q21_77 :=
  linkSlices false q21_77 [⟨q21_76,c21_76⟩] c21_77

private theorem t21_78 : Pass false q21_78 :=
  linkSlices false q21_78 [⟨q21_77,t21_77⟩] c21_78

private theorem t21_79 : Pass false q21_79 :=
  linkSlices false q21_79 [⟨q21_73,t21_73⟩,⟨q21_75,t21_75⟩,⟨q21_74,c21_74⟩] c21_79

private theorem t21_80 : Pass false q21_80 :=
  linkSlices false q21_80 [⟨q21_78,t21_78⟩,⟨q21_79,t21_79⟩] c21_80

private theorem t21_83 : Pass false q21_83 :=
  linkSlices false q21_83 [⟨q21_82,c21_82⟩] c21_83

private theorem t21_84 : Pass false q21_84 :=
  linkSlices false q21_84 [⟨q21_83,t21_83⟩] c21_84

private theorem t21_85 : Pass false q21_85 :=
  linkSlices false q21_85 [⟨q21_81,c21_81⟩] c21_85

private theorem t21_88 : Pass false q21_88 :=
  linkSlices false q21_88 [⟨q21_87,c21_87⟩] c21_88

private theorem t21_92 : Pass false q21_92 :=
  linkSlices false q21_92 [⟨q21_89,c21_89⟩,⟨q21_88,t21_88⟩] c21_92

private theorem t21_93 : Pass false q21_93 :=
  linkSlices false q21_93 [⟨q21_90,c21_90⟩,⟨q21_92,t21_92⟩,⟨q21_91,c21_91⟩] c21_93

private theorem t21_94 : Pass false q21_94 :=
  linkSlices false q21_94 [⟨q21_86,c21_86⟩] c21_94

private theorem t21_99 : Pass false q21_99 :=
  linkSlices false q21_99 [⟨q21_95,c21_95⟩,⟨q21_94,t21_94⟩,⟨q21_93,t21_93⟩,⟨q21_97,c21_97⟩,⟨q21_96,c21_96⟩] c21_99

private theorem t21_102 : Pass false q21_102 :=
  linkSlices false q21_102 [⟨q21_98,c21_98⟩] c21_102

private theorem t21_103 : Pass false q21_103 :=
  linkSlices false q21_103 [⟨q21_102,t21_102⟩,⟨q21_101,c21_101⟩,⟨q21_100,c21_100⟩,⟨q21_99,t21_99⟩] c21_103

private theorem t21_105 : Pass false q21_105 :=
  linkSlices false q21_105 [⟨q21_104,c21_104⟩] c21_105

private theorem t21_108 : Pass false q21_108 :=
  linkSlices false q21_108 [⟨q21_106,c21_106⟩,⟨q21_107,c21_107⟩] c21_108

private theorem t21_109 : Pass false q21_109 :=
  linkSlices false q21_109 [⟨q21_108,t21_108⟩] c21_109

private theorem t21_110 : Pass false q21_110 :=
  linkSlices false q21_110 [⟨q21_103,t21_103⟩] c21_110

private theorem t21_112 : Pass false q21_112 :=
  linkSlices false q21_112 [⟨q21_111,c21_111⟩] c21_112

private theorem t21_113 : Pass false q21_113 :=
  linkSlices false q21_113 [⟨q21_84,t21_84⟩,⟨q21_85,t21_85⟩] c21_113

private theorem t21_114 : Pass false q21_114 :=
  linkSlices false q21_114 [⟨q21_105,t21_105⟩,⟨q21_110,t21_110⟩,⟨q21_109,t21_109⟩,⟨q21_113,t21_113⟩,⟨q21_112,t21_112⟩] c21_114

private theorem t21_115 : Pass false q21_115 :=
  linkSlices false q21_115 [⟨q21_80,t21_80⟩] c21_115

private theorem t21_117 : Pass false q21_117 :=
  linkSlices false q21_117 [⟨q21_114,t21_114⟩,⟨q21_115,t21_115⟩] c21_117

private theorem t21_119 : Pass false q21_119 :=
  linkSlices false q21_119 [⟨q21_116,c21_116⟩,⟨q21_117,t21_117⟩] c21_119

private theorem t21_120 : Pass false q21_120 :=
  linkSlices false q21_120 [⟨q21_44,t21_44⟩,⟨q21_41,c21_41⟩,⟨q21_46,t21_46⟩] c21_120

private theorem t21_121 : Pass false q21_121 :=
  linkSlices false q21_121 [⟨q21_0,c21_0⟩,⟨q21_13,t21_13⟩,⟨q21_40,t21_40⟩,⟨q21_39,t21_39⟩,⟨q21_38,c21_38⟩] c21_121

private theorem t21_122 : Pass false q21_122 :=
  linkSlices false q21_122 [⟨q21_56,t21_56⟩,⟨q21_120,t21_120⟩,⟨q21_119,t21_119⟩,⟨q21_118,c21_118⟩] c21_122

private theorem t21_125 : Pass false q21_125 :=
  linkSlices false q21_125 [⟨q21_124,c21_124⟩] c21_125

private theorem t21_126 : Pass false q21_126 :=
  linkSlices false q21_126 [⟨q21_125,t21_125⟩] c21_126

private theorem t21_128 : Pass false q21_128 :=
  linkSlices false q21_128 [⟨q21_127,c21_127⟩,⟨q21_126,t21_126⟩] c21_128

private theorem t21_130 : Pass false q21_130 :=
  linkSlices false q21_130 [⟨q21_128,t21_128⟩] c21_130

private theorem t21_132 : Pass false q21_132 :=
  linkSlices false q21_132 [⟨q21_129,c21_129⟩,⟨q21_130,t21_130⟩,⟨q21_131,c21_131⟩] c21_132

private theorem t21_133 : Pass false q21_133 :=
  linkSlices false q21_133 [⟨q21_123,c21_123⟩] c21_133

private theorem t21_134 : Pass false q21_134 :=
  linkSlices false q21_134 [⟨q21_132,t21_132⟩,⟨q21_133,t21_133⟩] c21_134

private theorem t21_135 : Pass false q21_135 :=
  linkSlices false q21_135 [⟨q21_122,t21_122⟩,⟨q21_121,t21_121⟩,⟨q21_134,t21_134⟩] c21_135

private theorem t111_3 : Pass true q111_3 :=
  linkSlices true q111_3 [⟨q111_1,c111_1⟩,⟨q111_0,c111_0⟩] c111_3

private theorem t111_4 : Pass true q111_4 :=
  linkSlices true q111_4 [⟨q111_3,t111_3⟩,⟨q111_2,c111_2⟩] c111_4

private theorem t111_6 : Pass true q111_6 :=
  linkSlices true q111_6 [⟨q111_5,c111_5⟩] c111_6

private theorem t111_8 : Pass true q111_8 :=
  linkSlices true q111_8 [⟨q111_7,c111_7⟩,⟨q111_6,t111_6⟩] c111_8

private theorem t111_9 : Pass true q111_9 :=
  linkSlices true q111_9 [⟨q111_4,t111_4⟩,⟨q111_8,t111_8⟩] c111_9

private theorem t111_10 : Pass true q111_10 :=
  linkSlices true q111_10 [⟨q111_9,t111_9⟩] c111_10

private theorem t111_13 : Pass true q111_13 :=
  linkSlices true q111_13 [⟨q111_12,c111_12⟩] c111_13

private theorem t111_15 : Pass true q111_15 :=
  linkSlices true q111_15 [⟨q111_14,c111_14⟩] c111_15

private theorem t111_16 : Pass true q111_16 :=
  linkSlices true q111_16 [⟨q111_13,t111_13⟩,⟨q111_15,t111_15⟩] c111_16

private theorem t111_17 : Pass true q111_17 :=
  linkSlices true q111_17 [⟨q111_16,t111_16⟩] c111_17

private theorem t111_25 : Pass true q111_25 :=
  linkSlices true q111_25 [⟨q111_24,c111_24⟩] c111_25

private theorem t111_29 : Pass true q111_29 :=
  linkSlices true q111_29 [⟨q111_27,c111_27⟩] c111_29

private theorem t111_32 : Pass true q111_32 :=
  linkSlices true q111_32 [⟨q111_29,t111_29⟩,⟨q111_28,c111_28⟩] c111_32

private theorem t111_33 : Pass true q111_33 :=
  linkSlices true q111_33 [⟨q111_25,t111_25⟩,⟨q111_26,c111_26⟩] c111_33

private theorem t111_36 : Pass true q111_36 :=
  linkSlices true q111_36 [⟨q111_35,c111_35⟩] c111_36

private theorem t111_37 : Pass true q111_37 :=
  linkSlices true q111_37 [⟨q111_36,t111_36⟩] c111_37

private theorem t111_40 : Pass true q111_40 :=
  linkSlices true q111_40 [⟨q111_23,c111_23⟩,⟨q111_22,c111_22⟩] c111_40

private theorem t111_41 : Pass true q111_41 :=
  linkSlices true q111_41 [⟨q111_33,t111_33⟩,⟨q111_32,t111_32⟩,⟨q111_31,c111_31⟩,⟨q111_30,c111_30⟩] c111_41

private theorem t111_42 : Pass true q111_42 :=
  linkSlices true q111_42 [⟨q111_34,c111_34⟩] c111_42

private theorem t111_44 : Pass true q111_44 :=
  linkSlices true q111_44 [⟨q111_37,t111_37⟩,⟨q111_43,c111_43⟩,⟨q111_42,t111_42⟩,⟨q111_41,t111_41⟩,⟨q111_40,t111_40⟩,⟨q111_39,c111_39⟩,⟨q111_38,c111_38⟩] c111_44

private theorem t111_45 : Pass true q111_45 :=
  linkSlices true q111_45 [⟨q111_19,c111_19⟩] c111_45

private theorem t111_47 : Pass true q111_47 :=
  linkSlices true q111_47 [⟨q111_20,c111_20⟩] c111_47

private theorem t111_48 : Pass true q111_48 :=
  linkSlices true q111_48 [⟨q111_21,c111_21⟩] c111_48

private theorem t111_53 : Pass true q111_53 :=
  linkSlices true q111_53 [⟨q111_49,c111_49⟩,⟨q111_48,t111_48⟩,⟨q111_47,t111_47⟩,⟨q111_46,c111_46⟩,⟨q111_45,t111_45⟩,⟨q111_44,t111_44⟩] c111_53

private theorem t111_54 : Pass true q111_54 :=
  linkSlices true q111_54 [⟨q111_51,c111_51⟩] c111_54

private theorem t111_55 : Pass true q111_55 :=
  linkSlices true q111_55 [⟨q111_50,c111_50⟩] c111_55

private theorem t111_56 : Pass true q111_56 :=
  linkSlices true q111_56 [⟨q111_18,c111_18⟩] c111_56

private theorem t111_61 : Pass true q111_61 :=
  linkSlices true q111_61 [⟨q111_58,c111_58⟩] c111_61

private theorem t111_62 : Pass true q111_62 :=
  linkSlices true q111_62 [⟨q111_59,c111_59⟩,⟨q111_61,t111_61⟩,⟨q111_60,c111_60⟩] c111_62

private theorem t111_68 : Pass true q111_68 :=
  linkSlices true q111_68 [⟨q111_67,c111_67⟩,⟨q111_66,c111_66⟩] c111_68

private theorem t111_71 : Pass true q111_71 :=
  linkSlices true q111_71 [⟨q111_69,c111_69⟩,⟨q111_68,t111_68⟩] c111_71

private theorem t111_75 : Pass true q111_75 :=
  linkSlices true q111_75 [⟨q111_74,c111_74⟩] c111_75

private theorem t111_76 : Pass true q111_76 :=
  linkSlices true q111_76 [⟨q111_75,t111_75⟩] c111_76

private theorem t111_80 : Pass true q111_80 :=
  linkSlices true q111_80 [⟨q111_77,c111_77⟩] c111_80

private theorem t111_81 : Pass true q111_81 :=
  linkSlices true q111_81 [⟨q111_76,t111_76⟩] c111_81

private theorem t111_82 : Pass true q111_82 :=
  linkSlices true q111_82 [⟨q111_71,t111_71⟩,⟨q111_70,c111_70⟩,⟨q111_72,c111_72⟩] c111_82

private theorem t111_83 : Pass true q111_83 :=
  linkSlices true q111_83 [⟨q111_80,t111_80⟩,⟨q111_79,c111_79⟩,⟨q111_78,c111_78⟩,⟨q111_81,t111_81⟩] c111_83

private theorem t111_85 : Pass true q111_85 :=
  linkSlices true q111_85 [⟨q111_57,c111_57⟩,⟨q111_56,t111_56⟩,⟨q111_55,t111_55⟩,⟨q111_54,t111_54⟩,⟨q111_53,t111_53⟩,⟨q111_52,c111_52⟩] c111_85

private theorem t111_86 : Pass true q111_86 :=
  linkSlices true q111_86 [⟨q111_73,c111_73⟩,⟨q111_84,c111_84⟩,⟨q111_83,t111_83⟩,⟨q111_82,t111_82⟩] c111_86

private theorem t111_87 : Pass true q111_87 :=
  linkSlices true q111_87 [⟨q111_65,c111_65⟩,⟨q111_64,c111_64⟩,⟨q111_63,c111_63⟩,⟨q111_62,t111_62⟩] c111_87

private theorem t111_89 : Pass true q111_89 :=
  linkSlices true q111_89 [⟨q111_88,c111_88⟩,⟨q111_87,t111_87⟩,⟨q111_86,t111_86⟩,⟨q111_85,t111_85⟩] c111_89

private theorem t111_92 : Pass true q111_92 :=
  linkSlices true q111_92 [⟨q111_91,c111_91⟩] c111_92

private theorem t111_93 : Pass true q111_93 :=
  linkSlices true q111_93 [⟨q111_92,t111_92⟩] c111_93

private theorem t111_96 : Pass true q111_96 :=
  linkSlices true q111_96 [⟨q111_95,c111_95⟩,⟨q111_94,c111_94⟩] c111_96

private theorem t111_98 : Pass true q111_98 :=
  linkSlices true q111_98 [⟨q111_97,c111_97⟩,⟨q111_96,t111_96⟩] c111_98

private theorem t111_101 : Pass true q111_101 :=
  linkSlices true q111_101 [⟨q111_99,c111_99⟩,⟨q111_98,t111_98⟩] c111_101

private theorem t111_102 : Pass true q111_102 :=
  linkSlices true q111_102 [⟨q111_100,c111_100⟩] c111_102

private theorem t111_103 : Pass true q111_103 :=
  linkSlices true q111_103 [⟨q111_102,t111_102⟩,⟨q111_101,t111_101⟩] c111_103

private theorem t111_105 : Pass true q111_105 :=
  linkSlices true q111_105 [⟨q111_93,t111_93⟩,⟨q111_104,c111_104⟩,⟨q111_103,t111_103⟩] c111_105

private theorem t111_107 : Pass true q111_107 :=
  linkSlices true q111_107 [⟨q111_106,c111_106⟩] c111_107

private theorem t111_109 : Pass true q111_109 :=
  linkSlices true q111_109 [⟨q111_108,c111_108⟩,⟨q111_107,t111_107⟩] c111_109

private theorem t111_112 : Pass true q111_112 :=
  linkSlices true q111_112 [⟨q111_111,c111_111⟩] c111_112

private theorem t111_116 : Pass true q111_116 :=
  linkSlices true q111_116 [⟨q111_115,c111_115⟩,⟨q111_114,c111_114⟩,⟨q111_113,c111_113⟩] c111_116

private theorem t111_121 : Pass true q111_121 :=
  linkSlices true q111_121 [⟨q111_119,c111_119⟩,⟨q111_118,c111_118⟩] c111_121

private theorem t111_123 : Pass true q111_123 :=
  linkSlices true q111_123 [⟨q111_122,c111_122⟩,⟨q111_121,t111_121⟩,⟨q111_120,c111_120⟩] c111_123

private theorem t111_124 : Pass true q111_124 :=
  linkSlices true q111_124 [⟨q111_117,c111_117⟩,⟨q111_116,t111_116⟩] c111_124

private theorem t111_126 : Pass true q111_126 :=
  linkSlices true q111_126 [⟨q111_125,c111_125⟩] c111_126

private theorem t111_127 : Pass true q111_127 :=
  linkSlices true q111_127 [⟨q111_112,t111_112⟩] c111_127

private theorem t111_128 : Pass true q111_128 :=
  linkSlices true q111_128 [⟨q111_124,t111_124⟩,⟨q111_123,t111_123⟩,⟨q111_126,t111_126⟩] c111_128

private theorem t111_132 : Pass true q111_132 :=
  linkSlices true q111_132 [⟨q111_131,c111_131⟩,⟨q111_130,c111_130⟩] c111_132

private theorem t111_134 : Pass true q111_134 :=
  linkSlices true q111_134 [⟨q111_129,c111_129⟩] c111_134

private theorem t111_135 : Pass true q111_135 :=
  linkSlices true q111_135 [⟨q111_132,t111_132⟩] c111_135

private theorem t111_140 : Pass true q111_140 :=
  linkSlices true q111_140 [⟨q111_137,c111_137⟩] c111_140

private theorem t111_142 : Pass true q111_142 :=
  linkSlices true q111_142 [⟨q111_141,c111_141⟩] c111_142

private theorem t111_143 : Pass true q111_143 :=
  linkSlices true q111_143 [⟨q111_142,t111_142⟩] c111_143

private theorem t111_144 : Pass true q111_144 :=
  linkSlices true q111_144 [⟨q111_139,c111_139⟩,⟨q111_138,c111_138⟩,⟨q111_140,t111_140⟩] c111_144

private theorem t111_145 : Pass true q111_145 :=
  linkSlices true q111_145 [⟨q111_143,t111_143⟩] c111_145

private theorem t111_146 : Pass true q111_146 :=
  linkSlices true q111_146 [⟨q111_136,c111_136⟩] c111_146

private theorem t111_148 : Pass true q111_148 :=
  linkSlices true q111_148 [⟨q111_145,t111_145⟩,⟨q111_144,t111_144⟩,⟨q111_147,c111_147⟩,⟨q111_146,t111_146⟩] c111_148

private theorem t111_150 : Pass true q111_150 :=
  linkSlices true q111_150 [⟨q111_110,c111_110⟩,⟨q111_109,t111_109⟩,⟨q111_128,t111_128⟩,⟨q111_127,t111_127⟩] c111_150

private theorem t111_151 : Pass true q111_151 :=
  linkSlices true q111_151 [⟨q111_135,t111_135⟩,⟨q111_134,t111_134⟩,⟨q111_133,c111_133⟩] c111_151

private theorem t111_152 : Pass true q111_152 :=
  linkSlices true q111_152 [⟨q111_17,t111_17⟩,⟨q111_90,c111_90⟩,⟨q111_89,t111_89⟩] c111_152

private theorem t111_153 : Pass true q111_153 :=
  linkSlices true q111_153 [⟨q111_148,t111_148⟩,⟨q111_149,c111_149⟩] c111_153

private theorem t111_158 : Pass true q111_158 :=
  linkSlices true q111_158 [⟨q111_157,c111_157⟩] c111_158

private theorem t111_159 : Pass true q111_159 :=
  linkSlices true q111_159 [⟨q111_158,t111_158⟩] c111_159

private theorem t111_161 : Pass true q111_161 :=
  linkSlices true q111_161 [⟨q111_159,t111_159⟩,⟨q111_160,c111_160⟩] c111_161

private theorem t111_167 : Pass true q111_167 :=
  linkSlices true q111_167 [⟨q111_166,c111_166⟩] c111_167

private theorem t111_172 : Pass true q111_172 :=
  linkSlices true q111_172 [⟨q111_170,c111_170⟩,⟨q111_169,c111_169⟩] c111_172

private theorem t111_174 : Pass true q111_174 :=
  linkSlices true q111_174 [⟨q111_171,c111_171⟩,⟨q111_172,t111_172⟩] c111_174

private theorem t111_175 : Pass true q111_175 :=
  linkSlices true q111_175 [⟨q111_173,c111_173⟩,⟨q111_174,t111_174⟩] c111_175

private theorem t111_177 : Pass true q111_177 :=
  linkSlices true q111_177 [⟨q111_176,c111_176⟩,⟨q111_175,t111_175⟩] c111_177

private theorem t111_180 : Pass true q111_180 :=
  linkSlices true q111_180 [⟨q111_179,c111_179⟩] c111_180

private theorem t111_181 : Pass true q111_181 :=
  linkSlices true q111_181 [⟨q111_180,t111_180⟩] c111_181

private theorem t111_182 : Pass true q111_182 :=
  linkSlices true q111_182 [⟨q111_164,c111_164⟩] c111_182

private theorem t111_183 : Pass true q111_183 :=
  linkSlices true q111_183 [⟨q111_165,c111_165⟩,⟨q111_168,c111_168⟩,⟨q111_167,t111_167⟩] c111_183

private theorem t111_184 : Pass true q111_184 :=
  linkSlices true q111_184 [⟨q111_181,t111_181⟩,⟨q111_178,c111_178⟩,⟨q111_177,t111_177⟩,⟨q111_183,t111_183⟩,⟨q111_182,t111_182⟩] c111_184

private theorem t111_186 : Pass true q111_186 :=
  linkSlices true q111_186 [⟨q111_161,t111_161⟩,⟨q111_163,c111_163⟩,⟨q111_162,c111_162⟩] c111_186

private theorem t111_187 : Pass true q111_187 :=
  linkSlices true q111_187 [⟨q111_184,t111_184⟩,⟨q111_185,c111_185⟩,⟨q111_186,t111_186⟩] c111_187

private theorem t111_188 : Pass true q111_188 :=
  linkSlices true q111_188 [⟨q111_155,c111_155⟩,⟨q111_156,c111_156⟩] c111_188

private theorem t111_189 : Pass true q111_189 :=
  linkSlices true q111_189 [⟨q111_105,t111_105⟩,⟨q111_154,c111_154⟩,⟨q111_153,t111_153⟩,⟨q111_152,t111_152⟩,⟨q111_151,t111_151⟩,⟨q111_150,t111_150⟩] c111_189

private theorem t111_191 : Pass true q111_191 :=
  linkSlices true q111_191 [⟨q111_190,c111_190⟩] c111_191

private theorem t111_195 : Pass true q111_195 :=
  linkSlices true q111_195 [⟨q111_194,c111_194⟩] c111_195

private theorem t111_198 : Pass true q111_198 :=
  linkSlices true q111_198 [⟨q111_192,c111_192⟩,⟨q111_193,c111_193⟩] c111_198

private theorem t111_199 : Pass true q111_199 :=
  linkSlices true q111_199 [⟨q111_195,t111_195⟩] c111_199

private theorem t111_200 : Pass true q111_200 :=
  linkSlices true q111_200 [⟨q111_196,c111_196⟩,⟨q111_197,c111_197⟩] c111_200

private theorem t111_203 : Pass true q111_203 :=
  linkSlices true q111_203 [⟨q111_201,c111_201⟩,⟨q111_202,c111_202⟩] c111_203

private theorem t111_205 : Pass true q111_205 :=
  linkSlices true q111_205 [⟨q111_200,t111_200⟩,⟨q111_199,t111_199⟩,⟨q111_198,t111_198⟩] c111_205

private theorem t111_206 : Pass true q111_206 :=
  linkSlices true q111_206 [⟨q111_203,t111_203⟩,⟨q111_204,c111_204⟩,⟨q111_205,t111_205⟩] c111_206

private theorem t111_208 : Pass true q111_208 :=
  linkSlices true q111_208 [⟨q111_207,c111_207⟩] c111_208

private theorem t111_209 : Pass true q111_209 :=
  linkSlices true q111_209 [⟨q111_191,t111_191⟩] c111_209

private theorem t111_210 : Pass true q111_210 :=
  linkSlices true q111_210 [⟨q111_208,t111_208⟩] c111_210

private theorem t111_213 : Pass true q111_213 :=
  linkSlices true q111_213 [⟨q111_211,c111_211⟩,⟨q111_212,c111_212⟩] c111_213

private theorem t111_215 : Pass true q111_215 :=
  linkSlices true q111_215 [⟨q111_214,c111_214⟩] c111_215

private theorem t111_217 : Pass true q111_217 :=
  linkSlices true q111_217 [⟨q111_216,c111_216⟩] c111_217

private theorem t111_220 : Pass true q111_220 :=
  linkSlices true q111_220 [⟨q111_218,c111_218⟩] c111_220

private theorem t111_221 : Pass true q111_221 :=
  linkSlices true q111_221 [⟨q111_217,t111_217⟩] c111_221

private theorem t111_223 : Pass true q111_223 :=
  linkSlices true q111_223 [⟨q111_222,c111_222⟩] c111_223

private theorem t111_225 : Pass true q111_225 :=
  linkSlices true q111_225 [⟨q111_224,c111_224⟩] c111_225

private theorem t111_227 : Pass true q111_227 :=
  linkSlices true q111_227 [⟨q111_225,t111_225⟩] c111_227

private theorem t111_229 : Pass true q111_229 :=
  linkSlices true q111_229 [⟨q111_226,c111_226⟩,⟨q111_228,c111_228⟩,⟨q111_227,t111_227⟩] c111_229

private theorem t111_230 : Pass true q111_230 :=
  linkSlices true q111_230 [⟨q111_221,t111_221⟩,⟨q111_220,t111_220⟩,⟨q111_219,c111_219⟩] c111_230

private theorem t111_232 : Pass true q111_232 :=
  linkSlices true q111_232 [⟨q111_223,t111_223⟩,⟨q111_231,c111_231⟩,⟨q111_230,t111_230⟩,⟨q111_229,t111_229⟩] c111_232

private theorem t111_234 : Pass true q111_234 :=
  linkSlices true q111_234 [⟨q111_232,t111_232⟩] c111_234

private theorem t111_235 : Pass true q111_235 :=
  linkSlices true q111_235 [⟨q111_233,c111_233⟩] c111_235

private theorem t111_243 : Pass true q111_243 :=
  linkSlices true q111_243 [⟨q111_241,c111_241⟩] c111_243

private theorem t111_245 : Pass true q111_245 :=
  linkSlices true q111_245 [⟨q111_244,c111_244⟩,⟨q111_243,t111_243⟩,⟨q111_242,c111_242⟩] c111_245

private theorem t111_249 : Pass true q111_249 :=
  linkSlices true q111_249 [⟨q111_247,c111_247⟩,⟨q111_246,c111_246⟩,⟨q111_248,c111_248⟩] c111_249

private theorem t111_250 : Pass true q111_250 :=
  linkSlices true q111_250 [⟨q111_249,t111_249⟩] c111_250

private theorem t111_251 : Pass true q111_251 :=
  linkSlices true q111_251 [⟨q111_250,t111_250⟩] c111_251

private theorem t111_254 : Pass true q111_254 :=
  linkSlices true q111_254 [⟨q111_251,t111_251⟩] c111_254

private theorem t111_256 : Pass true q111_256 :=
  linkSlices true q111_256 [⟨q111_252,c111_252⟩,⟨q111_253,c111_253⟩] c111_256

private theorem t111_258 : Pass true q111_258 :=
  linkSlices true q111_258 [⟨q111_256,t111_256⟩,⟨q111_255,c111_255⟩,⟨q111_254,t111_254⟩] c111_258

private theorem t111_259 : Pass true q111_259 :=
  linkSlices true q111_259 [⟨q111_245,t111_245⟩] c111_259

private theorem t111_260 : Pass true q111_260 :=
  linkSlices true q111_260 [⟨q111_239,c111_239⟩,⟨q111_240,c111_240⟩] c111_260

private theorem t111_261 : Pass true q111_261 :=
  linkSlices true q111_261 [⟨q111_238,c111_238⟩] c111_261

private theorem t111_263 : Pass true q111_263 :=
  linkSlices true q111_263 [⟨q111_261,t111_261⟩,⟨q111_260,t111_260⟩,⟨q111_259,t111_259⟩,⟨q111_258,t111_258⟩,⟨q111_257,c111_257⟩] c111_263

private theorem t111_266 : Pass true q111_266 :=
  linkSlices true q111_266 [⟨q111_265,c111_265⟩,⟨q111_264,c111_264⟩,⟨q111_263,t111_263⟩,⟨q111_262,c111_262⟩] c111_266

private theorem t111_267 : Pass true q111_267 :=
  linkSlices true q111_267 [⟨q111_237,c111_237⟩,⟨q111_236,c111_236⟩,⟨q111_235,t111_235⟩,⟨q111_234,t111_234⟩] c111_267

private theorem t111_268 : Pass true q111_268 :=
  linkSlices true q111_268 [⟨q111_215,t111_215⟩] c111_268

private theorem t111_272 : Pass true q111_272 :=
  linkSlices true q111_272 [⟨q111_270,c111_270⟩] c111_272

private theorem t111_273 : Pass true q111_273 :=
  linkSlices true q111_273 [⟨q111_271,c111_271⟩,⟨q111_272,t111_272⟩] c111_273

private theorem t111_275 : Pass true q111_275 :=
  linkSlices true q111_275 [⟨q111_274,c111_274⟩,⟨q111_273,t111_273⟩] c111_275

private theorem t111_276 : Pass true q111_276 :=
  linkSlices true q111_276 [⟨q111_275,t111_275⟩] c111_276

private theorem t111_277 : Pass true q111_277 :=
  linkSlices true q111_277 [⟨q111_276,t111_276⟩] c111_277

private theorem t111_280 : Pass true q111_280 :=
  linkSlices true q111_280 [⟨q111_278,c111_278⟩] c111_280

private theorem t111_281 : Pass true q111_281 :=
  linkSlices true q111_281 [⟨q111_279,c111_279⟩,⟨q111_280,t111_280⟩] c111_281

private theorem t111_285 : Pass true q111_285 :=
  linkSlices true q111_285 [⟨q111_283,c111_283⟩] c111_285

private theorem t111_290 : Pass true q111_290 :=
  linkSlices true q111_290 [⟨q111_289,c111_289⟩,⟨q111_288,c111_288⟩,⟨q111_287,c111_287⟩] c111_290

private theorem t111_291 : Pass true q111_291 :=
  linkSlices true q111_291 [⟨q111_286,c111_286⟩,⟨q111_285,t111_285⟩,⟨q111_284,c111_284⟩] c111_291

private theorem t111_293 : Pass true q111_293 :=
  linkSlices true q111_293 [⟨q111_292,c111_292⟩] c111_293

private theorem t111_294 : Pass true q111_294 :=
  linkSlices true q111_294 [⟨q111_282,c111_282⟩,⟨q111_291,t111_291⟩,⟨q111_290,t111_290⟩] c111_294

private theorem t111_295 : Pass true q111_295 :=
  linkSlices true q111_295 [⟨q111_293,t111_293⟩] c111_295

private theorem t111_299 : Pass true q111_299 :=
  linkSlices true q111_299 [⟨q111_298,c111_298⟩] c111_299

private theorem t111_300 : Pass true q111_300 :=
  linkSlices true q111_300 [⟨q111_299,t111_299⟩] c111_300

private theorem t111_301 : Pass true q111_301 :=
  linkSlices true q111_301 [⟨q111_300,t111_300⟩] c111_301

private theorem t111_304 : Pass true q111_304 :=
  linkSlices true q111_304 [⟨q111_303,c111_303⟩] c111_304

private theorem t111_309 : Pass true q111_309 :=
  linkSlices true q111_309 [⟨q111_305,c111_305⟩,⟨q111_307,c111_307⟩,⟨q111_306,c111_306⟩] c111_309

private theorem t111_312 : Pass true q111_312 :=
  linkSlices true q111_312 [⟨q111_304,t111_304⟩] c111_312

private theorem t111_313 : Pass true q111_313 :=
  linkSlices true q111_313 [⟨q111_310,c111_310⟩,⟨q111_309,t111_309⟩,⟨q111_308,c111_308⟩] c111_313

private theorem t111_314 : Pass true q111_314 :=
  linkSlices true q111_314 [⟨q111_311,c111_311⟩] c111_314

private theorem t111_316 : Pass true q111_316 :=
  linkSlices true q111_316 [⟨q111_315,c111_315⟩] c111_316

private theorem t111_319 : Pass true q111_319 :=
  linkSlices true q111_319 [⟨q111_314,t111_314⟩,⟨q111_313,t111_313⟩,⟨q111_312,t111_312⟩] c111_319

private theorem t111_329 : Pass true q111_329 :=
  linkSlices true q111_329 [⟨q111_328,c111_328⟩,⟨q111_327,c111_327⟩] c111_329

private theorem t111_330 : Pass true q111_330 :=
  linkSlices true q111_330 [⟨q111_326,c111_326⟩,⟨q111_325,c111_325⟩,⟨q111_324,c111_324⟩,⟨q111_323,c111_323⟩,⟨q111_322,c111_322⟩,⟨q111_321,c111_321⟩,⟨q111_320,c111_320⟩] c111_330

private theorem t111_337 : Pass true q111_337 :=
  linkSlices true q111_337 [⟨q111_336,c111_336⟩,⟨q111_335,c111_335⟩,⟨q111_334,c111_334⟩] c111_337

private theorem t111_338 : Pass true q111_338 :=
  linkSlices true q111_338 [⟨q111_333,c111_333⟩,⟨q111_332,c111_332⟩,⟨q111_337,t111_337⟩] c111_338

private theorem t111_344 : Pass true q111_344 :=
  linkSlices true q111_344 [⟨q111_343,c111_343⟩,⟨q111_342,c111_342⟩,⟨q111_341,c111_341⟩,⟨q111_340,c111_340⟩,⟨q111_339,c111_339⟩,⟨q111_338,t111_338⟩] c111_344

private theorem t111_345 : Pass true q111_345 :=
  linkSlices true q111_345 [⟨q111_329,t111_329⟩,⟨q111_331,c111_331⟩,⟨q111_330,t111_330⟩] c111_345

private theorem t111_350 : Pass true q111_350 :=
  linkSlices true q111_350 [⟨q111_347,c111_347⟩,⟨q111_349,c111_349⟩,⟨q111_348,c111_348⟩] c111_350

private theorem t111_351 : Pass true q111_351 :=
  linkSlices true q111_351 [⟨q111_350,t111_350⟩] c111_351

private theorem t111_352 : Pass true q111_352 :=
  linkSlices true q111_352 [⟨q111_351,t111_351⟩] c111_352

private theorem t111_353 : Pass true q111_353 :=
  linkSlices true q111_353 [⟨q111_352,t111_352⟩] c111_353

private theorem t111_354 : Pass true q111_354 :=
  linkSlices true q111_354 [⟨q111_346,c111_346⟩] c111_354

private theorem t111_355 : Pass true q111_355 :=
  linkSlices true q111_355 [⟨q111_345,t111_345⟩,⟨q111_344,t111_344⟩] c111_355

private theorem t111_359 : Pass true q111_359 :=
  linkSlices true q111_359 [⟨q111_358,c111_358⟩] c111_359

private theorem t111_360 : Pass true q111_360 :=
  linkSlices true q111_360 [⟨q111_357,c111_357⟩] c111_360

private theorem t111_361 : Pass true q111_361 :=
  linkSlices true q111_361 [⟨q111_356,c111_356⟩] c111_361

private theorem t111_364 : Pass true q111_364 :=
  linkSlices true q111_364 [⟨q111_363,c111_363⟩,⟨q111_362,c111_362⟩] c111_364

private theorem t111_367 : Pass true q111_367 :=
  linkSlices true q111_367 [⟨q111_361,t111_361⟩,⟨q111_360,t111_360⟩,⟨q111_359,t111_359⟩] c111_367

private theorem t111_368 : Pass true q111_368 :=
  linkSlices true q111_368 [⟨q111_364,t111_364⟩] c111_368

private theorem t111_369 : Pass true q111_369 :=
  linkSlices true q111_369 [⟨q111_368,t111_368⟩,⟨q111_367,t111_367⟩,⟨q111_366,c111_366⟩,⟨q111_365,c111_365⟩] c111_369

private theorem t111_370 : Pass true q111_370 :=
  linkSlices true q111_370 [⟨q111_302,c111_302⟩,⟨q111_301,t111_301⟩] c111_370

private theorem t111_371 : Pass true q111_371 :=
  linkSlices true q111_371 [⟨q111_319,t111_319⟩,⟨q111_318,c111_318⟩,⟨q111_317,c111_317⟩,⟨q111_316,t111_316⟩] c111_371

private theorem t111_372 : Pass true q111_372 :=
  linkSlices true q111_372 [⟨q111_355,t111_355⟩,⟨q111_354,t111_354⟩,⟨q111_353,t111_353⟩] c111_372

private theorem t111_375 : Pass true q111_375 :=
  linkSlices true q111_375 [⟨q111_297,c111_297⟩] c111_375

private theorem t111_383 : Pass true q111_383 :=
  linkSlices true q111_383 [⟨q111_380,c111_380⟩,⟨q111_381,c111_381⟩] c111_383

private theorem t111_384 : Pass true q111_384 :=
  linkSlices true q111_384 [⟨q111_379,c111_379⟩] c111_384

private theorem t111_386 : Pass true q111_386 :=
  linkSlices true q111_386 [⟨q111_385,c111_385⟩] c111_386

private theorem t111_387 : Pass true q111_387 :=
  linkSlices true q111_387 [⟨q111_386,t111_386⟩] c111_387

private theorem t111_390 : Pass true q111_390 :=
  linkSlices true q111_390 [⟨q111_388,c111_388⟩] c111_390

private theorem t111_391 : Pass true q111_391 :=
  linkSlices true q111_391 [⟨q111_389,c111_389⟩] c111_391

private theorem t111_394 : Pass true q111_394 :=
  linkSlices true q111_394 [⟨q111_393,c111_393⟩] c111_394

private theorem t111_395 : Pass true q111_395 :=
  linkSlices true q111_395 [⟨q111_394,t111_394⟩] c111_395

private theorem t111_396 : Pass true q111_396 :=
  linkSlices true q111_396 [⟨q111_395,t111_395⟩] c111_396

private theorem t111_397 : Pass true q111_397 :=
  linkSlices true q111_397 [⟨q111_392,c111_392⟩,⟨q111_391,t111_391⟩,⟨q111_390,t111_390⟩] c111_397

private theorem t111_398 : Pass true q111_398 :=
  linkSlices true q111_398 [⟨q111_397,t111_397⟩,⟨q111_396,t111_396⟩] c111_398

private theorem t111_402 : Pass true q111_402 :=
  linkSlices true q111_402 [⟨q111_401,c111_401⟩,⟨q111_400,c111_400⟩,⟨q111_399,c111_399⟩,⟨q111_398,t111_398⟩] c111_402

private theorem t111_408 : Pass true q111_408 :=
  linkSlices true q111_408 [⟨q111_384,t111_384⟩,⟨q111_383,t111_383⟩,⟨q111_382,c111_382⟩] c111_408

private theorem t111_409 : Pass true q111_409 :=
  linkSlices true q111_409 [⟨q111_387,t111_387⟩] c111_409

private theorem t111_410 : Pass true q111_410 :=
  linkSlices true q111_410 [⟨q111_407,c111_407⟩,⟨q111_406,c111_406⟩,⟨q111_405,c111_405⟩] c111_410

private theorem t111_411 : Pass true q111_411 :=
  linkSlices true q111_411 [⟨q111_378,c111_378⟩] c111_411

private theorem t111_413 : Pass true q111_413 :=
  linkSlices true q111_413 [⟨q111_404,c111_404⟩,⟨q111_403,c111_403⟩,⟨q111_402,t111_402⟩,⟨q111_411,t111_411⟩,⟨q111_410,t111_410⟩,⟨q111_409,t111_409⟩,⟨q111_408,t111_408⟩] c111_413

private theorem t111_414 : Pass true q111_414 :=
  linkSlices true q111_414 [⟨q111_412,c111_412⟩] c111_414

private theorem t111_417 : Pass true q111_417 :=
  linkSlices true q111_417 [⟨q111_415,c111_415⟩] c111_417

private theorem t111_418 : Pass true q111_418 :=
  linkSlices true q111_418 [⟨q111_416,c111_416⟩] c111_418

private theorem t111_420 : Pass true q111_420 :=
  linkSlices true q111_420 [⟨q111_418,t111_418⟩,⟨q111_417,t111_417⟩] c111_420

private theorem t111_424 : Pass true q111_424 :=
  linkSlices true q111_424 [⟨q111_423,c111_423⟩] c111_424

private theorem t111_425 : Pass true q111_425 :=
  linkSlices true q111_425 [⟨q111_424,t111_424⟩] c111_425

private theorem t111_426 : Pass true q111_426 :=
  linkSlices true q111_426 [⟨q111_422,c111_422⟩,⟨q111_425,t111_425⟩] c111_426

private theorem t111_430 : Pass true q111_430 :=
  linkSlices true q111_430 [⟨q111_429,c111_429⟩,⟨q111_428,c111_428⟩] c111_430

private theorem t111_431 : Pass true q111_431 :=
  linkSlices true q111_431 [⟨q111_427,c111_427⟩,⟨q111_426,t111_426⟩] c111_431

private theorem t111_432 : Pass true q111_432 :=
  linkSlices true q111_432 [⟨q111_431,t111_431⟩,⟨q111_430,t111_430⟩] c111_432

private theorem t111_433 : Pass true q111_433 :=
  linkSlices true q111_433 [⟨q111_421,c111_421⟩,⟨q111_420,t111_420⟩,⟨q111_419,c111_419⟩] c111_433

private theorem t111_438 : Pass true q111_438 :=
  linkSlices true q111_438 [⟨q111_437,c111_437⟩] c111_438

private theorem t111_439 : Pass true q111_439 :=
  linkSlices true q111_439 [⟨q111_296,c111_296⟩,⟨q111_295,t111_295⟩,⟨q111_294,t111_294⟩] c111_439

private theorem t111_440 : Pass true q111_440 :=
  linkSlices true q111_440 [⟨q111_414,t111_414⟩,⟨q111_413,t111_413⟩] c111_440

private theorem t111_441 : Pass true q111_441 :=
  linkSlices true q111_441 [⟨q111_377,c111_377⟩,⟨q111_376,c111_376⟩,⟨q111_375,t111_375⟩,⟨q111_374,c111_374⟩,⟨q111_373,c111_373⟩,⟨q111_372,t111_372⟩,⟨q111_371,t111_371⟩,⟨q111_370,t111_370⟩,⟨q111_369,t111_369⟩] c111_441

private theorem t111_442 : Pass true q111_442 :=
  linkSlices true q111_442 [⟨q111_435,c111_435⟩,⟨q111_434,c111_434⟩,⟨q111_433,t111_433⟩,⟨q111_432,t111_432⟩] c111_442

private theorem t111_445 : Pass true q111_445 :=
  linkSlices true q111_445 [⟨q111_444,c111_444⟩,⟨q111_443,c111_443⟩] c111_445

private theorem t111_447 : Pass true q111_447 :=
  linkSlices true q111_447 [⟨q111_446,c111_446⟩] c111_447

private theorem t111_449 : Pass true q111_449 :=
  linkSlices true q111_449 [⟨q111_445,t111_445⟩,⟨q111_447,t111_447⟩] c111_449

private theorem t111_450 : Pass true q111_450 :=
  linkSlices true q111_450 [⟨q111_448,c111_448⟩] c111_450

private theorem t111_451 : Pass true q111_451 :=
  linkSlices true q111_451 [⟨q111_450,t111_450⟩,⟨q111_449,t111_449⟩] c111_451

private theorem t111_454 : Pass true q111_454 :=
  linkSlices true q111_454 [⟨q111_452,c111_452⟩] c111_454

private theorem t111_455 : Pass true q111_455 :=
  linkSlices true q111_455 [⟨q111_454,t111_454⟩,⟨q111_453,c111_453⟩] c111_455

private theorem t111_458 : Pass true q111_458 :=
  linkSlices true q111_458 [⟨q111_456,c111_456⟩,⟨q111_455,t111_455⟩] c111_458

private theorem t111_461 : Pass true q111_461 :=
  linkSlices true q111_461 [⟨q111_459,c111_459⟩] c111_461

private theorem t111_462 : Pass true q111_462 :=
  linkSlices true q111_462 [⟨q111_461,t111_461⟩,⟨q111_460,c111_460⟩] c111_462

private theorem t111_465 : Pass true q111_465 :=
  linkSlices true q111_465 [⟨q111_464,c111_464⟩] c111_465

private theorem t111_472 : Pass true q111_472 :=
  linkSlices true q111_472 [⟨q111_471,c111_471⟩] c111_472

private theorem t111_473 : Pass true q111_473 :=
  linkSlices true q111_473 [⟨q111_469,c111_469⟩] c111_473

private theorem t111_475 : Pass true q111_475 :=
  linkSlices true q111_475 [⟨q111_470,c111_470⟩] c111_475

private theorem t111_476 : Pass true q111_476 :=
  linkSlices true q111_476 [⟨q111_465,t111_465⟩,⟨q111_467,c111_467⟩,⟨q111_466,c111_466⟩] c111_476

private theorem t111_477 : Pass true q111_477 :=
  linkSlices true q111_477 [⟨q111_468,c111_468⟩] c111_477

private theorem t111_478 : Pass true q111_478 :=
  linkSlices true q111_478 [⟨q111_463,c111_463⟩,⟨q111_462,t111_462⟩] c111_478

private theorem t111_479 : Pass true q111_479 :=
  linkSlices true q111_479 [⟨q111_477,t111_477⟩,⟨q111_476,t111_476⟩,⟨q111_475,t111_475⟩,⟨q111_474,c111_474⟩,⟨q111_473,t111_473⟩,⟨q111_472,t111_472⟩] c111_479

private theorem t111_480 : Pass true q111_480 :=
  linkSlices true q111_480 [⟨q111_479,t111_479⟩,⟨q111_478,t111_478⟩] c111_480

private theorem t111_483 : Pass true q111_483 :=
  linkSlices true q111_483 [⟨q111_482,c111_482⟩] c111_483

private theorem t111_487 : Pass true q111_487 :=
  linkSlices true q111_487 [⟨q111_486,c111_486⟩] c111_487

private theorem t111_488 : Pass true q111_488 :=
  linkSlices true q111_488 [⟨q111_485,c111_485⟩] c111_488

private theorem t111_492 : Pass true q111_492 :=
  linkSlices true q111_492 [⟨q111_481,c111_481⟩] c111_492

private theorem t111_494 : Pass true q111_494 :=
  linkSlices true q111_494 [⟨q111_484,c111_484⟩,⟨q111_483,t111_483⟩,⟨q111_493,c111_493⟩,⟨q111_492,t111_492⟩,⟨q111_491,c111_491⟩,⟨q111_490,c111_490⟩,⟨q111_489,c111_489⟩,⟨q111_488,t111_488⟩,⟨q111_487,t111_487⟩] c111_494

private theorem t111_497 : Pass true q111_497 :=
  linkSlices true q111_497 [⟨q111_496,c111_496⟩] c111_497

private theorem t111_499 : Pass true q111_499 :=
  linkSlices true q111_499 [⟨q111_497,t111_497⟩] c111_499

private theorem t111_500 : Pass true q111_500 :=
  linkSlices true q111_500 [⟨q111_498,c111_498⟩] c111_500

private theorem t111_501 : Pass true q111_501 :=
  linkSlices true q111_501 [⟨q111_500,t111_500⟩,⟨q111_499,t111_499⟩] c111_501

private theorem t111_502 : Pass true q111_502 :=
  linkSlices true q111_502 [⟨q111_495,c111_495⟩,⟨q111_501,t111_501⟩] c111_502

private theorem t111_504 : Pass true q111_504 :=
  linkSlices true q111_504 [⟨q111_502,t111_502⟩] c111_504

private theorem t111_505 : Pass true q111_505 :=
  linkSlices true q111_505 [⟨q111_503,c111_503⟩] c111_505

private theorem t111_506 : Pass true q111_506 :=
  linkSlices true q111_506 [⟨q111_436,c111_436⟩,⟨q111_442,t111_442⟩,⟨q111_441,t111_441⟩,⟨q111_440,t111_440⟩,⟨q111_439,t111_439⟩,⟨q111_438,t111_438⟩] c111_506

private theorem t111_507 : Pass true q111_507 :=
  linkSlices true q111_507 [⟨q111_451,t111_451⟩] c111_507

private theorem t111_508 : Pass true q111_508 :=
  linkSlices true q111_508 [⟨q111_505,t111_505⟩,⟨q111_504,t111_504⟩] c111_508

private theorem t111_509 : Pass true q111_509 :=
  linkSlices true q111_509 [⟨q111_458,t111_458⟩,⟨q111_457,c111_457⟩,⟨q111_480,t111_480⟩] c111_509

private theorem t111_512 : Pass true q111_512 :=
  linkSlices true q111_512 [⟨q111_511,c111_511⟩] c111_512

private theorem t111_513 : Pass true q111_513 :=
  linkSlices true q111_513 [⟨q111_510,c111_510⟩] c111_513

private theorem t111_516 : Pass true q111_516 :=
  linkSlices true q111_516 [⟨q111_515,c111_515⟩] c111_516

private theorem t111_518 : Pass true q111_518 :=
  linkSlices true q111_518 [⟨q111_517,c111_517⟩] c111_518

private theorem t111_521 : Pass true q111_521 :=
  linkSlices true q111_521 [⟨q111_519,c111_519⟩,⟨q111_520,c111_520⟩] c111_521

private theorem t111_522 : Pass true q111_522 :=
  linkSlices true q111_522 [⟨q111_516,t111_516⟩] c111_522

private theorem t111_524 : Pass true q111_524 :=
  linkSlices true q111_524 [⟨q111_523,c111_523⟩] c111_524

private theorem t111_525 : Pass true q111_525 :=
  linkSlices true q111_525 [⟨q111_524,t111_524⟩] c111_525

private theorem t111_529 : Pass true q111_529 :=
  linkSlices true q111_529 [⟨q111_526,c111_526⟩] c111_529

private theorem t111_530 : Pass true q111_530 :=
  linkSlices true q111_530 [⟨q111_528,c111_528⟩,⟨q111_527,c111_527⟩] c111_530

private theorem t111_531 : Pass true q111_531 :=
  linkSlices true q111_531 [⟨q111_530,t111_530⟩,⟨q111_529,t111_529⟩] c111_531

private theorem t111_532 : Pass true q111_532 :=
  linkSlices true q111_532 [⟨q111_531,t111_531⟩] c111_532

private theorem t111_533 : Pass true q111_533 :=
  linkSlices true q111_533 [⟨q111_514,c111_514⟩,⟨q111_513,t111_513⟩,⟨q111_512,t111_512⟩] c111_533

private theorem t111_534 : Pass true q111_534 :=
  linkSlices true q111_534 [⟨q111_518,t111_518⟩,⟨q111_522,t111_522⟩,⟨q111_521,t111_521⟩] c111_534

private theorem t111_536 : Pass true q111_536 :=
  linkSlices true q111_536 [⟨q111_525,t111_525⟩,⟨q111_532,t111_532⟩,⟨q111_534,t111_534⟩,⟨q111_533,t111_533⟩] c111_536

private theorem t111_540 : Pass true q111_540 :=
  linkSlices true q111_540 [⟨q111_535,c111_535⟩,⟨q111_536,t111_536⟩] c111_540

private theorem t111_541 : Pass true q111_541 :=
  linkSlices true q111_541 [⟨q111_281,t111_281⟩,⟨q111_494,t111_494⟩,⟨q111_509,t111_509⟩,⟨q111_508,t111_508⟩,⟨q111_507,t111_507⟩,⟨q111_506,t111_506⟩] c111_541

private theorem t111_542 : Pass true q111_542 :=
  linkSlices true q111_542 [⟨q111_277,t111_277⟩,⟨q111_537,c111_537⟩,⟨q111_539,c111_539⟩,⟨q111_538,c111_538⟩,⟨q111_541,t111_541⟩,⟨q111_540,t111_540⟩] c111_542

private theorem t111_543 : Pass true q111_543 :=
  linkSlices true q111_543 [⟨q111_542,t111_542⟩] c111_543

private theorem t111_544 : Pass true q111_544 :=
  linkSlices true q111_544 [⟨q111_269,c111_269⟩,⟨q111_268,t111_268⟩,⟨q111_267,t111_267⟩,⟨q111_266,t111_266⟩] c111_544

private theorem t111_546 : Pass true q111_546 :=
  linkSlices true q111_546 [⟨q111_545,c111_545⟩] c111_546

private theorem t111_548 : Pass true q111_548 :=
  linkSlices true q111_548 [⟨q111_547,c111_547⟩] c111_548

private theorem t111_549 : Pass true q111_549 :=
  linkSlices true q111_549 [⟨q111_548,t111_548⟩] c111_549

private theorem t111_550 : Pass true q111_550 :=
  linkSlices true q111_550 [⟨q111_546,t111_546⟩] c111_550

private theorem t111_552 : Pass true q111_552 :=
  linkSlices true q111_552 [⟨q111_551,c111_551⟩] c111_552

private theorem t111_554 : Pass true q111_554 :=
  linkSlices true q111_554 [⟨q111_552,t111_552⟩] c111_554

private theorem t111_555 : Pass true q111_555 :=
  linkSlices true q111_555 [⟨q111_554,t111_554⟩,⟨q111_553,c111_553⟩] c111_555

private theorem t111_559 : Pass true q111_559 :=
  linkSlices true q111_559 [⟨q111_556,c111_556⟩,⟨q111_558,c111_558⟩,⟨q111_557,c111_557⟩] c111_559

private theorem t111_561 : Pass true q111_561 :=
  linkSlices true q111_561 [⟨q111_559,t111_559⟩,⟨q111_560,c111_560⟩] c111_561

private theorem t111_565 : Pass true q111_565 :=
  linkSlices true q111_565 [⟨q111_564,c111_564⟩,⟨q111_563,c111_563⟩,⟨q111_562,c111_562⟩] c111_565

private theorem t111_567 : Pass true q111_567 :=
  linkSlices true q111_567 [⟨q111_566,c111_566⟩] c111_567

private theorem t111_571 : Pass true q111_571 :=
  linkSlices true q111_571 [⟨q111_570,c111_570⟩] c111_571

private theorem t111_572 : Pass true q111_572 :=
  linkSlices true q111_572 [⟨q111_568,c111_568⟩] c111_572

private theorem t111_573 : Pass true q111_573 :=
  linkSlices true q111_573 [⟨q111_569,c111_569⟩,⟨q111_571,t111_571⟩,⟨q111_572,t111_572⟩] c111_573

private theorem t111_574 : Pass true q111_574 :=
  linkSlices true q111_574 [⟨q111_565,t111_565⟩] c111_574

private theorem t111_575 : Pass true q111_575 :=
  linkSlices true q111_575 [⟨q111_573,t111_573⟩] c111_575

private theorem t111_579 : Pass true q111_579 :=
  linkSlices true q111_579 [⟨q111_577,c111_577⟩,⟨q111_578,c111_578⟩] c111_579

private theorem t111_580 : Pass true q111_580 :=
  linkSlices true q111_580 [⟨q111_567,t111_567⟩,⟨q111_576,c111_576⟩,⟨q111_575,t111_575⟩,⟨q111_574,t111_574⟩] c111_580

private theorem t111_581 : Pass true q111_581 :=
  linkSlices true q111_581 [⟨q111_580,t111_580⟩,⟨q111_579,t111_579⟩] c111_581

private theorem t111_582 : Pass true q111_582 :=
  linkSlices true q111_582 [⟨q111_581,t111_581⟩] c111_582

private theorem t111_583 : Pass true q111_583 :=
  linkSlices true q111_583 [⟨q111_561,t111_561⟩,⟨q111_582,t111_582⟩] c111_583

private theorem t111_584 : Pass true q111_584 :=
  linkSlices true q111_584 [⟨q111_550,t111_550⟩,⟨q111_549,t111_549⟩] c111_584

private theorem t111_585 : Pass true q111_585 :=
  linkSlices true q111_585 [⟨q111_555,t111_555⟩,⟨q111_584,t111_584⟩,⟨q111_583,t111_583⟩] c111_585

private theorem t111_588 : Pass true q111_588 :=
  linkSlices true q111_588 [⟨q111_587,c111_587⟩] c111_588

private theorem t111_590 : Pass true q111_590 :=
  linkSlices true q111_590 [⟨q111_589,c111_589⟩] c111_590

private theorem t111_592 : Pass true q111_592 :=
  linkSlices true q111_592 [⟨q111_590,t111_590⟩,⟨q111_591,c111_591⟩] c111_592

private theorem t111_593 : Pass true q111_593 :=
  linkSlices true q111_593 [⟨q111_588,t111_588⟩] c111_593

private theorem t111_594 : Pass true q111_594 :=
  linkSlices true q111_594 [⟨q111_592,t111_592⟩,⟨q111_586,c111_586⟩,⟨q111_593,t111_593⟩] c111_594

private theorem t111_595 : Pass true q111_595 :=
  linkSlices true q111_595 [⟨q111_585,t111_585⟩] c111_595

private theorem t111_598 : Pass true q111_598 :=
  linkSlices true q111_598 [⟨q111_597,c111_597⟩,⟨q111_596,c111_596⟩] c111_598

private theorem t111_600 : Pass true q111_600 :=
  linkSlices true q111_600 [⟨q111_599,c111_599⟩] c111_600

private theorem t111_601 : Pass true q111_601 :=
  linkSlices true q111_601 [⟨q111_600,t111_600⟩] c111_601

private theorem t111_602 : Pass true q111_602 :=
  linkSlices true q111_602 [⟨q111_601,t111_601⟩] c111_602

private theorem t111_603 : Pass true q111_603 :=
  linkSlices true q111_603 [⟨q111_598,t111_598⟩] c111_603

private theorem t111_605 : Pass true q111_605 :=
  linkSlices true q111_605 [⟨q111_604,c111_604⟩] c111_605

private theorem t111_607 : Pass true q111_607 :=
  linkSlices true q111_607 [⟨q111_606,c111_606⟩] c111_607

private theorem t111_609 : Pass true q111_609 :=
  linkSlices true q111_609 [⟨q111_608,c111_608⟩] c111_609

private theorem t111_611 : Pass true q111_611 :=
  linkSlices true q111_611 [⟨q111_610,c111_610⟩] c111_611

private theorem t111_613 : Pass true q111_613 :=
  linkSlices true q111_613 [⟨q111_612,c111_612⟩] c111_613

private theorem t111_614 : Pass true q111_614 :=
  linkSlices true q111_614 [⟨q111_609,t111_609⟩] c111_614

private theorem t111_615 : Pass true q111_615 :=
  linkSlices true q111_615 [⟨q111_611,t111_611⟩,⟨q111_613,t111_613⟩,⟨q111_614,t111_614⟩] c111_615

private theorem t111_617 : Pass true q111_617 :=
  linkSlices true q111_617 [⟨q111_616,c111_616⟩] c111_617

private theorem t111_618 : Pass true q111_618 :=
  linkSlices true q111_618 [⟨q111_605,t111_605⟩,⟨q111_607,t111_607⟩,⟨q111_615,t111_615⟩] c111_618

private theorem t111_620 : Pass true q111_620 :=
  linkSlices true q111_620 [⟨q111_619,c111_619⟩] c111_620

private theorem t111_621 : Pass true q111_621 :=
  linkSlices true q111_621 [⟨q111_620,t111_620⟩] c111_621

private theorem t111_623 : Pass true q111_623 :=
  linkSlices true q111_623 [⟨q111_622,c111_622⟩,⟨q111_621,t111_621⟩] c111_623

private theorem t111_624 : Pass true q111_624 :=
  linkSlices true q111_624 [⟨q111_623,t111_623⟩] c111_624

private theorem t111_625 : Pass true q111_625 :=
  linkSlices true q111_625 [⟨q111_617,t111_617⟩,⟨q111_618,t111_618⟩,⟨q111_624,t111_624⟩] c111_625

private theorem t111_629 : Pass true q111_629 :=
  linkSlices true q111_629 [⟨q111_628,c111_628⟩] c111_629

private theorem t111_630 : Pass true q111_630 :=
  linkSlices true q111_630 [⟨q111_629,t111_629⟩] c111_630

private theorem t111_633 : Pass true q111_633 :=
  linkSlices true q111_633 [⟨q111_632,c111_632⟩] c111_633

private theorem t111_634 : Pass true q111_634 :=
  linkSlices true q111_634 [⟨q111_633,t111_633⟩] c111_634

private theorem t111_635 : Pass true q111_635 :=
  linkSlices true q111_635 [⟨q111_631,c111_631⟩] c111_635

private theorem t111_639 : Pass true q111_639 :=
  linkSlices true q111_639 [⟨q111_638,c111_638⟩] c111_639

private theorem t111_640 : Pass true q111_640 :=
  linkSlices true q111_640 [⟨q111_637,c111_637⟩,⟨q111_636,c111_636⟩,⟨q111_639,t111_639⟩] c111_640

private theorem t111_642 : Pass true q111_642 :=
  linkSlices true q111_642 [⟨q111_640,t111_640⟩,⟨q111_641,c111_641⟩] c111_642

private theorem t111_643 : Pass true q111_643 :=
  linkSlices true q111_643 [⟨q111_642,t111_642⟩] c111_643

private theorem t111_644 : Pass true q111_644 :=
  linkSlices true q111_644 [⟨q111_643,t111_643⟩] c111_644

private theorem t111_645 : Pass true q111_645 :=
  linkSlices true q111_645 [⟨q111_630,t111_630⟩] c111_645

private theorem t111_647 : Pass true q111_647 :=
  linkSlices true q111_647 [⟨q111_635,t111_635⟩,⟨q111_634,t111_634⟩,⟨q111_645,t111_645⟩,⟨q111_644,t111_644⟩] c111_647

private theorem t111_648 : Pass true q111_648 :=
  linkSlices true q111_648 [⟨q111_626,c111_626⟩,⟨q111_627,c111_627⟩,⟨q111_646,c111_646⟩,⟨q111_647,t111_647⟩] c111_648

private theorem t111_650 : Pass true q111_650 :=
  linkSlices true q111_650 [⟨q111_649,c111_649⟩] c111_650

private theorem t111_654 : Pass true q111_654 :=
  linkSlices true q111_654 [⟨q111_650,t111_650⟩,⟨q111_652,c111_652⟩,⟨q111_651,c111_651⟩] c111_654

private theorem t111_660 : Pass true q111_660 :=
  linkSlices true q111_660 [⟨q111_659,c111_659⟩] c111_660

private theorem t111_661 : Pass true q111_661 :=
  linkSlices true q111_661 [⟨q111_654,t111_654⟩,⟨q111_653,c111_653⟩,⟨q111_656,c111_656⟩,⟨q111_655,c111_655⟩] c111_661

private theorem t111_662 : Pass true q111_662 :=
  linkSlices true q111_662 [⟨q111_657,c111_657⟩,⟨q111_658,c111_658⟩,⟨q111_660,t111_660⟩] c111_662

private theorem t111_663 : Pass true q111_663 :=
  linkSlices true q111_663 [⟨q111_662,t111_662⟩,⟨q111_661,t111_661⟩] c111_663

private theorem t111_664 : Pass true q111_664 :=
  linkSlices true q111_664 [⟨q111_663,t111_663⟩] c111_664

private theorem t111_665 : Pass true q111_665 :=
  linkSlices true q111_665 [⟨q111_602,t111_602⟩,⟨q111_603,t111_603⟩,⟨q111_625,t111_625⟩] c111_665

private theorem t111_666 : Pass true q111_666 :=
  linkSlices true q111_666 [⟨q111_206,t111_206⟩,⟨q111_210,t111_210⟩,⟨q111_209,t111_209⟩,⟨q111_213,t111_213⟩] c111_666

private theorem t111_667 : Pass true q111_667 :=
  linkSlices true q111_667 [⟨q111_594,t111_594⟩,⟨q111_544,t111_544⟩,⟨q111_543,t111_543⟩,⟨q111_595,t111_595⟩] c111_667

private theorem t111_669 : Pass true q111_669 :=
  linkSlices true q111_669 [⟨q111_668,c111_668⟩] c111_669

private theorem t111_671 : Pass true q111_671 :=
  linkSlices true q111_671 [⟨q111_669,t111_669⟩,⟨q111_670,c111_670⟩] c111_671

private theorem t111_674 : Pass true q111_674 :=
  linkSlices true q111_674 [⟨q111_673,c111_673⟩] c111_674

private theorem t111_675 : Pass true q111_675 :=
  linkSlices true q111_675 [⟨q111_674,t111_674⟩] c111_675

private theorem t111_676 : Pass true q111_676 :=
  linkSlices true q111_676 [⟨q111_675,t111_675⟩] c111_676

private theorem t111_677 : Pass true q111_677 :=
  linkSlices true q111_677 [⟨q111_672,c111_672⟩] c111_677

private theorem t111_679 : Pass true q111_679 :=
  linkSlices true q111_679 [⟨q111_676,t111_676⟩,⟨q111_677,t111_677⟩] c111_679

private theorem t111_684 : Pass true q111_684 :=
  linkSlices true q111_684 [⟨q111_681,c111_681⟩] c111_684

private theorem t111_685 : Pass true q111_685 :=
  linkSlices true q111_685 [⟨q111_682,c111_682⟩,⟨q111_683,c111_683⟩] c111_685

private theorem t111_686 : Pass true q111_686 :=
  linkSlices true q111_686 [⟨q111_685,t111_685⟩,⟨q111_684,t111_684⟩] c111_686

private theorem t111_690 : Pass true q111_690 :=
  linkSlices true q111_690 [⟨q111_689,c111_689⟩] c111_690

private theorem t111_691 : Pass true q111_691 :=
  linkSlices true q111_691 [⟨q111_690,t111_690⟩] c111_691

private theorem t111_692 : Pass true q111_692 :=
  linkSlices true q111_692 [⟨q111_691,t111_691⟩] c111_692

private theorem t111_695 : Pass true q111_695 :=
  linkSlices true q111_695 [⟨q111_694,c111_694⟩] c111_695

private theorem t111_696 : Pass true q111_696 :=
  linkSlices true q111_696 [⟨q111_692,t111_692⟩,⟨q111_693,c111_693⟩] c111_696

private theorem t111_697 : Pass true q111_697 :=
  linkSlices true q111_697 [⟨q111_695,t111_695⟩,⟨q111_688,c111_688⟩,⟨q111_696,t111_696⟩] c111_697

private theorem t111_700 : Pass true q111_700 :=
  linkSlices true q111_700 [⟨q111_699,c111_699⟩] c111_700

private theorem t111_701 : Pass true q111_701 :=
  linkSlices true q111_701 [⟨q111_698,c111_698⟩] c111_701

private theorem t111_702 : Pass true q111_702 :=
  linkSlices true q111_702 [⟨q111_697,t111_697⟩,⟨q111_700,t111_700⟩,⟨q111_701,t111_701⟩] c111_702

private theorem t111_703 : Pass true q111_703 :=
  linkSlices true q111_703 [⟨q111_687,c111_687⟩,⟨q111_702,t111_702⟩] c111_703

private theorem t111_704 : Pass true q111_704 :=
  linkSlices true q111_704 [⟨q111_686,t111_686⟩,⟨q111_680,c111_680⟩,⟨q111_679,t111_679⟩,⟨q111_678,c111_678⟩,⟨q111_703,t111_703⟩] c111_704

private theorem t111_705 : Pass true q111_705 :=
  linkSlices true q111_705 [⟨q111_671,t111_671⟩] c111_705

private theorem t111_709 : Pass true q111_709 :=
  linkSlices true q111_709 [⟨q111_708,c111_708⟩] c111_709

private theorem t111_710 : Pass true q111_710 :=
  linkSlices true q111_710 [⟨q111_709,t111_709⟩] c111_710

private theorem t111_712 : Pass true q111_712 :=
  linkSlices true q111_712 [⟨q111_710,t111_710⟩,⟨q111_707,c111_707⟩,⟨q111_711,c111_711⟩] c111_712

private theorem t111_713 : Pass true q111_713 :=
  linkSlices true q111_713 [⟨q111_712,t111_712⟩] c111_713

private theorem t111_715 : Pass true q111_715 :=
  linkSlices true q111_715 [⟨q111_705,t111_705⟩,⟨q111_704,t111_704⟩] c111_715

private theorem t111_716 : Pass true q111_716 :=
  linkSlices true q111_716 [⟨q111_188,t111_188⟩,⟨q111_187,t111_187⟩,⟨q111_11,c111_11⟩,⟨q111_10,t111_10⟩,⟨q111_189,t111_189⟩] c111_716

private theorem t111_717 : Pass true q111_717 :=
  linkSlices true q111_717 [⟨q111_706,c111_706⟩,⟨q111_713,t111_713⟩,⟨q111_715,t111_715⟩,⟨q111_714,c111_714⟩] c111_717

private theorem t111_718 : Pass true q111_718 :=
  linkSlices true q111_718 [⟨q111_648,t111_648⟩,⟨q111_664,t111_664⟩,⟨q111_665,t111_665⟩,⟨q111_667,t111_667⟩,⟨q111_666,t111_666⟩] c111_718

private theorem t111_720 : Pass true q111_720 :=
  linkSlices true q111_720 [⟨q111_718,t111_718⟩,⟨q111_717,t111_717⟩,⟨q111_716,t111_716⟩,⟨q111_719,c111_719⟩] c111_720

theorem partition3 : run true 80 (ElevenPair2347.root [3])=true :=
  exactNarrow (p:=q3_8) (fuel:=80) rfl t3_8

theorem partition21 : run true 80 (ElevenPair2347.root [2,1])=true :=
  exactNarrow (p:=q21_135) (fuel:=80) rfl t21_135

theorem partition111 : ElevenWideSuffix.run true 4 80 (ElevenPair2347.root [1,1,1])=true :=
  exactWide (p:=q111_720) (fuel:=80) rfl t111_720

end OMA.ElevenPairSlices

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H3 :=
  OMA.ElevenPair2347.from_wide OMA.ElevenPairSlices.partition3
    OMA.ElevenPairSlices.partition21 OMA.ElevenPairSlices.partition111
