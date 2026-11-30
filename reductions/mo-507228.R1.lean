import OMAStatements.S_mo_507228
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The least possible sum and an interval of consecutive sums

Every product of k consecutive positive integers is divisible by k!. For each
prime divisor of k!, its full prime power must divide at least one summand.
Combining coprime factors in one summand can only increase the sum required.
The bound is attained by putting the prime powers in separate slots and
filling the remaining slots with ones.

Those remaining slots can also hold powers of two dividing k!. This gives
a full interval above the minimum with the least common multiple fixed at k!.
The minimum formula and the idea of transferring a factor of two were recorded
in project note 514696. The transfer gives the explicit bound 2n ≥ k² + 2
for k ≥ 4. Factorizations and four boundary witnesses give the exact product
thresholds for k from 4 through 9.
-/

namespace OMA.R_mo_507228_R1

open Finset OMA.S_mo_507228

private lemma sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hpos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hu]
    simp only [Nat.succ_sub_one]
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left u (show 1 ≤ ∏ i ∈ s, f i by omega)
    simp only [Nat.mul_one] at hmul
    omega

private lemma single_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  apply (sum_cost_le_product s _ (fun p h => pow_pos (hp p h).pos _)).trans
  let t := s ∪ x.primeFactors
  have sub : x.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
    calc
      _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left).trans hprod.dvd

private lemma prime_cost_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) (p : ℕ) :
    p ^ (s.lcm x).factorization p - 1 ≤ ∑ i ∈ s, (p ^ (x i).factorization p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, lcm_insert]
    change p ^ ((x i).lcm (s.lcm x)).factorization p - 1 ≤ _
    rw [Nat.factorization_lcm (hx i).ne' (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hx j).ne'))]
    simp only [Finsupp.sup_apply]
    rcases le_total ((x i).factorization p) ((s.lcm x).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      omega
    · rw [sup_eq_left.mpr h]
      omega

/-- Any feasible sum has to pay for every prime-power factor of k!. -/
theorem lower_bound {k n : ℕ} (h : sumWithLcm k n) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  classical
  obtain ⟨r, hr, x, hx, hsum, heq⟩ := h
  have dvdL : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr dvdL p)
    exact (Nat.sub_le_sub_right hpow 1).trans (prime_cost_lcm univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_cost k.factorial.primeFactors (x i) (hx i) (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

private lemma binary_fill (s d : ℕ) (h : d < 2 ^ s) :
    ∃ g : Fin s → ℕ, (∀ i, g i ≤ s) ∧ (∑ i, (2 : ℕ) ^ g i) = s + d := by
  induction s generalizing d with
  | zero =>
    have hd : d = 0 := by simpa using h
    subst d
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp⟩
  | succ s ih =>
    have hp : 0 < (2 : ℕ) ^ s := pow_pos (by decide) _
    rw [pow_succ] at h
    have step : ∃ j e : ℕ, j ≤ s+1 ∧ e < 2^s ∧ 2^j + e = d+1 := by
      by_cases hlow : d < 2^s
      · exact ⟨0, d, by omega, hlow, by simp [Nat.add_comm]⟩
      by_cases hlast : d+1 = 2^s * 2
      · exact ⟨s+1, 0, by omega, hp, by rw [pow_succ]; omega⟩
      · exact ⟨s, d+1-2^s, by omega, by omega, by omega⟩
    obtain ⟨j,e,hj,he,hde⟩ := step
    obtain ⟨g,hg,hgSum⟩ := ih e he
    refine ⟨Fin.cons j g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hj
      · simpa using (hg i).trans (Nat.le_succ s)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hgSum]
      omega

private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub

/-- A construction with k! as the common multiple. Each unused slot may hold any divisor of k!. -/
private lemma assemble (k : ℕ) (u : Fin (k - k.factorial.primeFactors.card) → ℕ)
    (hu : ∀ i, u i ∣ k.factorial) :
    sumWithLcm k ((∑ p ∈ k.factorial.primeFactors, p ^ k.factorial.factorization p) + ∑ i, u i) := by
  classical
  let P := k.factorial.primeFactors
  let I := (↥P) ⊕ Fin (k-P.card)
  let f : I → ℕ := Sum.elim (fun p : ↥P => (p : ℕ) ^ k.factorial.factorization p) u
  have cardI : Fintype.card I = k := by
    simp [I, P, Nat.add_sub_of_le (primes_fit k)]
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by simpa using cardI.symm)
  have hf : ∀ i, f i ∣ k.factorial := by
    intro i
    cases i with
    | inl p => exact Nat.ordProj_dvd _ _
    | inr j => exact hu j
  refine ⟨1, by decide, fun i => f (e i), fun i => Nat.pos_of_dvd_of_pos (hf _) k.factorial_pos, ?_, ?_⟩
  · change (∑ i, f (e i)) = _
    rw [e.sum_comp]
    change (∑ i : (↥P ⊕ Fin (k-P.card)), f i) = _
    rw [Fintype.sum_sum_type]
    simp [f, P]
  · rw [Fin.prod_univ_eq_prod_range (fun i => 1+i), ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial]
    apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => hf (e i)))
    have hnz : (univ.lcm (fun i => f (e i))) ≠ 0 := Finset.lcm_ne_zero_iff.mpr
      (fun i _ => (Nat.pos_of_dvd_of_pos (hf (e i)) k.factorial_pos).ne')
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
    intro p
    by_cases hp : p ∈ P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnz).mp
      let j : I := Sum.inl ⟨p,hp⟩
      have hd := Finset.dvd_lcm (s := (univ : Finset (Fin k))) (f := fun i => f (e i)) (mem_univ (e.symm j))
      simpa [j,f] using hd
    · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

private lemma fill_slots {s t d : ℕ} (ht : t ≤ s) (hd : d < 2^t) :
    ∃ g : Fin s → ℕ, (∀ i, g i ≤ t) ∧ (∑ i, (2 : ℕ)^g i) = s+d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction m with
  | zero => simpa using binary_fill t d hd
  | succ m ih =>
    obtain ⟨g,hg,hs⟩ := ih (by omega)
    refine ⟨Fin.cons 0 g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hg j
    · change (∑ i : Fin ((t+m)+1), (2:ℕ) ^ (Fin.cons 0 g i)) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, hs]
      omega

/-- The smallest value and each of the next 2^t - 1 values occur, with
t bounded by the number of free slots and by the exponent of 2 in k!. -/
theorem lcm_interval (k d : ℕ)
    (hd : d < 2 ^ min (k - k.factorial.primeFactors.card) (k.factorial.factorization 2)) :
    sumWithLcm k (k + (∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)) + d) := by
  let P := k.factorial.primeFactors
  let s := k-P.card
  let t := min s (k.factorial.factorization 2)
  obtain ⟨g, hg, hsum⟩ := fill_slots (s := s) (t := t) (d := d) (min_le_left _ _) hd
  have hdiv (i : Fin s) : 2^(g i) ∣ k.factorial :=
    (Nat.pow_dvd_pow 2 ((hg i).trans (min_le_right _ _))).trans (Nat.ordProj_dvd _ _)
  have h := assemble k (fun i => 2^g i) hdiv
  have hpow : (∑ p ∈ P, p^k.factorial.factorization p) =
      (∑ p ∈ P, (p^k.factorial.factorization p - 1)) + P.card := by
    calc
      _ = ∑ p ∈ P, ((p^k.factorial.factorization p - 1)+1) := by
        apply sum_congr rfl
        intro p hp
        have hp' := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (k.factorial.factorization p)
        omega
      _ = _ := by simp [sum_add_distrib]
  change sumWithLcm k ((∑ p ∈ P, p^k.factorial.factorization p) + ∑ i, 2^g i) at h
  rw [hsum, hpow] at h
  have hcard : P.card + s = k := Nat.add_sub_of_le (primes_fit k)
  convert h using 1
  dsimp only [P] at *
  omega

theorem least_lcm_sum (k : ℕ) :
    IsLeast {n | sumWithLcm k n}
      (k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)) :=
  ⟨by simpa using lcm_interval k 0 (pow_pos (by decide) _), fun _ h => lower_bound h⟩


private lemma odd_le_three_pow (m : ℕ) : 2*m+1 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3^(k/2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h₀ : (p-1)*e ≤ k := by dsimp [e]; omega
  have h₁ : p-1 = 2*u := by omega
  rw [h₁, Nat.mul_assoc] at h₀
  calc
    p ^ e ≤ (3^u)^e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3^(u*e) := (pow_mul _ _ _).symm
    _ ≤ 3^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2*m+4)*3^m ≤ 2^(2*m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2*(m+1)-1 = (2*m-1)+2 := by omega
    rw [pow_succ (3:ℕ), ht, pow_add]
    have hc : (2*(m+1)+4)*3 ≤ 4*(2*m+4) := by omega
    calc
      _ = ((2*(m+1)+4)*3)*3^m := by ring
      _ ≤ (4*(2*m+4))*3^m := Nat.mul_le_mul_right _ hc
      _ = 4*((2*m+4)*3^m) := by ring
      _ ≤ 4*2^(2*m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The least feasible sum never exceeds the proposed exponential threshold. -/
theorem minimum_le_threshold (k : ℕ) (hk : 2 < k) :
    k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ 2^k-2 := by
  classical
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p^j.val.factorial.factorization p-1) ≤ 2^j.val-2 := by
      decide +kernel
    exact table ⟨k,hsmall⟩ hk
  let m := k/2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2*m ≤ k ∧ k ≤ 2*m+1 := by dsimp [m]; omega
  have binpos : 0 < ((2:ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2:ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2:ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show k.factorial.factorization 2 ≤ k-1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.prime_two.dvd_factorial.mpr (by omega),k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p^k.factorial.factorization p-1)) ≤ k * 3^m := by
    calc
      _ ≤ ∑ _p ∈ S, 3^m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3^m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (primes_fit k))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p^k.factorial.factorization p-1) inP
  change _ + (∑ p ∈ S, (p^k.factorial.factorization p-1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h₀ : k + 2 ≤ 2*3^m := by omega
  have h₁ := Nat.mul_le_mul_right (3^m) (show k ≤ 2*m+2 by omega)
  have h₂ : k+k*3^m+2 ≤ (2*m+4)*3^m := by nlinarith only [h₀,h₁]
  have h₃ := (h₂.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*m-1 ≤ k-1 by omega))
  have endpow : (2:ℕ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  omega


/-- The offsets from doubling one factor and halving a different one cover
all residues modulo 2k+1, as soon as four positions are available. -/
private lemma offsets (k u : ℕ) (hk : 4 ≤ k) (hu : u < 2*k+1) :
    ∃ a b : Fin k, a ≠ b ∧ 2 * a.val + (k-1) = u + b.val := by
  by_cases h : u < k-1
  · exact ⟨⟨0, by omega⟩, ⟨k-1-u, by omega⟩, (by intro he; have := congrArg Fin.val he; dsimp at this; omega), by dsimp; omega⟩
  let c := u - (k-1)
  have hc : c + (k-1) = u := by dsimp [c]; omega
  have hc' : c ≤ k+1 := by omega
  by_cases hz : c = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this, by dsimp; omega⟩
  by_cases ho : c = 1
  · exact ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by intro he; have := congrArg Fin.val he; simp at this, by dsimp; omega⟩
  let v := (c+1)/2
  let w := 2*v-c
  have hb : v < k ∧ w < k ∧ v ≠ w ∧ 2*v = c+w := by dsimp [v,w]; omega
  exact ⟨⟨v,hb.1⟩, ⟨w,hb.2.1⟩, fun e => hb.2.2.1 (congrArg Fin.val e), by dsimp; omega⟩

/-- Double the factor at a and halve the factor at b. The product is
preserved, and the offset identity makes the new sum exactly n. -/
private lemma transfer {k r n : ℕ} (hr : 0 < r) (a b : Fin k) (hab : a ≠ b)
    (hrel : 2*n + b.val = 2*(k*r) + r + 2*(∑ i : Fin k, i.val) + 2*a.val) :
    sumWithProduct k n := by
  classical
  let f (i : Fin k) := r + i.val
  let x (i : Fin k) := if i = a then 2*f a else if i = b then f b / 2 else f i
  let s := (univ.erase a).erase b
  have hin : b ∈ (univ : Finset (Fin k)).erase a := by simp [hab.symm]
  have sum_split (g : Fin k → ℕ) : ∑ i, g i = g a + (g b + ∑ i ∈ s, g i) := by
    have h₁ := add_sum_erase univ g (mem_univ a)
    have h₂ := add_sum_erase (univ.erase a) g hin
    dsimp [s]
    omega
  have prod_split (g : Fin k → ℕ) : ∏ i, g i = g a * (g b * ∏ i ∈ s, g i) := by
    dsimp [s]
    rw [mul_prod_erase (univ.erase a) g hin, mul_prod_erase univ g (mem_univ a)]
  have rest : ∀ i ∈ s, x i = f i := by
    intro i hi
    have h₁ := ne_of_mem_erase (mem_of_mem_erase hi)
    have h₂ := ne_of_mem_erase hi
    simp [x, h₁, h₂]
  have ha : x a = 2*f a := by simp [x]
  have hb : x b = f b / 2 := by simp [x,hab.symm]
  have hbase : ∑ i, f i = k*r + ∑ i : Fin k, i.val := by simp [f,sum_add_distrib]
  have heven : 2*(f b/2) = f b := by dsimp [f]; omega
  refine ⟨r, hr, x, ?_, ?_, ?_⟩
  · intro i
    by_cases h₁ : i = a
    · subst i; rw [ha]; dsimp [f]; omega
    by_cases h₂ : i = b
    · subst i; rw [hb]; dsimp [f] at *; omega
    · simp [x,h₁,h₂,f]; omega
  · rw [sum_split x, ha, hb, sum_congr rfl rest]
    rw [sum_split f] at hbase
    dsimp [f] at *
    omega
  · change (∏ i, x i) = ∏ i, f i
    rw [prod_split x, prod_split f, ha, hb, prod_congr rfl rest]
    calc
      2 * f a * (f b / 2 * ∏ i ∈ s, f i) = f a * ((2 * (f b / 2)) * ∏ i ∈ s, f i) := by ring
      _ = _ := by rw [heven]

/-- All n satisfying 2n ≥ k²+2 have a product representation, for k ≥ 4. -/
theorem product_tail (k n : ℕ) (hk : 4 ≤ k) (hn : k*k+2 ≤ 2*n) :
    sumWithProduct k n := by
  let T := ∑ i : Fin k, i.val
  have triangle (j : ℕ) : 2 * (∑ i : Fin j, i.val) + j = j*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith only [ih]
  have ht : 2*T+k = k*k := triangle k
  let v := 2*n+(k-1)-2*T
  let r := v/(2*k+1)
  let u := v%(2*k+1)
  have hv : 2*k+1 ≤ v := by dsimp [v]; omega
  have hr : 0 < r := Nat.div_pos hv (by omega)
  have hu : u < 2*k+1 := Nat.mod_lt _ (by omega)
  obtain ⟨a,b,hab,hab'⟩ := offsets k u hk hu
  have hv' : u + (2*k+1)*r = v := Nat.mod_add_div _ _
  have hmul : (2*k+1)*r = 2*(k*r)+r := by ring
  apply transfer hr a b hab
  change 2*n+b.val = 2*(k*r)+r+2*T+2*a.val
  dsimp only [v] at hv'
  omega

/-- We can rule out a short total by charging each mandatory prime factor
to the summand that supplies it. A second choice of weights handles k = 9. -/
private lemma product_exclusion (k M L A B C D : ℕ) (hM : M ≤ 39)
    (cost : ∀ j : Fin 39, 0 < j.val →
      A*j.val.factorization 2+B*j.val.factorization 3+
      C*j.val.factorization 5+D*j.val.factorization 7 ≤ j.val+L)
    (target : M+k*L ≤ A*k.factorial.factorization 2+B*k.factorial.factorization 3+
      C*k.factorial.factorization 5+D*k.factorial.factorization 7)
    {n : ℕ} (hn : n < M) : ¬ sumWithProduct k n := by
  rintro ⟨r,hr,x,hx,hs,hprod⟩
  have hd : k.factorial ∣ ∏ i, x i := by
    rw [hprod, Fin.prod_univ_eq_prod_range (fun i => r+i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have nz : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have factors (p : ℕ) : k.factorial.factorization p ≤ ∑ i, (x i).factorization p := by
    have h := (Nat.factorization_le_iff_dvd k.factorial_ne_zero nz).mpr hd p
    rw [Nat.factorization_prod (fun i _ => (hx i).ne'), Finsupp.finsetSum_apply] at h
    exact h
  have bound (i : Fin k) : x i ≤ n := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (mem_univ i)
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    cost ⟨x i, by have := bound i; omega⟩ (hx i))
  dsimp only at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, Finset.sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h₂ := Nat.mul_le_mul_left A (factors 2)
  have h₃ := Nat.mul_le_mul_left B (factors 3)
  have h₅ := Nat.mul_le_mul_left C (factors 5)
  have h₇ := Nat.mul_le_mul_left D (factors 7)
  omega

private lemma small_cost : ∀ j : Fin 39, 0 < j.val →
    2*j.val.factorization 2+3*j.val.factorization 3+
    5*j.val.factorization 5+7*j.val.factorization 7 ≤ j.val+0 := by decide +kernel

private lemma nine_cost : ∀ j : Fin 39, 0 < j.val →
    3*j.val.factorization 2+5*j.val.factorization 3+
    7*j.val.factorization 5+9*j.val.factorization 7 ≤ j.val+2 := by decide +kernel

/-- These six thresholds in Sun's question hold exactly, for all totals n. -/
theorem product_thresholds (k M : ℕ)
    (h : (k,M) ∈ ([(4,9),(5,14),(6,19),(7,26),(8,32),(9,39)] : List (ℕ × ℕ))) (n : ℕ) :
    sumWithProduct k n ↔ M ≤ n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  constructor
  · intro hp
    by_contra! hn
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals first
      | exact product_exclusion _ _ 0 2 3 5 7 (by decide) small_cost (by decide +kernel) hn hp
      | exact product_exclusion _ _ 2 3 5 7 9 (by decide) nine_cost (by decide +kernel) hn hp
  · intro hn
    have hk : 4 ≤ k := by rcases h with h|h|h|h|h|h <;> omega
    by_cases hlarge : k*k+2 ≤ 2*n
    · exact product_tail k n hk hlarge
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals try omega
    · have he : n = 32 := by omega
      subst n
      exact ⟨1, by decide, ![2,3,3,4,4,4,5,7], by decide +kernel, by decide +kernel, by decide +kernel⟩
    · have he : n = 39 ∨ n = 40 ∨ n = 41 := by omega
      rcases he with rfl|rfl|rfl
      · exact ⟨1, by decide, ![3,3,3,4,4,4,5,6,7], by decide +kernel, by decide +kernel, by decide +kernel⟩
      · exact ⟨1, by decide, ![2,3,3,4,4,5,6,6,7], by decide +kernel, by decide +kernel, by decide +kernel⟩
      · exact ⟨1, by decide, ![2,2,3,4,5,6,6,6,7], by decide +kernel, by decide +kernel, by decide +kernel⟩


/-- Represent every sum beyond the interval already supplied by the k! construction. -/
def H1 : Prop := ∀ k : ℕ, 2 < k →
  let P := k.factorial.primeFactors
  let t := min (k-P.card) (k.factorial.factorization 2)
  ∀ n : ℕ, k + (∑ p ∈ P, (p ^ k.factorial.factorization p - 1)) + 2^t ≤ n →
    sumWithLcm k n

/-- Eventual coverage for products of three consecutive positive integers. -/
def H2 : Prop := ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, M ≤ n → sumWithProduct 3 n

theorem main : H1 → H2 → type_of% @OMA.S_mo_507228.main := by
  intro htail hthree k hk
  let L := k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)
  let t := min (k-k.factorial.primeFactors.card) (k.factorial.factorization 2)
  have cover (n : ℕ) (hn : L ≤ n) : sumWithLcm k n := by
    by_cases h : L + 2^t ≤ n
    · exact htail k hk n h
    · have hd : n-L < 2^t := by omega
      have hrep := lcm_interval k (n-L) hd
      change sumWithLcm k (L + (n-L)) at hrep
      simpa [Nat.add_sub_of_le hn] using hrep
  refine ⟨fun n hn => cover n ((minimum_le_threshold k hk).trans hn), ?_, ?_⟩
  · refine ⟨L, by dsimp [L]; omega, fun n => ⟨fun h => lower_bound h, cover n⟩⟩
  · by_cases he : k = 3
    · subst k
      exact hthree
    · exact ⟨k*k+2, by omega, fun n hn => product_tail k n (by omega) (by omega)⟩

end OMA.R_mo_507228_R1
