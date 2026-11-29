import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2

/-!
For a window ending at n = A * (u+1) - 1, prescribe small prime
powers in A. It suffices to give primes up to k+1 exponent k+1 and
primes between k+1 and B exponent one. Larger exponents are allowed. For each large prime test at most s+1
possible multiplicities, using n mod p^e ≤ k to detect a window hit.
A finite sieve bounds the number of parameters where the truncation
misses any multiplicity. The choice s = 1 discards cubes, allowing
squares in the window. Both the width and the truncation are variable.

The block-count and telescoping arguments extend the fixed-width square
sieve in Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1. The root cutoff U is
specified by an integer power inequality so that rounding is explicit.
The explicit endpoint 182144294999999 handles k ≤ 5, including the
small-prime congruences. The outstanding existence question is H2 for k ≥ 6.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ k B A s T U : ℕ, k + 2 ≤ A → 0 < B →
    (∀ p : ℕ, p.Prime → B < p → ¬ p ∣ A) →
    A * T < (U + 1) ^ (s + 2) →
    ∃ bad : Finset ℕ,
      bad.card ≤ (k + 1) * (T / B ^ s / B + (U - B)) ∧
      ∀ u < T, u ∉ bad → ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        ¬ p ^ (s + 2) ∣ A * (u + 1) - 1 - i

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ B A s T U : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧
    A * T < (U + 1) ^ (s + 2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
      ∀ u ∈ G, let n := A * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n →
          ∀ e ∈ Icc 1 (s + 1), n % p ^ e ≤ k →
            e ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter
              fun j => p ^ j ≤ 2 * (n % p ^ j)).card

lemma residue_count (A r d T : ℕ) (hd : d.Coprime A) :
    ((range T).filter fun u => A * (u + 1) ≡ r [MOD d]).card ≤ T / d + 1 := by
  rw [← card_range (T / d + 1)]
  apply card_le_card_of_injOn (fun u => u / d)
  · intro u hu
    have huT := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro u hu v hv heq
    have h := ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm).cancel_left_of_coprime hd
    have hmod : u % d = v % d := Nat.ModEq.add_right_cancel' 1 h
    have hsum := Nat.mod_add_div u d
    change u / d = v / d at heq
    simpa only [heq, hmod, Nat.mod_add_div] using hsum.symm

lemma reciprocal_square_budget (Q B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (Q / (B+j+1)^2 + 1)) + Q / (B+L) ≤ Q / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hdiv : Q / d ^ 2 * d ≤ Q / d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hbudget : Q / d ^ 2 + Q / d ≤ Q / (B+L) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (calc
        _ = (Q / d^2) * (B+L) + (Q/d) * (B+L) := Nat.add_mul _ _ _
        _ ≤ Q/d + (Q/d) * (B+L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B+L ≤ d)).trans hdiv) _
        _ = (Q/d) * d := by dsimp only [d]; ring
        _ ≤ Q := Nat.div_mul_le_self _ _)
    change (∑ j ∈ range L, (Q / (B+j+1)^2 + 1)) + (Q / d^2 + 1) + Q/d ≤ Q/B + (L+1)
    omega

theorem power_tail_sieve : H1 := by
  classical
  intro k B A s T U hA hB hrough hU
  let hit (i j : ℕ) : Finset ℕ :=
    let p := B+j+1
    if p.Prime then (range T).filter fun u => A * (u+1) ≡ i+1 [MOD p^(s+2)] else ∅
  let bad := (range (k+1)).biUnion fun i => (range (U-B)).biUnion (hit i)
  refine ⟨bad, ?_, ?_⟩
  · have hcount (i j : ℕ) : (hit i j).card ≤ (T / B^s) / (B+j+1)^2 + 1 := by
      let p := B+j+1
      change (if p.Prime then _ else (∅ : Finset ℕ)).card ≤ (T / B^s) / p^2 + 1
      split_ifs with hp
      · have hcop : p.Coprime A := hp.coprime_iff_not_dvd.mpr (hrough p hp (by dsimp [p]; omega))
        have hbpow : B^s * p^2 ≤ p^(s+2) := by
          rw [pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [p]; omega) _)
        exact (residue_count A (i+1) (p^(s+2)) T
          (hcop.pow_left (s+2))).trans (Nat.add_le_add_right (by
            rw [Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_left hbpow (Nat.mul_pos (pow_pos (by omega) _) (pow_pos hp.pos _))) 1)
      · simp
    have hrow (i : ℕ) : ((range (U-B)).biUnion (hit i)).card ≤ T/B^s/B + (U-B) :=
      card_biUnion_le.trans ((sum_le_sum (fun j _ => hcount i j)).trans
        ((Nat.le_add_right _ _).trans (reciprocal_square_budget (T/B^s) B (U-B) (by omega))))
    calc
      bad.card ≤ ∑ i ∈ range (k+1), ((range (U-B)).biUnion (hit i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k+1), (T/B^s/B + (U-B)) := sum_le_sum (fun i _ => hrow i)
      _ = _ := by simp
  · intro u hu hgood i hi p hp hpB hdiv
    have hstart : k+2 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right A (Nat.succ_pos u))
    have hpos : 0 < A * (u+1) - 1 - i := by omega
    have hpow := (Nat.le_of_dvd hpos hdiv).trans
      ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans
        (Nat.mul_le_mul_left A (show u+1 ≤ T by omega))))
    have hpU : p ≤ U := by
      by_contra! h
      have h' := Nat.pow_le_pow_left (show U+1 ≤ p by omega) (s+2)
      change A*T < (U+1)^(s+2) at hU
      omega
    let j := p-(B+1)
    have hj : B+j+1 = p := by dsimp [j]; omega
    apply hgood
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩⟩
    simp only [hit, hj, if_pos hp, mem_filter, mem_range]
    refine ⟨hu, ((Nat.modEq_iff_dvd' (show i+1 ≤ A*(u+1) by omega)).mpr ?_).symm⟩
    simpa only [Nat.sub_sub, Nat.add_comm 1 i] using hdiv

lemma bounded_windows (K n : ℕ) (factors : List ℕ) (hKn : K < n)
    (hsmall : ∀ p ∈ range (K+2), p.Prime → p^(K+1) ∣ n+1)
    (hprod : ∀ i ∈ range (K+1), n-i ∣ factors.prod)
    (hprime : ∀ p ∈ factors, p.Prime)
    (hcheck : ∀ p ∈ factors, K+1 < p → ∀ i ∈ range (K+1),
      ¬ p ^ (((Ico 1 (Nat.log p (2*n) + 1)).filter
        fun j => p^j ≤ 2*(n % p^j)).card + 1) ∣ n-i) :
    ∀ k ≤ K, ∃ m : ℕ, k < m ∧
      (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ m+1) ∧
      (∀ p : ℕ, p.Prime → k+1 < p → ∀ i ≤ k,
        padicValNat p (m-i) ≤ m.centralBinom.factorization p) := by
  intro k hk
  refine ⟨n, by omega, ?_, ?_⟩
  · intro p hp hpk
    exact (pow_dvd_pow p (Nat.succ_le_succ hk)).trans
      (hsmall p (mem_range.mpr (by omega)) hp)
  · intro p hp hpk i hi
    let : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∣ n-i
    · have hiK : i ∈ range (K+1) := mem_range.mpr (by omega)
      have hpK : K+1 < p := by
        by_contra! hle
        have hs := (dvd_pow_self p (by omega : K+1 ≠ 0)).trans
          (hsmall p (mem_range.mpr (by omega)) hp)
        rw [show n+1 = (n-i)+(i+1) by omega] at hs
        have := Nat.le_of_dvd (Nat.succ_pos i) ((Nat.dvd_add_right hd).mp hs)
        omega
      obtain ⟨q,hq,hpq⟩ := hp.prime.dvd_prod_iff.mp (hd.trans (hprod i hiK))
      have heq := ((Nat.dvd_prime (hprime q hq)).mp hpq).resolve_left hp.ne_one
      subst q
      have havoid := hcheck p hq hpK i hiK
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
        Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)]
      simp only [two_mul] at havoid
      by_contra! he
      exact havoid ((padicValNat_dvd_iff_le (by omega : n-i ≠ 0)).mpr he)
    · simp [padicValNat.eq_zero_of_not_dvd hd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem finite_windows : ∀ k ≤ 5, ∃ m : ℕ, k < m ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ m+1) ∧
    (∀ p : ℕ, p.Prime → k+1 < p → ∀ i ≤ k,
      padicValNat p (m-i) ≤ m.centralBinom.factorization p) := by
  let factors : List ℕ :=
    [23, 11399, 20089, 34583,
     2, 1063, 21013, 4077221,
     3, 11, 683, 1297, 6230759,
     2, 2, 7, 7, 191, 317, 15348533,
     5, 19, 19, 757, 1381, 96527,
     2, 3, 523, 239873, 241981]
  apply bounded_windows 5 182144294999999 factors
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [factors, List.forall_mem_cons]
  · decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2.H2 := by
  intro hsieve hfind k
  by_cases hk : k ≤ 5
  · exact finite_windows k hk
  obtain ⟨B,A,s,T,U,hB,hA,hpr,hpow,hU,G,hGT,hcard,htest⟩ := hfind k (by omega)
  obtain ⟨bad,hbad,hgood⟩ := hsieve k B A s T U hA (by omega)
    (fun p hp hgt hd => hgt.not_ge ((hpr p hp).mp hd)) hU
  obtain ⟨u,hu,hout⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hcard)
  let n := A * (u+1) - 1
  have hstart : k+2 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right A (Nat.succ_pos u))
  have hn : n+1 = A*(u+1) := Nat.sub_add_cancel (by omega)
  have hkn : k < n := by dsimp [n]; omega
  refine ⟨n,hkn, ?_, ?_⟩
  · intro p hp hpk
    rw [hn]
    exact dvd_mul_of_dvd_left (hpow p hp hpk) _
  intro p hp hpk i hi
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : p ∣ n-i
  · have hne : n-i ≠ 0 := by omega
    have hpB : B < p := by
      by_contra! hle
      have hd1 : p ∣ n+1 := hn ▸ dvd_mul_of_dvd_left ((hpr p hp).mpr hle) _
      have hx : n+1 = (n-i)+(i+1) := by omega
      rw [hx] at hd1
      have hpi := (Nat.dvd_add_right hd).mp hd1
      have := Nat.le_of_dvd (Nat.succ_pos i) hpi
      omega
    let e := padicValNat p (n-i)
    have he : 0 < e := one_le_padicValNat_of_dvd hne hd
    have hv : e ≤ s+1 := by
      by_contra! h
      exact hgood u (mem_range.mp (hGT hu)) hout i hi p hp hpB
        ((padicValNat_dvd_iff_le hne).mpr (by omega : s+2 ≤ e))
    have hiq : i < p^e := (show i < p by omega).trans_le (Nat.le_self_pow he.ne' _)
    have hres := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr
      (show p^e ∣ n-i from pow_padicValNat_dvd)
    have hr : n % p^e ≤ k := by
      change i % p^e = n % p^e at hres
      rwa [← hres, Nat.mod_eq_of_lt hiq]
    have hpn := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans (Nat.sub_le n i)
    have hc := htest u hu p hp hpB hpn e (mem_Icc.mpr ⟨he,hv⟩) hr
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
      Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)]
    simpa only [n, two_mul] using hc
  · simp [padicValNat.eq_zero_of_not_dvd hd]

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
