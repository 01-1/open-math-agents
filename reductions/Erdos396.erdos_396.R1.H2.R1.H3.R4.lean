import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

/-!
Quarter the aligned modulus from R2 at the propagation step. The prime 7 already
in the odd part forces two additional carry positions in binary, because no sum
of two powers of two is a multiple of 7.

The odd-prime alignment follows the R2 reduction and @futurum-dev’s checked
small-prime argument.
-/

open Finset

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4

private lemma reflectVal {p a n i : ℕ} (hp : p.Prime) (hn : i < n)
    (hi : i + 1 < p ^ a) (ha : p ^ a ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  let v := (i + 1).factorization p
  have hv : v < a := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)).mpr h
    exact (not_le_of_gt hi) (Nat.le_of_dvd (by omega) hd)
  have hamp : n - i + (i + 1) = n + 1 := by omega
  have hdiv (j : ℕ) (hj : j ≤ a) : p ^ j ∣ n - i ↔ p ^ j ∣ i + 1 := by
    have h := (pow_dvd_pow p hj).trans ha
    rw [← hamp] at h
    exact ⟨fun hw => (Nat.dvd_add_iff_right hw).mpr h,
      fun hw => (Nat.dvd_add_iff_left hw).mpr h⟩
  have hiff (j : ℕ) (hj : j ≤ a) : j ≤ (n - i).factorization p ↔ j ≤ v := by
    rw [← hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0),
      show v = (i + 1).factorization p from rfl, ← hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)]
    exact hdiv j hj
  have hl := (hiff v hv.le).2 (le_refl v)
  have hu := not_le.mpr (Nat.lt_succ_self v)
  have hnu := mt (hiff (v + 1) hv).1 hu
  change (n - i).factorization p = v
  omega

private lemma mirrorNat {p a L n : ℕ} (hp : p.Prime) (hn : L ≤ n)
    (hL : L < p ^ a) (ha : p ^ a ∣ n + 1) :
    (n.descFactorial L).factorization p = L.factorial.factorization p := by
  rw [Nat.descFactorial_eq_prod_range, ← prod_range_add_one_eq_factorial,
    Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun i hi => reflectVal hp (by have := mem_range.mp hi; omega)
    (by have := mem_range.mp hi; omega) ha

private lemma carryCount {p n b : ℕ} (hp : p.Prime) (hb : 2 * n < p ^ b) (hn : 2 * n ≠ 0) :
    n.centralBinom.factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  rw [Nat.centralBinom, Nat.factorization_choose hp (by omega : n ≤ 2 * n)
    (Nat.log_lt_of_lt_pow hn hb)]
  rw [show 2 * n - n = n by omega]
  simp only [two_mul]

private lemma no_two_powers_seven (a m : ℕ) : ¬ 7 ∣ (2 : ℕ) ^ a + 2 ^ m := by
  have residues (k : ℕ) : (2 : ZMod 7) ^ k = 1 ∨ (2 : ZMod 7) ^ k = 2 ∨ (2 : ZMod 7) ^ k = 4 := by
    have he : k = 3 * (k / 3) + k % 3 := by omega
    have hpow : (2 : ZMod 7) ^ k = (2 : ZMod 7) ^ (k % 3) := by
      calc
        _ = (2 : ZMod 7) ^ (3 * (k / 3) + k % 3) := congrArg _ he
        _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
    rw [hpow]
    generalize hk : k % 3 = r
    have hr : r < 3 := by omega
    interval_cases r <;> decide
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ 7).mpr hd
  push_cast at hz
  rcases residues a with h | h | h <;> rcases residues m with g | g | g <;>
    rw [h, g] at hz <;> exact (by decide : _ ≠ (0 : ZMod 7)) hz

private lemma binary_low {n a i : ℕ} (ha : 2 ^ a ∣ n + 1) (hi : 1 ≤ i) (hia : i ≤ a) :
    2 ^ i ≤ 2 * (n % 2 ^ i) := by
  obtain ⟨t, ht⟩ := (pow_dvd_pow 2 hia).trans ha
  have hpos : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
  have hpbig : 2 ≤ (2 : ℕ) ^ i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
  cases t with
  | zero => simp at ht
  | succ t =>
    rw [Nat.mul_succ] at ht
    have heq : n = 2 ^ i * t + (2 ^ i - 1) := by omega
    rw [heq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : (2 : ℕ) ^ i - 1 < 2 ^ i)]
    omega

private lemma binary_extra {n a : ℕ} (ha : 2 ^ a ∣ n + 1) (h7 : 7 ∣ n + 1) :
    a + 2 ≤ n.centralBinom.factorization 2 := by
  let m := Nat.log 2 n
  let r := n - 2 ^ m
  let j := Nat.log 2 r + 1
  have hna : (2 : ℕ) ^ a < n + 1 := by
    have h := Nat.le_of_dvd (by omega) ha
    refine lt_of_le_of_ne h (fun he => ?_)
    rw [← he] at h7
    exact (by decide : ¬ Nat.Coprime 7 7) (((by decide : Nat.Coprime 7 2).pow_right a).coprime_dvd_right h7)
  have hn : n ≠ 0 := by have := pow_pos (by decide : 0 < (2 : ℕ)) a; omega
  have hmlow : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn
  have hmhigh : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have ham : a ≤ m := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show m + 1 ≤ a by omega)
    omega
  have hnrr : n = r + 2 ^ m := by dsimp [r]; omega
  have hrdiv : 2 ^ a ∣ r + 1 := by
    have := Nat.dvd_sub ha (pow_dvd_pow 2 ham)
    rwa [show n + 1 - 2 ^ m = r + 1 by omega] at this
  have hra : 2 ^ a < r + 1 := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hrdiv) (fun he => ?_)
    exact no_two_powers_seven a m ((show n + 1 = 2 ^ a + 2 ^ m by omega) ▸ h7)
  have hr : r ≠ 0 := by have := pow_pos (by decide : 0 < (2 : ℕ)) a; omega
  have hrlt : r < 2 ^ m := by rw [pow_succ] at hmhigh; omega
  have hja : a < j := by
    have hbound : r < 2 ^ j := Nat.lt_pow_succ_log_self (by decide) r
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    omega
  have hjm : j ≤ m := Nat.log_lt_of_lt_pow hr hrlt
  have hhigh : 2 * n < 2 ^ (m + 2) := by rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; omega
  rw [carryCount Nat.prime_two hhigh (by omega)]
  have hsub : insert (m + 1) (insert j (Icc 1 a)) ⊆
      ((Ico 1 (m + 2)).filter fun i => 2 ^ i ≤ 2 * (n % 2 ^ i)) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
      rw [Nat.mod_eq_of_lt hmhigh, pow_succ]
      omega
    rcases mem_insert.mp hi with rfl | hi
    · refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
      rw [show n % 2 ^ j = r % 2 ^ j by
        rw [hnrr, Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hjm), add_zero, Nat.mod_mod]]
      rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) r)]
      change 2 ^ (Nat.log 2 r + 1) ≤ 2 * r
      rw [pow_succ]
      have := Nat.pow_log_le_self 2 hr
      omega
    have ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), binary_low ha hi₁ hi₂⟩
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (fun h => by
    rcases mem_insert.mp h with h | h
    · omega
    · have := (mem_Icc.mp h).2
      omega), card_insert_of_notMem (fun h => (not_le_of_gt hja) (mem_Icc.mp h).2)] at hc
  simpa [Nat.add_assoc] using hc

private lemma two_rows_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L)
    (hy : 1 ≤ y) (hyL : y ≤ L) (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [prod_pair (by omega)]
    congr 1 <;> omega
  rw [← prod_range_add_one_eq_factorial, hprod]
  apply prod_dvd_prod_of_subset
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  exact mem_range.mpr (by omega)

private lemma two_depth {L : ℕ} (hL : 16 ≤ L) : L < 2 ^ (L.factorial.factorization 2 - 2) := by
  let m := Nat.log 2 L
  have hm : 4 ≤ m := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa)
  have hp := Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
  have hb : 16 ≤ (2 : ℕ) ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hdvd : (2 : ℕ) ^ (m + 3) ∣ L.factorial := by
    rw [pow_add]
    exact two_rows_dvd_factorial (by omega) hp (by decide) (by omega) (by omega)
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mp hdvd
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) L).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : m + 1 ≤ L.factorial.factorization 2 - 2))

private lemma factorial_split {L : ℕ} (hL : 4 ≤ L) : 4 * (L.factorial / 4) = L.factorial :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (by decide) hL)

private lemma small_pow_odd {p L : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hL : 4 ≤ L) (hpL : p ≤ L) :
    p ^ (max (L.factorial.factorization p) (Nat.log p L + 1)) ∣ (L.factorial / 4 * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
  let m := Nat.log p L
  let P := ∏ q ∈ (Ioc (L / 2) L).filter Nat.Prime, q
  have hf := factorial_split hL
  have hLn : L ≠ 0 := (hp.pos.trans_le hpL).ne'
  have hm : 1 ≤ m := (Nat.le_log_iff_pow_le hp.one_lt hLn).mpr (by simpa using hpL)
  have hpm := Nat.pow_log_le_self p hLn
  have hF : p ^ L.factorial.factorization p ∣ L.factorial * P :=
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr le_rfl).mul_right P
  have hF' : p ^ (m + 1) ∣ L.factorial * P := by
    by_cases htwo : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hme : m = 1
      · have hprod := two_rows_dvd_factorial (x := p) (y := 2 * p) hp.pos hpL
          (by have := hp.pos; omega) htwo (by have := hp.pos; omega)
        have haux : p ^ 2 ∣ p * (2 * p) := ⟨2, by ring⟩
        rw [hme]
        exact haux.trans hprod
      · have hne : p ^ m ≠ p := by
          have hpp : p < p ^ 2 := by nlinarith [hp.two_le]
          exact ne_of_gt (hpp.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
        rw [pow_succ]
        exact two_rows_dvd_factorial (pow_pos hp.pos _) hpm hp.pos hpL hne
    · have hlt : L < p ^ 2 := by nlinarith [hp.two_le]
      have he : m = 1 := by
        have ht := Nat.log_lt_of_lt_pow (by omega : L ≠ 0) hlt
        change m < 2 at ht
        omega
      have hprod : p ∣ P := dvd_prod_of_mem _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hp⟩)
      simpa [he, pow_two] using mul_dvd_mul (Nat.dvd_factorial hp.pos hpL) hprod
  have hfull : p ^ max (L.factorial.factorization p) (m + 1) ∣ 4 * (L.factorial / 4 * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
    rw [← mul_assoc, hf]
    rcases max_choice (L.factorial.factorization p) (m + 1) with e | e
    · simpa only [e] using hF
    · simpa only [e] using hF'
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp₂
    (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  have hc₄ : p.Coprime 4 := hcp.pow_right 2
  exact (hc₄.pow_left _).dvd_of_dvd_mul_left hfull

private lemma binary_alignment {n L : ℕ} (hL : 16 ≤ L) (hn : L ≤ n)
    (hdiv : (L.factorial / 4 * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1) :
    (n.descFactorial L).factorization 2 ≤ n.centralBinom.factorization 2 := by
  let a := L.factorial.factorization 2 - 2
  have hf := factorial_split (by omega : 4 ≤ L)
  have hfne : L.factorial / 4 ≠ 0 := by
    intro hz
    exact Nat.factorial_ne_zero L (by simpa [hz] using hf.symm)
  have hval : 2 + (L.factorial / 4).factorization 2 = L.factorial.factorization 2 := by
    have hv := congrArg (fun x : ℕ => x.factorization 2) hf
    rw [Nat.factorization_mul (by decide) hfne, Finsupp.add_apply] at hv
    rw [show (Nat.factorization 4) 2 = 2 from Nat.factorization_pow_self (n := 2) Nat.prime_two] at hv
    exact hv
  have hdiv₂ : 2 ^ a ∣ n + 1 :=
    (((Nat.prime_two.pow_dvd_iff_le_factorization hfne).mpr (by dsimp [a]; omega)).mul_right _).trans hdiv
  have h₇ : 7 ∣ n + 1 := by
    have h : 7 ∣ 4 * (L.factorial / 4) := by
      rw [hf]
      exact Nat.dvd_factorial (by decide) (by omega)
    exact (((by decide : Nat.Coprime 7 4).dvd_of_dvd_mul_left h).mul_right _).trans hdiv
  rw [mirrorNat Nat.prime_two hn (two_depth hL) hdiv₂]
  have hs := binary_extra hdiv₂ h₇
  dsimp [a] at hs
  omega

/-- The weakened progression pays every prime up to the window length. -/
def H1 : Prop := ∀ n L : ℕ, 16 ≤ L → L ≤ n → (L.factorial / 4 * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1 →
  ∀ p : ℕ, p.Prime → p ≤ L →
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p

/-- At the smaller alignment it remains to find an endpoint that pays the larger primes. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial / 4 * ∏ p ∈ (Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → k + 2 < p →
        (n.descFactorial (k + 2)).factorization p ≤ n.centralBinom.factorization p

/-- The new arithmetic step is independent of the existence hypothesis. -/
theorem payment : H1 := by
  intro n L hL hn hd p hp hpL
  by_cases he : p = 2
  · subst p
    exact binary_alignment hL hn hd
  · let a := max (L.factorial.factorization p) (Nat.log p L + 1)
    have hpa : p ^ a ∣ n + 1 := (small_pow_odd hp he (by omega) hpL).trans hd
    have hb : L < p ^ a := (Nat.lt_pow_succ_log_self hp.one_lt L).trans_le
      (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
    rw [mirrorNat hp hn hb hpa]
    exact (le_max_left _ _).trans ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (hpa.trans (Nat.succ_dvd_centralBinom n)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1.H3 := by
  intro hsmall hsearch k hk hprev
  obtain ⟨n, hn, ha, hlarge⟩ := hsearch k hk hprev
  refine ⟨n, (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr hn).ne'
    (Nat.centralBinom_ne_zero n)).mp ?_⟩
  intro p hp
  by_cases hlarge' : k + 2 < p
  · exact hlarge p hp hlarge'
  · exact hsmall n (k + 2) (by omega) hn ha p hp (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4
