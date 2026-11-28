import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Fixed-prime bounds for the thick kernel when the two-adic valuation is 64 modulo 128

Write Q = 67280421310721 and a = v₂(n). The unitary divisor product forces
Q to have positive multiplicity divisible by eight. If the multiplicity of
274177 is even, it too is positive and divisible by eight. If it is odd,
137089 occurs with positive multiplicity divisible by eight.

In either case the least repeated odd prime p other than 137089 is between
3151 and 201259. There are at most 18 repeated odd primes. If 7927 does not
occur exactly once, the upper endpoints improve to 36655 for p and eight for
the number of repeated odd primes. Both hypotheses ask for a bound depending on this fixed p.
Taking a maximum over the finite interval recovers a uniform bound.
The seed obstructions below further restrict the exponents in both hypotheses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- The Lucas certificate below is from the merged reduction by @adammcarter.

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17

-- Isolate one factor of the admissibility product and clear its denominator.
lemma kernel_pointwise_budget {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hOne (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).2
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hsub : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have hle : f p ≤ ∏ w ∈ S, f w := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun w hw ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hOne w (hsub hw)))
      (fun w hw _ ↦ hOne w hw)
  have h := hle.trans hupper
  change ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card) ≤ 2101 / 2097 at h
  exact_mod_cast (show 2101 * (S.card : ℚ) + 6299 ≤ 4 * p by
    linarith only [(div_le_iff₀ (hden p hp)).mp h])

-- A small factor of 2^192+1 rules out every multiple of 3 in this branch.
lemma exponent_not_multiple_of_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 128 = 64) (h769 : ¬ 769 ∣ n) :
    ¬ 3 ∣ padicValNat 2 n := by
  intro h3
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, h.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun p ↦ 1 + p ^ n.factorization p) hmem
  rw [prod_eq_two_mul h, Nat.factorization_def n Nat.prime_two, add_comm] at hprod
  have he : padicValNat 2 n = 192 * (2 * (a / 384) + 1) := by dsimp [a]; omega
  have hd : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [he]
    exact (by decide : 769 ∣ 2 ^ 192 + 1).trans (odd_mult ⟨a / 384, rfl⟩)
  exact h769 (((show Nat.Prime 769 by norm_num).dvd_mul.mp (hd.trans hprod)).resolve_left (by decide))

-- An odd multiple of 832 forces three different repeated primes that are 2 mod 3.
-- The known repeated prime 137089 or 274177 then exceeds the budget at 3329.
set_option maxRecDepth 4096 in
lemma exponent_not_multiple_of_thirteen {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hb : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) : ¬ 13 ∣ padicValNat 2 n := by
  intro h13
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨_, seed, uniqueParent, _⟩ := facts hP hK E
  have small (x : ℕ) (hx : x < 128) : x ∉ S := fun hxS ↦ (not_le.mpr hx) (hz x hxS).1
  have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, small 5 (by decide)⟩
  have he : padicValNat 2 n = 832 * (2 * (a / 1664) + 1) := by dsimp [a]; omega
  have hseed : 2 ^ 832 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [he]
    exact odd_mult ⟨a / 1664, rfl⟩
  have repeatedFactor (p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ 832 + 1) (hm : p % 3 = 2) : p ∈ S := by
    have ne2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ (2 : ℕ) ∣ 2 ^ 832 + 1) hd
    have ne5 : p ≠ 5 := by rintro rfl; exact (by decide : ¬ (5 : ℕ) ∣ 2 ^ 832 + 1) hd
    by_contra hs
    have hpP := seed p hp ne2 hs (hd.trans hseed)
    exact ne5 (uniqueParent 3 (by decide) (by decide) (small 3 (by decide))
      p hpP 5 h5P (by omega) (by decide))
  let F : ℕ := 2 ^ 64 + 1
  let C : ℕ := (2 ^ 832 + 1) / F / 3329
  obtain ⟨q, hq, hqF, hqm⟩ := exists_prime_mod3 F (by dsimp only [C, F]; decide)
  obtain ⟨r, hr, hrC, hrm⟩ := exists_prime_mod3 C (by dsimp only [C, F]; decide)
  have qS := repeatedFactor q hq (hqF.trans (by dsimp only [C, F]; decide : F ∣ 2 ^ 832 + 1)) hqm
  have rS := repeatedFactor r hr (hrC.trans (by dsimp only [C, F]; decide : C ∣ 2 ^ 832 + 1)) hrm
  have tS := repeatedFactor 3329 (by norm_num) (by decide) (by decide)
  have qr : q ≠ r := fun eq ↦ hq.ne_one (Nat.eq_one_of_dvd_coprimes
    (by dsimp only [C, F]; decide : F.Coprime C) hqF (eq ▸ hrC))
  have qt : q ≠ 3329 := by rintro rfl; exact (by dsimp only [C, F]; decide : ¬ 3329 ∣ F) hqF
  have rt : r ≠ 3329 := by rintro rfl; exact (by dsimp only [C, F]; decide : ¬ 3329 ∣ C) hrC
  obtain ⟨b, bS, bm⟩ : ∃ b ∈ S, b % 3 = 1 := by
    rcases hb with hd | hd
    · exact ⟨274177, (hS _).mpr ⟨by norm_num, by decide, hd⟩, by decide⟩
    · exact ⟨137089, (hS _).mpr ⟨by norm_num, by decide, hd⟩, by decide⟩
  have qb : q ≠ b := by omega
  have rb : r ≠ b := by omega
  have tb : 3329 ≠ b := by omega
  have hsub : ({q, r, 3329, b} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro qS ⟨rS, tS, bS⟩
  have hn := Finset.card_le_card hsub
  have hfour : ({q, r, 3329, b} : Finset ℕ).card = 4 := by simp [qr, qt, rt, qb, rb, tb]
  have hbudget := kernel_pointwise_budget tS (fun z hzs ↦ (hz z hzs).2) hupper
  omega




lemma repeated_of_seed_mod_three {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ padicValNat 2 n + 1) (hm : p % 3 = 2) : p ∈ S := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨_, seed, uniqueParent, _⟩ := facts hP hK E
  have small (x : ℕ) (hx : x < 128) : x ∉ S := fun hxS ↦ (not_le.mpr hx) (hz x hxS)
  have h5P := (hmem 5).mpr ⟨by decide, by decide, h5, small 5 (by decide)⟩
  have ne2 : p ≠ 2 := by
    rintro rfl
    have he : 0 < padicValNat 2 n := by omega
    have heven := dvd_pow_self 2 he.ne'
    omega
  have ne5 : p ≠ 5 := by
    rintro rfl
    exact no_div (c := 4) (t := 1) (by decide) (by decide) (by decide) (by omega) hd
  by_contra hs
  exact ne5 (uniqueParent 3 (by decide) (by decide) (small 3 (by decide))
    p (seed p hp ne2 hs hd) 5 h5P (by omega) (by decide))

lemma kernel_subset_budget {S T : Finset ℕ} {k : ℕ} (hT : T ⊆ S) (hk : k ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ))) ≤ 2101 / 2097 := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card)
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hk' : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have hone (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).mpr
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  refine le_trans (b := ∏ z ∈ T, f z) (Finset.prod_le_prod ?_ ?_) ?_
  · intro z hzT
    exact div_nonneg (by positivity) (by linarith only [hden z (hT hzT), hk'])
  · intro z hzT
    exact div_le_div_of_nonneg_left (by positivity) (hden z (hT hzT)) (by linarith)
  exact (Finset.prod_le_prod_of_subset_of_one_le (f := f) hT
    (fun z hzt ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hone z (hT hzt)))
    (fun z hzs _ ↦ hone z hzs)).trans hupper

-- Pairwise coprime divisors each equal to 2 modulo 3 require different prime factors.
lemma cofactor_count {k a b : ℕ} {S : Finset ℕ} (D : Fin k → ℕ)
    (hmod : ∀ i, D i % 3 = 2) (hcop : ∀ i j, i ≠ j → (D i).Coprime (D j))
    (hdiv : ∀ i, D i ∣ 2 ^ a + 1)
    (hforced : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hbS : b ∈ S) (hbm : b % 3 = 1) : k + 1 ≤ S.card := by
  classical
  choose q hq hqd hqm using fun i ↦ exists_prime_mod3 (D i) (hmod i)
  have hinj : Function.Injective q := by
    intro i j he
    by_contra hne
    exact (hq i).ne_one (Nat.eq_one_of_dvd_coprimes (hcop i j hne) (hqd i) (he ▸ hqd j))
  have hmem : ∀ i, q i ∈ S.erase b := by
    intro i
    have hdiff : q i ≠ b := fun he ↦ by have hm := hqm i; rw [he, hbm] at hm; contradiction
    exact Finset.mem_erase.mpr ⟨hdiff, hforced _ (hq i) ((hqd i).trans (hdiv i)) (hqm i)⟩
  have hle := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S.erase b) q
    (fun i _ ↦ hmem i) hinj.injOn
  simpa [Finset.card_erase_of_mem hbS, Nat.le_sub_one_iff_lt (Finset.card_pos.mpr ⟨b, hbS⟩)] using hle

set_option maxRecDepth 4096 in
lemma exponent_not_multiple_of_713 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hb : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) : ¬ 713 ∣ padicValNat 2 n := by
  intro h713
  let a := padicValNat 2 n
  have he23 : a = 1472 * (2 * (a / 2944) + 1) := by dsimp [a]; omega
  have he31 : a = 1984 * (2 * (a / 3968) + 1) := by dsimp [a]; omega
  have seed23 : 2 ^ 1472 + 1 ∣ 2 ^ a + 1 := he23 ▸ odd_mult (c := 1472) ⟨a / 2944, rfl⟩
  have seed31 : 2 ^ 1984 + 1 ∣ 2 ^ a + 1 := he31 ▸ odd_mult (c := 1984) ⟨a / 3968, rfl⟩
  let F : ℕ := 2 ^ 64 + 1
  let D : Fin 5 → ℕ := ![F, 11777, (2 ^ 1472 + 1) / F / 11777, 7937, (2 ^ 1984 + 1) / F / 7937]
  have hmod : ∀ i, D i % 3 = 2 := by dsimp only [D, F]; decide
  have hcop : ∀ i j, i ≠ j → (D i).Coprime (D j) := by dsimp only [D, F]; decide
  have hdiv : ∀ i, D i ∣ 2 ^ a + 1 := by
    have hn : ∀ i, D i ∣ 2 ^ 1472 + 1 ∨ D i ∣ 2 ^ 1984 + 1 := by dsimp only [D, F]; decide
    intro i
    exact (hn i).elim (fun hd ↦ hd.trans seed23) (fun hd ↦ hd.trans seed31)
  have hforced (p : ℕ) (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hm : p % 3 = 2) : p ∈ S :=
    repeated_of_seed_mod_three h hS (fun z zS ↦ (hz z zS).1) ha h5 hp hd hm
  have s23 := hforced 11777 (by norm_num) ((by decide : 11777 ∣ 2 ^ 1472 + 1).trans seed23) (by decide)
  have s31 := hforced 7937 (by norm_num) ((by decide : 7937 ∣ 2 ^ 1984 + 1).trans seed31) (by decide)
  obtain ⟨b, bS, bval⟩ : ∃ b ∈ S, b = 137089 ∨ b = 274177 := by
    rcases hb with hd | hd
    · exact ⟨274177, (hS _).mpr ⟨by norm_num, by decide, hd⟩, Or.inr rfl⟩
    · exact ⟨137089, (hS _).mpr ⟨by norm_num, by decide, hd⟩, Or.inl rfl⟩
  have bm : b % 3 = 1 := bval.elim (fun e ↦ e ▸ (by decide)) (fun e ↦ e ▸ (by decide))
  have hc := cofactor_count D hmod hcop hdiv hforced bS bm
  have hsub : ({7937, 11777, b} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro s31 ⟨s23, bS⟩
  have hBudget := kernel_subset_budget hsub hc (fun z zS ↦ (hz z zS).2) hupper
  rcases bval with rfl | rfl <;> norm_num [Finset.prod_insert] at hBudget



theorem exponent_sieve {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hb : 274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) :
    Nat.Coprime (padicValNat 2 n) 39 ∧ ¬ 713 ∣ padicValNat 2 n := by
  have h769 : ¬ 769 ∣ n := by
    intro hd
    have hcases := hsmall 769 (by norm_num) hd (by decide)
    omega
  have h3 := exponent_not_multiple_of_three h ha h769
  have h13 := exponent_not_multiple_of_thirteen h hS hz hupper ha h5 hb
  refine ⟨?_, exponent_not_multiple_of_713 h hS hz hupper ha h5 hb⟩
  rw [show 39 = 3 * 13 by decide, Nat.coprime_mul_iff_right]
  exact ⟨((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3).symm,
    ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr h13).symm⟩

lemma component_factor {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun t ↦ 1 + t ^ n.factorization t) hmem
  rw [prod_eq_two_mul h, add_comm] at hprod
  exact (hq.dvd_mul.mp (hd.trans hprod)).resolve_left hq2

lemma component_odd_multiple {p q e d : ℕ}
    (hd : q ∣ p ^ d + 1) (he : e = d * (2 * (e / (2*d)) + 1)) : q ∣ p ^ e + 1 := by
  have ho : Odd (2 * (e / (2*d)) + 1) := ⟨e / (2*d), rfl⟩
  have ht := ho.nat_add_dvd_pow_add_pow (p ^ d) 1
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hd.trans ht

lemma no_second_five {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h25 : ¬ 5 ^ 2 ∣ n) (h19 : 19 ∣ n) (he19 : n.factorization 19 = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hne : p ≠ 19) : ¬ 5 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hsub : ({19, p} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨by decide, h19, h.2.ne'⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩))
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun t ↦ 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair (Ne.symm hne), prod_eq_two_mul h, he19, pow_one] at hh
  have h25d : 25 ∣ 2*n := (mul_dvd_mul (by decide : 5 ∣ 1 + 19) (by simpa [add_comm] using hd)).trans hh
  exact h25 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25d)

lemma eight_dvd_of_components {p e u v w : ℕ}
    (hu : u ∣ p + 1) (hv : v ∣ p ^ 2 + 1) (hw : w ∣ p ^ 4 + 1)
    (nu : ¬ u ∣ p ^ e + 1) (nv : ¬ v ∣ p ^ e + 1) (nw : ¬ w ∣ p ^ e + 1) : 8 ∣ e := by
  have h1 : 2 ∣ e := by
    by_contra hh
    apply nu
    exact component_odd_multiple (d := 1) (by simpa using hu) (by omega)
  have h2 : 4 ∣ e := by
    by_contra hh
    exact nv (component_odd_multiple hv (by omega))
  by_contra hh
  exact nw (component_odd_multiple hw (by omega))

lemma exponent_double_class {e : ℕ} (he : 2 ∣ e) (h : ¬ 4 ∣ e) : e = 2 * (2 * (e / 4) + 1) := by omega

lemma exponent_four_class {e : ℕ} (he : 4 ∣ e) (h : ¬ 8 ∣ e) : e = 4 * (2 * (e / 8) + 1) := by omega

lemma exponent_odd_class {e : ℕ} (he : Odd e) : e = 1 * (2 * (e / 2) + 1) := by
  obtain ⟨t, ht⟩ := he
  omega

set_option maxHeartbeats 600000 in
theorem forced_eighth_powers {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hsz : 2 ≤ S.card) (ha : padicValNat 2 n % 128 = 64) (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) ∧
    ((274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) ∨
     (137089 ^ 8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177))) := by
  have primeA : Nat.Prime 274177 := by norm_num
  have primeB : Nat.Prime 137089 := by norm_num
  have primeQ := prime_67280421310721
  have absent (q : ℕ) (hq : q.Prime) (hs : q < 1899)
      (hbad : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783) : ¬ q ∣ n := by
    intro hqN
    have hx := hsmall q hq hqN hs
    rcases hbad with ⟨q2, q3, q5, q7, q19, q31, q223, q991, q1783⟩
    simp [q2, q3, q5, q7, q19, q31, q223, q991, q1783] at hx
  have noSq (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hlt : p < 2626) : ¬ p ^ 2 ∣ n := by
    intro hd
    have hbound := kernel_pointwise_budget ((hS p).mpr ⟨hp, hodd, hd⟩) hz hupper
    omega
  have single (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hpn : p ∣ n) (hlt : p < 2626) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd h.2.ne' hpn
    have hlt2 : ¬ 2 ≤ n.factorization p := fun hh ↦ noSq p hp hodd hlt ((hp.pow_dvd_iff_le_factorization h.2.ne').mpr hh)
    omega
  have no2617 : ¬ 2617 ∣ n := by
    intro hd
    have hp : Nat.Prime 2617 := by norm_num
    have he := single 2617 hp (by decide) hd (by decide)
    apply absent 11 (by decide) (by decide) (by decide)
    apply component_factor h hp hd (by decide) (by decide)
    rw [he]
    decide
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have seedbase : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have he : padicValNat 2 n = 64 * (2 * (padicValNat 2 n / 128) + 1) := by omega
    rw [he]
    exact odd_mult ⟨padicValNat 2 n / 128, rfl⟩
  have seedFactor (q : ℕ) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hd : q ∣ 2 ^ 64 + 1) : q ∣ n := by
    apply component_factor h Nat.prime_two h2 hq hq2
    rw [Nat.factorization_def n Nat.prime_two]
    exact hd.trans seedbase
  have hQN := seedFactor _ primeQ (by decide) (by decide)
  have hAN := seedFactor _ primeA (by decide) (by decide)
  have banned {p q : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hnq : ¬ q ∣ n) :
      ¬ q ∣ p ^ n.factorization p + 1 := fun hd ↦ hnq (component_factor h hp hpn hq hq2 hd)
  have notFive {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hne : p ≠ 19) : ¬ 5 ∣ p ^ n.factorization p + 1 :=
    no_second_five h (noSq 5 (by decide) (by decide) (by decide)) h19 (single 19 (by decide) (by decide) h19 (by decide)) hp hpn hne
  have lift8 {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (he : 8 ∣ n.factorization p) : p ^ 8 ∣ n := by
    exact (hp.pow_dvd_iff_le_factorization h.2.ne').mpr
      (Nat.le_of_dvd (hp.factorization_pos_of_dvd h.2.ne' hpn) he)
  have hQ8 : 8 ∣ n.factorization 67280421310721 := by
    apply eight_dvd_of_components (p := 67280421310721) (u := 109) (v := 13) (w := 17) (by decide) (by decide) (by decide)
    all_goals exact banned primeQ hQN (by decide) (by decide) (absent _ (by decide) (by decide) (by decide))
  refine ⟨⟨lift8 primeQ hQN hQ8, hQ8⟩, ?_⟩
  by_cases he : Odd (n.factorization 274177)
  · have hd : 137089 ∣ 274177 ^ n.factorization 274177 + 1 := by
      apply component_odd_multiple (d := 1) (by decide)
      exact exponent_odd_class he
    have hBN := component_factor h primeA hAN primeB (by decide) hd
    have hB8 : 8 ∣ n.factorization 137089 := by
      apply eight_dvd_of_components (p := 137089) (u := 5) (v := 109) (w := 313) (by decide) (by decide) (by decide)
      · exact notFive primeB hBN (by decide)
      all_goals exact banned primeB hBN (by norm_num) (by decide) (absent _ (by norm_num) (by decide) (by decide))
    exact Or.inr ⟨lift8 primeB hBN hB8, hB8, he⟩
  · have hev : 2 ∣ n.factorization 274177 := by
      exact (Nat.not_odd_iff_even.mp he).two_dvd
    have h4 : 4 ∣ n.factorization 274177 := by
      by_contra hh
      exact notFive primeA hAN (by decide) (component_odd_multiple (d := 2) (by decide) (exponent_double_class hev hh))
    have h8 : 8 ∣ n.factorization 274177 := by
      by_contra hh
      exact banned primeA hAN (show Nat.Prime 2617 by norm_num) (by decide) no2617
        (component_odd_multiple (d := 4) (by decide) (exponent_four_class h4 hh))
    exact Or.inl ⟨lift8 primeA hAN h8, h8⟩

-- The chain weights and parent tables below are from @adammcarter's merged
-- Erdos1052C16.node_pair_in and node_pair_out. The two chains share one
-- certificate, with a different terminal weight at 991 and a different
-- allowance for odd parts supported on S.
namespace PrimeKernelBudget

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem chain_certificate {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (tail δ : ℚ)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (7866 / 7862) * δ)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P)
    (gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q)
    (mode : (7927 ∉ P ∧ tail = 126848 / 126846 ∧ δ = 1 / 5848) ∨
      (7927 ∈ P ∧ 7927 ∉ N ∧ (∀ z ∈ N, 7927 ≤ z) ∧
        tail = 7928 / 7927 * (1014656 / 1014654) ∧ δ = 1 / 11521)) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have tails : tail = 126848 / 126846 ∨ tail = 7928 / 7927 * (1014656 / 1014654) :=
    mode.elim (fun h ↦ Or.inl h.2.1) (fun h ↦ Or.inr h.2.2.2.1)
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * tail) else
      if p = 991 then 992 / 991 * tail else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * tail) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * tail := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; rcases tails with rfl | rfl <;> norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; rcases tails with rfl | rfl <;> norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (4 / 3 * (7866 / 7862) * δ) (by
    rcases mode with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; rcases tails with rfl | rfl <;> norm_num
    by_cases e991 : c = 991
    · subst e991
      rcases mode with ⟨none, rfl, _⟩ | ⟨m7927, _, _, rfl, _⟩
      · have hge : 126847 ≤ p := T991c (hP p hp).1 hd
          (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
          (fun r hr hr2 hrd ↦ if hrN : r ∈ N then (by have := hNb r hrN; omega)
            else hmin r hr hr2 hrN hrd)
          (fun eq ↦ none (eq ▸ hp))
        rw [b991]
        exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
      · obtain rfl : p = 7927 := S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
          p hp 7927 m7927 hd (by norm_num)
        rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      rcases mode with ⟨none, _, _⟩ | ⟨_, outsideN, lowerN, _, _⟩
      · exact False.elim (none hc)
      · have hge : 1014655 ≤ p := T7927w (hP p hp).1 hd
          (S4b 7927 (by norm_num) (by norm_num) outsideN p hp)
          (fun r hr hr2 hrd ↦ if h : r ∈ N then lowerN r h else hmin r hr hr2 h hrd)
        rw [b7927]
        exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases tails with rfl | rfl <;> norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]
    rcases mode with ⟨_, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> norm_num

/-- The full Euler product for the repeated primes inherits a factor of 1/(k+3)
from the admissibility product whenever there are at least k repeated primes. -/
theorem reciprocal_budget {S : Finset ℕ} (k : ℕ) (hk : k ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097) :
    ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + (1 / ((k : ℚ) + 3)) * (4 / 2097) := by
  let c : ℚ := (k : ℚ) + 3
  have hc : 1 ≤ c := by
    dsimp [c]
    have hk0 : (0 : ℚ) ≤ k := by positivity
    linarith only [hk0]
  have cpos : 0 < c := by linarith
  have hkm : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have hden (z : ℕ) (h : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz z h
    linarith
  have dm (z : ℕ) : (z : ℚ) - 2 - S.card ≤ z - 1 := by
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hlarge : ∏ z ∈ S, (1 + c / ((z : ℚ) - 1)) ≤ 2101 / 2097 := by
    apply le_trans _ upper
    refine Finset.prod_le_prod (fun z h ↦ ?_) (fun z h ↦ ?_)
    · have hp : 0 < (z : ℚ) - 1 := (hden z h).trans_le (dm z)
      positivity
    · have first := div_le_div_of_nonneg_left cpos.le (hden z h) (dm z)
      have cm : c ≤ (S.card : ℚ) + 3 := by dsimp [c]; linarith
      have second := div_le_div_of_nonneg_right cm (hden z h).le
      have eq : ((z : ℚ) + 1) / (z - 2 - S.card) = 1 + ((S.card : ℚ) + 3) / (z - 2 - S.card) := by
        field_simp [(hden z h).ne']
        ring
      linarith only [first, second, eq]
  have hs := prod_one_add_mul_le S (fun z ↦ c / ((z : ℚ) - 1)) (1 / c) (by positivity)
    ((div_le_one cpos).mpr hc) (fun z h ↦ div_nonneg cpos.le ((hden z h).trans_le (dm z)).le)
  have heq (z : ℕ) (h : z ∈ S) :
      1 + (1 / c) * (c / ((z : ℚ) - 1)) = (z : ℚ) / (z - 1) := by
    have hp : 0 < (z : ℚ) - 1 := (hden z h).trans_le (dm z)
    field_simp [hp.ne', cpos.ne']
    ring
  rw [Finset.prod_congr rfl heq] at hs
  change _ ≤ 1 + (1 / c) * (4 / 2097)
  exact hs.trans (by
    have hgap : (∏ z ∈ S, (1 + c / ((z : ℚ) - 1))) - 1 ≤ 4 / 2097 := by linarith only [hlarge]
    linarith only [mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 1 / c)])

theorem leaf_sum {S : Finset ℕ} (hN : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z) (d : ℚ)
    (hE : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + d) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (7866 / 7862) * d := by
  have huLarge (u : ℕ) (hu : u ∈ U) : 2622 ≤ u := by
    obtain ⟨u0, u1, smooth⟩ := hU u hu
    exact ((hN _ (smooth _ (Nat.minFac_prime u1) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero u0))
  have h1 : 1 ∉ U := fun h ↦ (hU 1 h).2.1 rfl
  have hs := smooth_recip S (fun z h ↦ (hN z h).1) (insert 1 U) (fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero, fun r hr hd ↦ False.elim ((not_lt_of_ge (Nat.le_of_dvd one_pos hd)) hr.one_lt)⟩
    · exact ⟨(hU u hu).1, (hU u hu).2.2⟩)
  rw [Finset.sum_insert h1] at hs
  simp only [Nat.cast_one, div_one] at hs
  have hsum : ∑ u ∈ U, 1 / (u : ℚ) ≤ d := by linarith only [hs, hE]
  calc
    _ ≤ ∑ u ∈ U, (4 / 3 * (7866 / 7862) * (1 / (u : ℚ))) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hx := xw_le (c := 2622) (by norm_num) (huLarge u hu)
      norm_num at hx ⊢
      exact hx
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Cost forced by the unitary balance equation, separately according to whether
7927 occurs to exponent one. The second inequality uses the parent bound at 7927. -/
theorem required_product {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (known : 5 ∣ n ∧ 19 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n)
    (ha : 20 ≤ padicValNat 2 n) (hc : 2 ≤ S.card) :
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) →
       1 + 1 / 5848 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1))) ∧
    ((7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → (∀ z ∈ S, 7927 ≤ z) →
       1 + 1 / 11521 < ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1))) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 20) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z h ↦ ⟨((hS z).mp h).1, hz z h⟩
  have hNb := adm_ge_2100 hNS upper
  have hY := adm_hY hNS upper
  have hge := ge_2622 (fun z zs ↦ (hNS z zs).1.ne_zero) (adm_hY5 hNS hc upper)
  have hN : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z := fun z zs ↦ ⟨(hNS z zs).1, hge z zs⟩
  obtain ⟨K, K', P, hP, hK, _, hKr0, eq, hm⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, uniqueParent, _⟩ := facts hP hK eq
  have mem (q : ℕ) (hp : q.Prime) (hd : q ∣ n) (hl : q < 2100) (hq : q ≠ 2) : q ∈ P :=
    (hm q).mpr ⟨hp, hq, hd, big_notMem hNb hl⟩
  obtain ⟨d5,d19,d223,d991,d1783⟩ := known
  have m5 := mem 5 (by norm_num) d5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) d19 (by decide) (by decide)
  have m223 := mem 223 (by norm_num) d223 (by decide) (by decide)
  have m991 := mem 991 (by norm_num) d991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) d1783 (by decide) (by decide)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd ↦
    uniqueParent 3 (by decide) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd ↦
    uniqueParent 5 (by decide) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q qp lt
    obtain ⟨prime, neq, dvd, _⟩ := (hm q).mp qp
    have poss := small q prime dvd (lt.trans (by decide))
    rcases poss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact False.elim (neq rfl) | decide | norm_num at lt
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q qp ne3 ne5 ne7 ne19 ne31 ne223
    by_contra! low
    obtain ⟨prime, ne2, hd, _⟩ := (hm q).mp qp
    have poss := small q prime hd (low.trans (by decide))
    rcases poss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  have n607 : 607 ∉ P := by
    intro hp
    have hh := small 607 (by norm_num) ((hm _).mp hp).2.2.1 (by decide)
    norm_num at hh
  have iff7927 : 7927 ∈ P ↔ 7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n := by
    rw [hm 7927, hS 7927]
    norm_num
  constructor
  · intro out
    by_contra! hbound
    exact chain_certificate hP hNS hK hKr hNb (126848 / 126846) (1 / 5848)
      (leaf_sum hN _ hbound) eq ha T3 T5 hs m223 m991 m1783 n607 gap
      (Or.inl ⟨fun hs ↦ out (iff7927.mp hs), rfl, rfl⟩)
  · intro inside hN7
    by_contra! hbound
    have m7927 := iff7927.mpr inside
    exact chain_certificate hP hNS hK hKr hNb (7928 / 7927 * (1014656 / 1014654)) (1 / 11521)
      (leaf_sum hN _ hbound) eq ha T3 T5 hs m223 m991 m1783 n607 gap
      (Or.inr ⟨m7927, ((hm _).mp m7927).2.2.2, hN7, rfl, rfl⟩)

theorem euler_factor_antitone {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) :
    (y : ℚ) / (y - 1) ≤ (x : ℚ) / (x - 1) := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hxy']

/-- Keep the Euler factors of Q and b separate from the other k primes.
The estimates become sharpest when b is 137089 or 274177. -/
theorem reciprocal_fixed {S : Finset ℕ} {t b k : ℕ} (ht : 1 < t)
    (hQ : 67280421310721 ∈ S) (hb : b ∈ S) (hbQ : b ≠ 67280421310721) (hb1 : 1 < b)
    (hc : S.card ≤ k + 2) (hrest : ∀ z ∈ S, z ≠ b → t ≤ z) :
    ∏ z ∈ S, ((z : ℚ) / (z - 1)) ≤
      ((t : ℚ) / (t - 1)) ^ k * ((b : ℚ) / (b - 1)) * (67280421310721 / 67280421310720) := by
  let f (z : ℕ) : ℚ := (z : ℚ) / (z - 1)
  let T := S.erase 67280421310721
  have bT : b ∈ T := Finset.mem_erase.mpr ⟨hbQ, hb⟩
  have hcard : (T.erase b).card ≤ k := by
    rw [Finset.card_erase_of_mem bT]
    dsimp [T]
    rw [Finset.card_erase_of_mem hQ]
    omega
  have tpos : (1 : ℚ) < t := by exact_mod_cast ht
  have tOne : 1 ≤ f t := (le_div_iff₀ (by linarith : (0 : ℚ) < t - 1)).mpr (by linarith)
  have hle : ∏ z ∈ T.erase b, f z ≤ (f t) ^ k := by
    calc
      _ ≤ (f t) ^ (T.erase b).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun z zs ↦ ?_) (fun z zs ↦ ?_)
        · obtain ⟨zB, zT⟩ := Finset.mem_erase.mp zs
          have h := hrest z (Finset.mem_of_mem_erase zT) zB
          have hpos : (1 : ℚ) < z := by exact_mod_cast (ht.trans_le h)
          exact div_nonneg (by positivity) (by linarith)
        · obtain ⟨zB, zT⟩ := Finset.mem_erase.mp zs
          exact euler_factor_antitone ht (hrest z (Finset.mem_of_mem_erase zT) zB)
      _ ≤ _ := pow_le_pow_right₀ tOne hcard
  have bpos : (1 : ℚ) < b := by exact_mod_cast hb1
  have hnonneg : 0 ≤ f b := div_nonneg (by positivity) (by linarith)
  have hle' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hnonneg)
    (by norm_num [f] : 0 ≤ f 67280421310721)
  rw [Finset.prod_erase_mul T f bT] at hle'
  change (∏ z ∈ S.erase 67280421310721, f z) * f 67280421310721 ≤ _ at hle'
  rw [Finset.prod_erase_mul S f hQ] at hle'
  simpa only [f, Nat.cast_ofNat, show (67280421310721 : ℚ) - 1 = 67280421310720 by norm_num] using hle'

theorem numerical_limits {S : Finset ℕ} {p : ℕ} (hQ : 67280421310721 ∈ S)
    (hb : 137089 ∈ S ∨ 274177 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (least : ∀ z ∈ S, z ≠ 137089 → p ≤ z) :
    (1 + 1 / 5848 < ∏ z ∈ S, ((z : ℚ) / (z - 1)) →
      S.card ≤ 8 ∧ p ≤ 36655) ∧
    (((∀ z ∈ S, 7927 ≤ z) → 1 + 1 / 11521 < ∏ z ∈ S, ((z : ℚ) / (z - 1))) →
      S.card ≤ 18 ∧ p ≤ 201259) := by
  have fixed (t k : ℕ) (ht : 1 < t) (hp : t ≤ p) (hc : S.card ≤ k + 2) :
      ∏ z ∈ S, ((z : ℚ) / (z - 1)) ≤
      ((t : ℚ) / (t - 1)) ^ k * (137089 / 137088) * (67280421310721 / 67280421310720) := by
    by_cases hB : 137089 ∈ S
    · simpa only [Nat.cast_ofNat, show (137089 : ℚ) - 1 = 137088 by norm_num] using reciprocal_fixed ht hQ hB (by decide) (by decide) hc
        (fun z zs ne ↦ hp.trans (least z zs ne))
    · have hA := hb.resolve_left hB
      have hh := reciprocal_fixed ht hQ hA (by decide) (by decide) hc
        (fun z zs _ ↦ hp.trans (least z zs (fun eq ↦ hB (eq ▸ zs))))
      refine hh.trans ?_
      have tp : (1 : ℚ) < t := by exact_mod_cast ht
      have nn : 0 ≤ ((t : ℚ) / (t - 1)) ^ k := pow_nonneg (div_nonneg (by positivity) (by linarith)) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by norm_num : ((274177 : ℕ) : ℚ) / (274177 - 1) ≤ 137089 / 137088) nn) (by norm_num)
  constructor
  · intro cost
    have hc : S.card ≤ 8 := by
      by_contra! hc
      have he := reciprocal_budget 9 hc hz upper
      linarith only [he, cost]
    refine ⟨hc, ?_⟩
    by_contra! low
    have he := fixed 36656 6 (by decide) low hc
    linarith only [he, cost]
  · intro cost
    have hc : S.card ≤ 18 := by
      by_contra! hc
      have hN7 (z : ℕ) (hzs : z ∈ S) : 7927 ≤ z := by
        have bound := kernel_pointwise_budget hzs hz upper
        omega
      have he := reciprocal_budget 19 hc hz upper
      have hlt := cost hN7
      linarith only [he, hlt]
    refine ⟨hc, ?_⟩
    by_contra! low
    have hN7 (z : ℕ) (zs : z ∈ S) : 7927 ≤ z := by
      by_cases eb : z = 137089
      · omega
      · have := least z zs eb
        omega
    have he := fixed 201260 16 (by decide) low hc
    have hlt := cost hN7
    linarith only [he, hlt]

theorem least_prime_limits {S : Finset ℕ} {n : ℕ} (hQ : 67280421310721 ∈ S)
    (hb : 137089 ∈ S ∨ 274177 ∈ S) (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (out : ¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → 1 + 1 / 5848 < ∏ z ∈ S, ((z : ℚ) / (z - 1)))
    (inside : (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → (∀ z ∈ S, 7927 ≤ z) →
      1 + 1 / 11521 < ∏ z ∈ S, ((z : ℚ) / (z - 1))) :
    3 ≤ S.card ∧ S.card ≤ 18 ∧ ∃ p ∈ S, 3151 ≤ p ∧ p ≤ 201259 ∧ p ≠ 137089 ∧
      (∀ z ∈ S, z ≠ 137089 → p ≤ z) ∧
      (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) := by
  let T := S.erase 137089
  have Qmem : 67280421310721 ∈ T := Finset.mem_erase.mpr ⟨by decide, hQ⟩
  have hne : T.Nonempty := ⟨_, Qmem⟩
  let p := T.min' hne
  have pT : p ∈ T := Finset.min'_mem T hne
  obtain ⟨pB, pS⟩ := Finset.mem_erase.mp pT
  have least (z : ℕ) (zs : z ∈ S) (zB : z ≠ 137089) : p ≤ z :=
    Finset.min'_le T z (Finset.mem_erase.mpr ⟨zB, zs⟩)
  obtain ⟨limitsOut, limitsIn⟩ := numerical_limits hQ hb hz upper least
  have whenOut := fun hh ↦ limitsOut (out hh)
  have universal : S.card ≤ 18 ∧ p ≤ 201259 := by
    by_cases hh : 7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n
    · exact limitsIn (inside hh)
    · obtain ⟨c, m⟩ := whenOut hh
      exact ⟨c.trans (by decide), m.trans (by decide)⟩
  obtain ⟨b, bS, val⟩ : ∃ b ∈ S, b = 137089 ∨ b = 274177 := by
    rcases hb with h | h
    · exact ⟨137089, h, Or.inl rfl⟩
    · exact ⟨274177, h, Or.inr rfl⟩
  have pu := universal.2
  have pb : p ≠ b := by rcases val with rfl | rfl <;> omega
  have pq : p ≠ 67280421310721 := by omega
  have bq : b ≠ 67280421310721 := by rcases val with rfl | rfl <;> decide
  have subset : ({p,b,67280421310721} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro pS ⟨bS, hQ⟩
  have three : 3 ≤ S.card := by simpa [pb, pq, bq] using Finset.card_le_card subset
  have point := kernel_pointwise_budget pS hz upper
  exact ⟨three, universal.1, p, pS, by omega, pu, pB, least, whenOut⟩

end PrimeKernelBudget

-- Fixed p when 274177 occurs to positive multiplicity divisible by eight.
def H1 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    3 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) → padicValNat 2 n ≤ A

-- Fixed p when 274177 has odd multiplicity and 137089 has positive multiplicity divisible by eight.
def H2 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    3 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (137089 ^ 8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro h1 h2
  let T := (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089)
  choose B1 HB1 using fun p : ↥T ↦ h1 p.1 p.2
  choose B2 HB2 using fun p : ↥T ↦ h2 p.1 p.2
  refine ⟨max (Finset.univ.sup B1) (Finset.univ.sup B2), ?_⟩
  intro n hn _ S hS hz upper _ h3 h5 h7 h19 residue _ _ h31 small h223 h991 h1783 a48 lower hcard ha hb
  obtain ⟨hQ, cases⟩ := forced_eighth_powers hn hS (fun z zs ↦ (hz z zs).2) upper hcard ha h19 small
  have hQmem : 67280421310721 ∈ S := (hS _).mpr ⟨prime_67280421310721, by decide,
    (pow_dvd_pow 67280421310721 (by decide : 2 ≤ 8)).trans hQ.1⟩
  have hbmem : 137089 ∈ S ∨ 274177 ∈ S := by
    rcases hb with hA | hB
    · exact Or.inr ((hS _).mpr ⟨by norm_num, by decide, hA⟩)
    · exact Or.inl ((hS _).mpr ⟨by norm_num, by decide, hB⟩)
  obtain ⟨out, inside⟩ := PrimeKernelBudget.required_product hn hS hz upper small
    ⟨h5, h19, h223, h991, h1783⟩ (le_trans (by decide : 20 ≤ 48) a48) hcard
  obtain ⟨size3, size, p, pS, pl, pu, pne, least, whenOut⟩ := PrimeKernelBudget.least_prime_limits
    hQmem hbmem (fun z zs ↦ (hz z zs).2) upper out inside
  have pc : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pl, pu⟩, ((hS p).mp pS).1, pne⟩
  let t : ↥T := ⟨p, pc⟩
  have sieve := exponent_sieve hn hS hz upper ha h5 small hb
  rcases cases with evenCase | oddCase
  · have hbnd := HB1 t n hn S hS hz upper residue small ⟨h3,h5,h7,h19,h31,h223,h991,h1783⟩
      lower ha sieve size3 size whenOut pS least hQ evenCase
    exact hbnd.trans ((Finset.le_sup (f := B1) (Finset.mem_univ t)).trans (le_max_left _ _))
  · have hbnd := HB2 t n hn S hS hz upper residue small ⟨h3,h5,h7,h19,h31,h223,h991,h1783⟩
      lower ha sieve size3 size whenOut pS least hQ oddCase
    exact hbnd.trans ((Finset.le_sup (f := B2) (Finset.mem_univ t)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
