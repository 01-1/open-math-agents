import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @lettucrisp
-- Seed and odd-exponent divisibility lemmas adapted from reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H1.R2.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
lemma two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

/-- If `a % 32 = 16` and an odd `d` divides `a`, then `2 ^ (16 * d) + 1` divides `2 ^ a + 1`. -/
lemma cyclotomic_dvd_of_odd_dvd {a d : ℕ} (hres : a % 32 = 16) (hd_odd : Odd d) (hd : d ∣ a) :
    2 ^ (16 * d) + 1 ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := ⟨a / 16, by omega⟩
  have hcop2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr he))
  have hcop16 : Nat.Coprime 16 d := by
    simpa only [show (16 : ℕ) = 2 ^ 4 by decide] using hcop2.pow_left 4
  obtain ⟨m, hm⟩ := hcop16.mul_dvd_of_dvd_of_dvd h16 hd
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hE | hO
    · obtain ⟨l, hl⟩ := even_iff_two_dvd.mp hE
      have h32 : 32 ∣ a := ⟨d * l, by rw [hm, hl]; ring⟩
      have hmod := Nat.mod_eq_zero_of_dvd h32
      omega
    · exact hO
  have hEq : (2 ^ (16 * d)) ^ m = 2 ^ a := by
    rw [← pow_mul, ← hm]
  have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 hm_odd
  rw [hEq, one_pow] at hs
  exact hs

/- A factor 67 in the odd part of the valuation forces the forbidden prime 17. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma exclude67 {n : ℕ} {q : Fin 40422} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : padicValNat 2 n % 32 = 16)
    (hs : ∀ p : ℕ, p ∈ ({65537, q.val} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h17 : ¬ 17 ∣ n) : ¬ 67 ∣ padicValNat 2 n := by
  intro hd
  have hf : 107201 ∣ n :=
    (by decide +kernel : 107201 ∣ 2 ^ (16 * 67) + 1).trans
      ((cyclotomic_dvd_of_odd_dvd hr (by decide) hd).trans (two_pow_add_one_dvd hn (by omega)))
  have hp : Nat.Prime 107201 := by norm_num1
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hf
  have he : n.factorization 107201 = 1 := by
    by_contra h
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization 107201 by omega)
    have hm := (hs 107201).mpr ⟨hp, by decide, hsq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have := q.isLt
    omega
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hf, hn.2.ne'⟩
  have hc := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at hc
  exact h17 ((by decide : Nat.Coprime 17 2).dvd_of_dvd_mul_left
    ((by decide : 17 ∣ 1 + 107201).trans hc))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma force5953 {n : ℕ} {q : Fin 40422} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : padicValNat 2 n % 32 = 16)
    (hs : ∀ p : ℕ, p ∈ ({65537, q.val} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h13 : ¬ 13 ∣ n) : 31 ∣ padicValNat 2 n → q.val = 5953 := by
  intro hd
  by_contra hq
  have hf : 5953 ∣ n :=
    (by decide +kernel : 5953 ∣ 2 ^ (16 * 31) + 1).trans
      ((cyclotomic_dvd_of_odd_dvd hr (by decide) hd).trans (two_pow_add_one_dvd hn (by omega)))
  have hp : Nat.Prime 5953 := by norm_num1
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hf
  have he : n.factorization 5953 = 1 := by
    by_contra h
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization 5953 by omega)
    have hm := (hs 5953).mpr ⟨hp, by decide, hsq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have := q.isLt
    omega
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hf, hn.2.ne'⟩
  have hc := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at hc
  exact h13 ((by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left
    ((by decide : 13 ∣ 1 + 5953).trans hc))


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    S = {65537, 5953} → 128 ∣ n.factorization 65537 →
    31 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 31 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q
  obtain ⟨A, bound⟩ := h1
  obtain ⟨B, rest⟩ := h2 q
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128
  have hp := hSeq ▸ hS
  have avoid17 : ¬ 17 ∣ n := by
    intro hd
    have := hgap 17 (by decide) hd (by decide)
    norm_num at this
  have avoid13 : ¬ 13 ∣ n := by
    intro hd
    have := hgap 13 (by decide) hd (by decide)
    norm_num at this
  have no67 := exclude67 hn h32 hp avoid17
  by_cases d : 31 ∣ padicValNat 2 n
  · have he := force5953 hn h32 hp avoid13 d
    exact (bound n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 (he ▸ hSeq) h128 d no67).trans (le_max_left _ _)
  · exact (rest n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128 d no67).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
