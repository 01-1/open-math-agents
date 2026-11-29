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

/-- A prime factor of a seed must be repeated if its successor contains a forbidden odd divisor. -/
lemma seed_mem_pair {n d p r : ℕ} {q : Fin 40422} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : padicValNat 2 n % 32 = 16)
    (hs : ∀ p : ℕ, p ∈ ({65537, q.val} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ho : Odd d) (hd : d ∣ padicValNat 2 n) (hp : p.Prime) (hne : p ≠ 2)
    (hseed : p ∣ 2 ^ (16 * d) + 1) (hc : Nat.Coprime r 2)
    (hsucc : r ∣ 1 + p) (hout : ¬ r ∣ n) : p = 65537 ∨ p = q.val := by
  have hf := hseed.trans ((cyclotomic_dvd_of_odd_dvd hr ho hd).trans
    (two_pow_add_one_dvd hn (by omega)))
  by_contra h
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hf
  have he : n.factorization p = 1 := by
    by_contra hne1
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    exact h (by simpa only [Finset.mem_insert, Finset.mem_singleton] using (hs p).mpr ⟨hp, hne, hsq⟩)
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hf, hn.2.ne'⟩
  have comp := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at comp
  exact hout (hc.dvd_of_dvd_mul_left (hsucc.trans comp))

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
    S = {65537, 5441} → 128 ∣ n.factorization 65537 →
    17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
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
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q
  obtain ⟨A, bound⟩ := h1
  obtain ⟨B, rest⟩ := h2 q
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128
  have hp := hSeq ▸ hS
  have avoid37 : ¬ 37 ∣ n := by
    intro hd
    have := hgap 37 (by decide) hd (by decide)
    norm_num at this
  have no31 : ¬ 31 ∣ padicValNat 2 n := by
    intro hd
    have force := seed_mem_pair hn h32 hp (by decide : Odd 31) hd
      (by norm_num1 : Nat.Prime 251969) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 37 2) (by decide) avoid37
    rcases force with bad | eq
    · exact (by decide : 251969 ≠ 65537) bad
    · exact (by decide : ¬ 251969 < 40422) (eq.symm ▸ q.isLt)
  have avoid59 : ¬ 59 ∣ n := by
    intro hd
    have := hgap 59 (by decide) hd (by decide)
    norm_num at this
  have no47 : ¬ 47 ∣ padicValNat 2 n := by
    intro hd
    have force := seed_mem_pair hn h32 hp (by decide : Odd 47) hd
      (by norm_num1 : Nat.Prime 4087873) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 59 2) (by decide) avoid59
    rcases force with bad | eq
    · exact (by decide : 4087873 ≠ 65537) bad
    · exact (by decide : ¬ 4087873 < 40422) (eq.symm ▸ q.isLt)
  have avoid17 : ¬ 17 ∣ n := by
    intro hd
    have := hgap 17 (by decide) hd (by decide)
    norm_num at this
  have no67 : ¬ 67 ∣ padicValNat 2 n := by
    intro hd
    have force := seed_mem_pair hn h32 hp (by decide : Odd 67) hd
      (by norm_num1 : Nat.Prime 107201) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 17 2) (by decide) avoid17
    rcases force with bad | eq
    · exact (by decide : 107201 ≠ 65537) bad
    · exact (by decide : ¬ 107201 < 40422) (eq.symm ▸ q.isLt)
  have avoid907 : ¬ 907 ∣ n := by
    intro hd
    have := hgap 907 (by decide) hd (by decide)
    norm_num at this
  by_cases d : 17 ∣ padicValNat 2 n
  · have he : q.val = 5441 := by
      have force := seed_mem_pair hn h32 hp (by decide : Odd 17) d
        (by norm_num1 : Nat.Prime 5441) (by decide) (by decide +kernel)
        (by decide : Nat.Coprime 907 2) (by decide) avoid907
      exact (force.resolve_left (by decide)).symm
    exact (bound n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 (he ▸ hSeq) h128 d no31 no47 no67).trans (le_max_left _ _)
  · exact (rest n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128 d no31 no47 no67).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
