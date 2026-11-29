import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2
-- Credit: @thematthewdunlop-cpu

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.Erdos1052H2H2R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

-- An odd divisor of a/64 supplies each prime q dividing 2^(64*d)+1.
-- When q = 2 mod 3 it must repeat: otherwise q and 5 both supply the simple prime 3.
lemma forced_mem {n d q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (hd : d ∣ padicValNat 2 n) (hodd : d % 2 = 1) (hp : q.Prime) (hq2 : q ≠ 2)
    (hq5 : q ≠ 5) (h3q : 3 ∣ q + 1) (hw : q ∣ 2 ^ (64*d) + 1) : q ∈ S := by
  by_contra hnot
  have hm := mod_mul_two_pow (k := 64) (d := d) ⟨6, by decide⟩ ha hodd hd
  have hpow := lift_odd_dvd hm hw
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS h2
  obtain ⟨_, supply, uniqueSupplier, _, _, _, _, _⟩ := facts hP hK E
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by norm_num, by decide, h5, fun h => by
    have := hfloor 5 h
    omega⟩
  have mq := supply q hp hq2 hnot hpow
  have heq := uniqueSupplier 3 (by norm_num) (by decide)
    (fun h => by have := hfloor 3 h; omega) q mq 5 m5 h3q (by decide)
  exact hq5 heq

-- Three forced factors already exceed the admitted product if the cardinality reaches 97.
lemma cap_card {S : Finset ℕ}
    (hfloor : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hp : 75521 ∈ S) (hq : 438017 ∈ S) (hr : 274177 ∈ S ∨ 137089 ∈ S) : S.card ≤ 96 := by
  by_contra h
  have hk : (97 : ℚ) ≤ S.card := by exact_mod_cast (show 97 ≤ S.card by omega)
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)
  have den (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hh : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hfloor z hz).2
    linarith
  have one_le (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    change 1 ≤ ((z : ℚ) + 1) / _
    rw [le_div_iff₀ (den z hz)]
    linarith
  have lower (z B : ℕ) (hz : z ∈ S) (hb : z ≤ B) : 1 + 100 / (B : ℚ) ≤ f z := by
    have hb' : (z : ℚ) ≤ B := by exact_mod_cast hb
    have hh : (100 : ℚ) / B ≤ ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - S.card) :=
      div_le_div₀ (by positivity) (by linarith) (den z hz) (by linarith)
    calc
      _ ≤ 1 + ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - S.card) := by linarith
      _ = f z := by
        dsimp [f]
        field_simp [(den z hz).ne']
        <;> ring
  obtain ⟨r, hrS, hrB, hrp, hrq⟩ : ∃ r ∈ S, r ≤ 274177 ∧ r ≠ 75521 ∧ r ≠ 438017 := by
    rcases hr with hx | hx
    · exact ⟨274177, hx, by decide, by decide, by decide⟩
    · exact ⟨137089, hx, by decide, by decide, by decide⟩
  have hsub : ({75521,438017,r} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hu := Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
    (fun z hz => (show 0 ≤ f z from le_trans zero_le_one (one_le z (hsub hz))))
    (fun z hz _ => one_le z hz)
  have hpnon : (75521 : ℕ) ∉ ({438017,r} : Finset ℕ) := by simp [Ne.symm hrp]
  have hqnon : (438017 : ℕ) ∉ ({r} : Finset ℕ) := by simp [Ne.symm hrq]
  rw [Finset.prod_insert hpnon, Finset.prod_insert hqnon, Finset.prod_singleton] at hu
  have hl : (1 + 100 / (75521 : ℚ)) * ((1 + 100 / (438017 : ℚ)) * (1 + 100 / (274177 : ℚ))) ≤
      f 75521 * (f 438017 * f r) := by
    exact mul_le_mul (lower _ _ hp le_rfl)
      (mul_le_mul (lower _ _ hq le_rfl) (lower _ _ hrS hrB) (by positivity)
        (le_trans zero_le_one (one_le _ hq))) (by positivity) (le_trans zero_le_one (one_le _ hp))
  have hbad := hl.trans (hu.trans hprod)
  norm_num at hbad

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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ d ∈ ({23, 31, 55} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    59 ∣ padicValNat 2 n → 75521 ∈ S → 438017 ∈ S → S.card ≤ 96 →
    32 ∣ n.factorization 75521 → 16 ∣ n.factorization 438017 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ d ∈ ({23, 31, 55} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 59 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A, h1⟩ ⟨B, h2⟩
  refine ⟨max A B, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq ha hD hMb hOr hCard h8e hE32 hE128
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have small : ∀ d ∈ ({23,31,55} : Finset ℕ), ¬ d ∣ padicValNat 2 n := by
    intro d hd hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · have hm := forced_mem hn hS h25000 h2n h5 ha hdvd (by decide) (by norm_num : Nat.Prime 11777) (by decide)
        (by decide) (by decide) (dvd_pow_add_one_bits (p := 11777) (b := 2) (a := 1472) (by decide) [true, false, true, true, true, false, false, false, false, false, false] (by decide) (by decide))
      have := h25000 _ hm
      omega
    · have hm := forced_mem hn hS h25000 h2n h5 ha hdvd (by decide) (by norm_num : Nat.Prime 7937) (by decide)
        (by decide) (by decide) (dvd_pow_add_one_bits (p := 7937) (b := 2) (a := 1984) (by decide) [true, true, true, true, true, false, false, false, false, false, false] (by decide) (by decide))
      have := h25000 _ hm
      omega
    · have hm := forced_mem hn hS h25000 h2n h5 ha hdvd (by decide) (by norm_num : Nat.Prime 14081) (by decide)
        (by decide) (by decide) (dvd_pow_add_one_bits (p := 14081) (b := 2) (a := 3520) (by decide) [true, true, false, true, true, true, false, false, false, false, false, false] (by decide) (by decide))
      have := h25000 _ hm
      omega
  by_cases h59 : 59 ∣ padicValNat 2 n
  · have mem75521 := forced_mem hn hS h25000 h2n h5 ha h59 (by decide) (by norm_num : Nat.Prime 75521) (by decide)
        (by decide) (by decide) (dvd_pow_add_one_bits (p := 75521) (b := 2) (a := 3776) (by decide) [true, true, true, false, true, true, false, false, false, false, false, false] (by decide) (by decide))
    have mem438017 := forced_mem hn hS h25000 h2n h5 ha h59 (by decide) (by norm_num : Nat.Prime 438017) (by decide)
        (by decide) (by decide) (dvd_pow_add_one_bits (p := 438017) (b := 2) (a := 3776) (by decide) [true, true, true, false, true, true, false, false, false, false, false, false] (by decide) (by decide))
    have hcap := cap_card hFloor hProd mem75521 mem438017 hOr
    have hpar := (hEnlarge S (Finset.Subset.rfl) (fun z hz => ⟨((hS z).mp hz).1, hFloor z hz⟩) hProd).2
    have dvd75521 : 75521 ∣ n := (dvd_pow_self 75521 (by decide)).trans ((hS _).mp mem75521).2.2
    have val75521 : 32 ∣ n.factorization 75521 := by
      obtain ⟨t, ht⟩ := hpar _ mem75521 (by decide)
      have ex2 := not_mod_of_witness (d := 2) hn ((hS _).mp mem75521).1 dvd75521
        (by norm_num : Nat.Prime 173) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 173) (b := 75521) (a := 2) (by decide) [true, false] (by decide) (by decide))
      have ex4 := not_mod_of_witness (d := 4) hn ((hS _).mp mem75521).1 dvd75521
        (by norm_num : Nat.Prime 1193) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 1193) (b := 75521) (a := 4) (by decide) [true, false, false] (by decide) (by decide))
      have ex8 := not_mod_of_witness (d := 8) hn ((hS _).mp mem75521).1 dvd75521
        (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 17) (b := 75521) (a := 8) (by decide) [true, false, false, false] (by decide) (by decide))
      have ex16 := not_mod_of_witness (d := 16) hn ((hS _).mp mem75521).1 dvd75521
        (by norm_num : Nat.Prime 97) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 97) (b := 75521) (a := 16) (by decide) [true, false, false, false, false] (by decide) (by decide))
      omega
    have dvd438017 : 438017 ∣ n := (dvd_pow_self 438017 (by decide)).trans ((hS _).mp mem438017).2.2
    have val438017 : 16 ∣ n.factorization 438017 := by
      obtain ⟨t, ht⟩ := hpar _ mem438017 (by decide)
      have ex2 := not_mod_of_witness (d := 2) hn ((hS _).mp mem438017).1 dvd438017
        (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 13) (b := 438017) (a := 2) (by decide) [true, false] (by decide) (by decide))
      have ex4 := not_mod_of_witness (d := 4) hn ((hS _).mp mem438017).1 dvd438017
        (by norm_num : Nat.Prime 41) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 41) (b := 438017) (a := 4) (by decide) [true, false, false] (by decide) (by decide))
      have ex8 := not_mod_of_witness (d := 8) hn ((hS _).mp mem438017).1 dvd438017
        (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) hSmall (dvd_pow_add_one_bits (p := 17) (b := 438017) (a := 8) (by decide) [true, false, false, false] (by decide) (by decide))
      omega
    exact (h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq ha hD hMb hOr hCard h8e hE32 hE128 small h59 mem75521 mem438017 hcap val75521 val438017).trans (le_max_left _ _)
  · exact (h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq ha hD hMb hOr hCard h8e hE32 hE128 small h59).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2
