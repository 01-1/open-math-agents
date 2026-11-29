import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! The intermediate-density estimate follows from Behrend’s bound and
scott-cmd11’s averaging lemma for the four short triple counts. -/

open Erdos142 Finset

open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1

private lemma roth_le_extremal (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  have hinterval : Icc 1 N = Ico 1 (N + 1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  have hcount : addRothNumber (Icc 1 N) = rothNumberNat N := by
    rw [hinterval, addRothNumber_Ico, Nat.add_sub_cancel]
  obtain ⟨S, hS, hsize, hfree⟩ := addRothNumber_spec (Icc 1 N)
  rw [hcount] at hsize
  rw [← hsize]
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a, d, hd, h⟩
  have ha : a ∈ (S : Set ℕ) := by simpa using h 0 (by decide)
  have hb : a + d ∈ (S : Set ℕ) := by simpa using h 1 (by decide)
  have hc : a + 2 * d ∈ (S : Set ℕ) := h 2 (by decide)
  have he := threeAPFree_iff_eq_right.mp hfree ha hb hc (by omega)
  omega

private lemma sqrt_le_dyadic {m n : ℕ} (hn : 1 ≤ n) (hcross : 2 ^ m * r 3 n = n) :
    Real.sqrt (n : ℝ) ≤ Real.exp 32 * ((n : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP : (0 : ℝ) < n := by positivity
  have hc : (2 : ℝ) ^ m * (r 3 n : ℝ) = n := by exact_mod_cast hcross
  have hr : (r 3 n : ℝ) = (n : ℝ) * (1 / (2 : ℝ) ^ m) := by
    field_simp
    nlinarith only [hc]
  let u := Real.sqrt (Real.log (n : ℝ))
  have hB : (n : ℝ) * Real.exp (-4 * u) ≤ (r 3 n : ℝ) :=
    (Behrend.roth_lower_bound (N := n)).trans (by exact_mod_cast roth_le_extremal n)
  have hρ : Real.exp (-4 * u) ≤ 1 / (2 : ℝ) ^ m :=
    le_of_mul_le_mul_left (by simpa only [hr] using hB) hnP
  have hu : u ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (Real.log_nonneg hnR)
  have halg : Real.log (n : ℝ) / 2 ≤ 32 + Real.log (n : ℝ) + (-4 * u + -4 * u) := by
    nlinarith only [hu, sq_nonneg (u - 8)]
  have he : Real.exp (Real.log (n : ℝ) / 2) =
      Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnP]
    congr 1
    ring
  calc
    Real.sqrt (n : ℝ) = Real.exp (Real.log (n : ℝ) / 2) := he.symm
    _ ≤ Real.exp (32 + Real.log (n : ℝ) + (-4 * u + -4 * u)) :=
      Real.exp_le_exp.mpr halg
    _ = Real.exp 32 * ((n : ℝ) * Real.exp (-4 * u) ^ 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hnP, Real.exp_add]
      ring
    _ ≤ Real.exp 32 * ((n : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2) := by gcongr

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.H2 := by
  refine ⟨1, 8000001 * Real.exp 32, by norm_num, ?_, ?_⟩
  · have he : (1 : ℝ) ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
    linarith
  intro m n hn hcross _ A hA _ hdensity _
  let Q := n / 1000000
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hN : n ≤ 2000000 * Q := by dsimp [Q]; omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNR : (n : ℝ) ≤ 2000000 * (Q : ℝ) := by exact_mod_cast hN
  have hAcard : A.card ≤ n := by simpa using card_le_card hA
  have hcard : (A.card : ℝ) ≤ n := by exact_mod_cast hAcard
  have hden : 4 * (A.card : ℝ) ^ 3 < (n : ℝ) ^ 2 := by exact_mod_cast hdensity
  let t := Real.sqrt (n : ℝ)
  have ht : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt hnR
  have ht2 : t ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have ha4 : (A.card : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by
    calc
      (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 3 * (A.card : ℝ) := by ring
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := by
        have ha3 : (A.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by
          linarith only [hden, show 0 ≤ (A.card : ℝ) ^ 3 by positivity]
        gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have hat : (A.card : ℝ) ^ 2 ≤ (n : ℝ) * t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 3 := ha4
      _ = ((n : ℝ) * t) ^ 2 := by rw [mul_pow, ht2]; ring
  let T (i : ℕ) := (A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card
  have hsum : ∑ i ∈ Icc 1 4, (T i) ^ 2 ≤ 4 * A.card ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ Icc (1 : ℕ) 4, A.card ^ 2 := by
        apply sum_le_sum
        intro i _
        exact Nat.pow_le_pow_left (card_filter_le _ _) 2
      _ = _ := by simp
  have hcast : ((∑ i ∈ Icc 1 4, (T i) ^ 2 : ℕ) : ℝ) ≤ 4 * (A.card : ℝ) ^ 2 := by
    exact_mod_cast hsum
  apply averaging_closure (m := m) (n := n) (Q := Q) (δ := 1)
    (D := 8000001 * Real.exp 32) hQ A
  change ((Q + ∑ i ∈ Icc 1 4, (T i) ^ 2 : ℕ) : ℝ) ≤ _
  rw [show (1 : ℝ) + 1 = (2 : ℝ) by norm_num, Real.rpow_ofNat]
  have hnt : (n : ℝ) * t ≤ 2000000 * (Q : ℝ) * t :=
    mul_le_mul_of_nonneg_right hNR (by positivity)
  have hQt : (Q : ℝ) ≤ (Q : ℝ) * t := by
    simpa using mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ Q)
  have htB := sqrt_le_dyadic (show 1 ≤ n by omega) hcross
  calc
    _ ≤ (Q : ℝ) + 4 * (A.card : ℝ) ^ 2 := by
      rw [Nat.cast_add]
      exact add_le_add (le_refl (Q : ℝ)) hcast
    _ ≤ 8000001 * (Q : ℝ) * t := by linarith only [hat, hnt, hQt]
    _ ≤ 8000001 * (Q : ℝ) * (Real.exp 32 * ((n : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2)) :=
      mul_le_mul_of_nonneg_left htB (by positivity)
    _ = _ := by ring
