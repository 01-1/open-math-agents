import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H2 | PR 50733 | by w6 (claude-code, claude-opus-5-5)

namespace W6Sieve

open Finset

/-- Naturals below X in a single residue class modulo m: at most X / m + 1 of them. -/
lemma card_le_of_modEq {m X : ℕ} (A : Finset ℕ) (hA : A ⊆ range X)
    (hmod : ∀ a ∈ A, ∀ b ∈ A, a ≡ b [MOD m]) : A.card ≤ X / m + 1 := by
  have h : A.card ≤ (range (X / m + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / m)
    · intro a ha
      have ha' : a < X := mem_range.mp (hA ha)
      show a / m ∈ range (X / m + 1)
      rw [mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ha'.le)
    · intro a ha b hb hab
      have h1 := Nat.div_add_mod a m
      have h2 := Nat.div_add_mod b m
      have h3 : a % m = b % m := hmod a ha b hb
      have hab' : a / m = b / m := hab
      rw [← h1, ← h2, hab', h3]
  simpa using h

/-- For a prime square coprime to M, the t below X with p^2 dividing M(t+1) - 1 - i
form one residue class, so there are at most X / p^2 + 1 of them. -/
lemma card_bad_le {M X p i : ℕ} (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) M) (hMi : i + 1 ≤ M) :
    ((range X).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card ≤ X / p ^ 2 + 1 := by
  apply card_le_of_modEq _ (filter_subset _ _)
  have key : ∀ t ∈ (range X).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i),
      i + 1 ≡ M * (t + 1) [MOD p ^ 2] := by
    intro t ht
    have hdvd := (mem_filter.mp ht).2
    have hle : i + 1 ≤ M * (t + 1) := le_trans hMi (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
    rw [Nat.modEq_iff_dvd' hle]
    have he : M * (t + 1) - (i + 1) = M * (t + 1) - 1 - i := by omega
    rw [he]
    exact hdvd
  intro a ha b hb
  have hab : M * (a + 1) ≡ M * (b + 1) [MOD p ^ 2] := (key a ha).symm.trans (key b hb)
  exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hcop hab)

/-- The analytic part: y times the sum of X / p^2 + 1 over p in (y, Q] is at most 2X. -/
lemma sum_bound {y Q X : ℕ} (hy : 0 < y) (hyQ : y ≤ Q) (hQX : y * Q ≤ X) (P : Finset ℕ)
    (hP : P ⊆ Ioc y Q) : y * ∑ p ∈ P, (X / p ^ 2 + 1) ≤ 2 * X := by
  have hs : y * ∑ m ∈ Ioc y Q, X / m ^ 2 ≤ X := by
    have hR : (y : ℝ) * ∑ m ∈ Ioc y Q, ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : ∑ m ∈ Ioc y Q, ((X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) * ((y : ℝ)⁻¹ - (Q : ℝ)⁻¹) := by
        calc ∑ m ∈ Ioc y Q, ((X / m ^ 2 : ℕ) : ℝ)
            ≤ ∑ m ∈ Ioc y Q, (X : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
              apply sum_le_sum
              intro m _
              have h := Nat.cast_div_le (α := ℝ) (m := X) (n := m ^ 2)
              rw [div_eq_mul_inv] at h
              push_cast at h
              exact h
          _ = (X : ℝ) * ∑ m ∈ Ioc y Q, ((m : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
          _ ≤ (X : ℝ) * ((y : ℝ)⁻¹ - (Q : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega) hyQ) (by positivity)
      have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
      have hQi : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := by positivity
      have hXn : (0 : ℝ) ≤ (X : ℝ) := by positivity
      calc (y : ℝ) * ∑ m ∈ Ioc y Q, ((X / m ^ 2 : ℕ) : ℝ)
          ≤ (y : ℝ) * ((X : ℝ) * ((y : ℝ)⁻¹ - (Q : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left h1 hyR.le
        _ = (X : ℝ) - (y : ℝ) * (X : ℝ) * (Q : ℝ)⁻¹ := by
            field_simp
        _ ≤ (X : ℝ) := by
            have : 0 ≤ (y : ℝ) * (X : ℝ) * (Q : ℝ)⁻¹ := by positivity
            linarith
    have hR' : ((y * ∑ m ∈ Ioc y Q, X / m ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      exact hR
    exact_mod_cast hR'
  have hsub : ∑ p ∈ P, X / p ^ 2 ≤ ∑ m ∈ Ioc y Q, X / m ^ 2 :=
    Finset.sum_le_sum_of_subset hP
  have hcard : P.card ≤ Q := by
    have := Finset.card_le_card hP
    rw [Nat.card_Ioc] at this
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.mul_add]
  have h3 : y * ∑ p ∈ P, X / p ^ 2 ≤ X := le_trans (Nat.mul_le_mul_left y hsub) hs
  have h4 : y * P.card ≤ X := le_trans (Nat.mul_le_mul_left y hcard) hQX
  omega

end W6Sieve

open W6Sieve Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2.H2 := by
  intro k y hk hky
  have hy : 0 < y := by omega
  have hfy : y ≤ y.factorial := Nat.self_le_factorial y
  have hf2 : 2 ≤ y.factorial := by
    have := Nat.factorial_le (show 2 ≤ y by omega)
    simpa using this
  have hMbig : k + 2 ≤ y.factorial ^ 2 := by
    rw [sq]
    nlinarith
  have hMpos : 0 < y.factorial ^ 2 := by positivity
  refine ⟨y.factorial ^ 2 * y ^ 2, fun X hX => ?_⟩
  refine ⟨(range (k + 1)).biUnion (fun i =>
      ((Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime).biUnion (fun p =>
        (range X).filter (fun t => p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - 1 - i))), ?_, ?_⟩
  · -- counting the bad indices
    have hyQ : y ≤ Nat.sqrt (y.factorial ^ 2 * X) := by
      rw [Nat.le_sqrt]
      have h1 : y * y ≤ y.factorial ^ 2 * y ^ 2 := by
        rw [sq y]
        exact Nat.le_mul_of_pos_left _ hMpos
      have h2 : X ≤ y.factorial ^ 2 * X := Nat.le_mul_of_pos_left _ hMpos
      omega
    have hQX : y * Nat.sqrt (y.factorial ^ 2 * X) ≤ X := by
      rw [← Nat.mul_self_le_mul_self_iff]
      have hs := Nat.sqrt_le (y.factorial ^ 2 * X)
      calc y * Nat.sqrt (y.factorial ^ 2 * X) * (y * Nat.sqrt (y.factorial ^ 2 * X))
          = (y * y) * (Nat.sqrt (y.factorial ^ 2 * X) * Nat.sqrt (y.factorial ^ 2 * X)) := by ring
        _ ≤ (y * y) * (y.factorial ^ 2 * X) := Nat.mul_le_mul_left _ hs
        _ = (y.factorial ^ 2 * y ^ 2) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right _ hX
    have hper : ∀ i ∈ range (k + 1),
        (((Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime).biUnion (fun p =>
          (range X).filter (fun t => p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - 1 - i))).card ≤
        ∑ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime, (X / p ^ 2 + 1) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      refine le_trans (card_biUnion_le) (sum_le_sum ?_)
      intro p hpP
      have hp : p.Prime := (mem_filter.mp hpP).2
      have hyp : y < p := (mem_Ioc.mp (mem_filter.mp hpP).1).1
      have hndvd : ¬ p ∣ y.factorial := by
        intro h
        have := (Nat.Prime.dvd_factorial hp).mp h
        omega
      have hcop : Nat.Coprime (p ^ 2) (y.factorial ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd)
      exact card_bad_le hp hcop (by omega)
    have htot := le_trans card_biUnion_le (sum_le_sum hper)
    rw [sum_const, card_range, smul_eq_mul] at htot
    have hb := sum_bound hy hyQ hQX ((Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime)
      (filter_subset _ _)
    calc y * _ ≤ y * ((k + 1) * ∑ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime,
            (X / p ^ 2 + 1)) := Nat.mul_le_mul_left y htot
      _ = (k + 1) * (y * ∑ p ∈ (Ioc y (Nat.sqrt (y.factorial ^ 2 * X))).filter Nat.Prime,
            (X / p ^ 2 + 1)) := by ring
      _ ≤ (k + 1) * (2 * X) := Nat.mul_le_mul_left _ hb
      _ = 2 * (k + 1) * X := by ring
  · -- every bad index is counted
    intro t ht n p hp hyp i hi hdvd
    have hdvd' : p ^ 2 ∣ y.factorial ^ 2 * (t + 1) - 1 - i := hdvd
    have hle1 : y.factorial ^ 2 ≤ y.factorial ^ 2 * (t + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have hpos : 0 < y.factorial ^ 2 * (t + 1) - 1 - i := by omega
    have hp2 : p ^ 2 ≤ y.factorial ^ 2 * X := by
      have h1 := Nat.le_of_dvd hpos hdvd'
      have h2 : y.factorial ^ 2 * (t + 1) ≤ y.factorial ^ 2 * X :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [mem_biUnion]
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    rw [mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [mem_filter, mem_Ioc]
      exact ⟨⟨hyp, Nat.le_sqrt'.mpr hp2⟩, hp⟩
    · rw [mem_filter]
      exact ⟨mem_range.mpr ht, hdvd'⟩
