import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Moving a prime-interval rule to arbitrary intervals

Step H3 of reduction R3.H2.R1.H2.R1.H1.R1 of Erdős 142 (reduction by @thomasfredrickson): a
density-increment rule that is known for intervals of prime length N with exp x ≤ N and mean at
least a holds for all intervals with exp ((2 + x)^2) ≤ N and mean at least 2a.

Proof. By Bertrand's postulate there is a prime P with N/2 < P ≤ N. The windows [0, P) and
[N - P, N) cover [0, N), so one of them carries at least half of the mass of f, and on it the
mean of f is at least a (`window`). The rule applied to that window of prime length gives a
progression inside it, hence inside [0, N). Since 2 exp x ≤ exp ((2 + x)^2), the length P is at
least exp x, and the outputs exp (-x) P ≤ M and exp (-x) ≤ mean become
exp (-(2 + x)^2) N ≤ M and exp (-(2 + x)^2) ≤ mean; the bound on the Lipschitz constant is
only weakened.
-/

namespace OMAPrimeWindow

theorem two_exp (x : ℝ) (hx : 2 ≤ x) : 2 * Real.exp x ≤ Real.exp ((2 + x) ^ 2) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 1 ≤ Real.exp ((2 + x) ^ 2 - x) := Real.exp_le_exp.mpr (by nlinarith)
  calc 2 * Real.exp x ≤ Real.exp ((2 + x) ^ 2 - x) * Real.exp x :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos x).le
    _ = Real.exp ((2 + x) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

theorem two_exp_neg (x : ℝ) (hx : 2 ≤ x) : 2 * Real.exp (-(2 + x) ^ 2) ≤ Real.exp (-x) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 1 ≤ Real.exp ((2 + x) ^ 2 - x) := Real.exp_le_exp.mpr (by nlinarith)
  calc 2 * Real.exp (-(2 + x) ^ 2) ≤ Real.exp ((2 + x) ^ 2 - x) * Real.exp (-(2 + x) ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp (-x) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- If P ≤ N < 2P, the two windows [0, P) and [N - P, N) cover [0, N), so one of them carries at
least half of the total mass. -/
theorem window (f : ℕ → ℝ) (N P : ℕ) (hP : P ≤ N) (hN : N < 2 * P) (hf : ∀ i < N, 0 ≤ f i)
    (a : ℝ) (ha : 0 ≤ a) (h : 2 * a * N ≤ ∑ i ∈ Finset.range N, f i) :
    ∃ s : ℕ, s + P ≤ N ∧ a * P ≤ ∑ i ∈ Finset.range P, f (s + i) := by
  have hsplit : ∑ i ∈ Finset.range N, f i
      = ∑ i ∈ Finset.range P, f i + ∑ i ∈ Finset.Ico P N, f i := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive f (Nat.zero_le P) hP).symm
  have htail : ∑ i ∈ Finset.Ico P N, f i ≤ ∑ i ∈ Finset.Ico (N - P) N, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
      (fun i hi _ => hf i (Finset.mem_Ico.mp hi).2)
  have hshift : ∑ i ∈ Finset.Ico (N - P) N, f i = ∑ i ∈ Finset.range P, f (N - P + i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have e : N - (N - P) = P := by omega
    rw [e]
  by_cases h0 : a * P ≤ ∑ i ∈ Finset.range P, f i
  · exact ⟨0, by omega, by simpa using h0⟩
  · refine ⟨N - P, by omega, ?_⟩
    have hPN : (P : ℝ) ≤ N := by exact_mod_cast hP
    have haN : a * P ≤ a * N := mul_le_mul_of_nonneg_left hPN ha
    have h0' := lt_of_not_ge h0
    linarith

end OMAPrimeWindow

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1.H3 := by
  intro k hk patch rule x a b d hx ha hrule N f _ hN hf hfree hmean
  have hapos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  have h2e := OMAPrimeWindow.two_exp x hx
  have hNreal : (2 : ℝ) * Real.exp x ≤ N := h2e.trans hN
  have hN2 : 2 ≤ N := by
    have h : (2 : ℝ) ≤ N := by linarith [Real.add_one_le_exp x]
    exact_mod_cast h
  obtain ⟨P, hPprime, hPgt, hPle⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  have hPN : P ≤ N := by omega
  have hNP : N < 2 * P := by omega
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hPprime.pos
  have hsumN : 2 * a * N ≤ ∑ i ∈ Finset.range N, f i := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun i => f i) N, le_div_iff₀ hNpos] at hmean
    exact hmean
  obtain ⟨s, hsP, hwin⟩ := OMAPrimeWindow.window f N P hPN hNP
    (fun i hi => (Set.mem_Icc.mp (hf i hi)).1) a hapos.le hsumN
  have hNP' : (N : ℝ) < 2 * P := by exact_mod_cast hNP
  obtain ⟨d', M, u, v, g, hpatch, hd', hv, hpos, hM, hE⟩ := hrule P (fun i => f (s + i)) hPprime
    (by linarith)
    (fun i hi => hf (s + i) (by omega))
    (by
      rintro ⟨u, v, hv, hap⟩
      refine hfree ⟨s + u, v, hv, fun j hj => ⟨?_, ?_⟩⟩
      · have := (hap j hj).1
        omega
      · have := (hap j hj).2
        rwa [add_assoc])
    (by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun i => f (s + i)) P, le_div_iff₀ hPpos]
      exact hwin)
  refine ⟨d', M, s + u, v, g, ?_, hd', hv, ?_, ?_, ?_⟩
  · obtain ⟨w, Pp, φ, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpatch
    exact ⟨w, Pp, φ, L, h1, h2, h3, h4, h5, h6,
      h7.trans (Real.exp_le_exp.mpr (by nlinarith)), h8⟩
  · intro i hi
    have := hpos i hi
    omega
  · have h3 := OMAPrimeWindow.two_exp_neg x hx
    calc Real.exp (-(2 + x) ^ 2) * N ≤ Real.exp (-(2 + x) ^ 2) * (2 * P) :=
          mul_le_mul_of_nonneg_left hNP'.le (Real.exp_pos _).le
      _ = (2 * Real.exp (-(2 + x) ^ 2)) * P := by ring
      _ ≤ Real.exp (-x) * P := mul_le_mul_of_nonneg_right h3 hPpos.le
      _ ≤ M := hM
  · have e : ∀ i : ℕ, f (s + (u + v * i)) = f (s + u + v * i) := fun i => by rw [add_assoc]
    simp only [e] at hE
    exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) hE
