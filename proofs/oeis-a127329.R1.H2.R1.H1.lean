import OMAReductions.R_oeis_a127329_R1_H2_R1
import Mathlib

/-! A small set of prime summands covers all 4,000 values of q = 6k + 5. -/

namespace SymmetricPrimes

private def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private def passes (n : ℕ) : Bool :=
  decide (2 ≤ n) && trialPrimes.all fun p => decide (n = p ∨ n % p ≠ 0)

private theorem passes_prime {n : ℕ} (hn : n < 48000) (h : passes n = true) : n.Prime := by
  have hs := Bool.and_eq_true_iff.mp h
  have h2 : 2 ≤ n := of_decide_eq_true hs.1
  by_contra hnp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hb : n.minFac < 220 := by
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    by_contra! hge
    have hl : 220 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have htable : ∀ p : Fin 220, p.val.Prime → p.val ∈ trialPrimes := by decide +kernel
  have ht := List.all_eq_true.mp hs.2 n.minFac (htable ⟨n.minFac, hb⟩ hp)
  have he : n = n.minFac ∨ n % n.minFac ≠ 0 := of_decide_eq_true ht
  rcases he with he | he
  · exact hnp (he.symm ▸ hp)
  · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def candidates : List ℕ :=
  [3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 173]

private def row (k : ℕ) : Bool :=
  let q := 6 * k + 5
  candidates.any fun p => decide (p < q) && passes (2 * q - p)

private theorem candidates_pass : candidates.all passes = true := by decide +kernel

private def block (b : ℕ) : Bool :=
  (List.range 100).all fun j => row (100 * b + j)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem coverage (b : Fin 40) : block b = true := by
  fin_cases b <;> decide +kernel

theorem symmetric {q : ℕ} (hq : q ≤ 23999) (hr : q % 6 = 5) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  have hk : q / 6 < 4000 := by omega
  have hb : q / 6 / 100 < 40 := by omega
  have hblock := coverage ⟨q / 6 / 100, hb⟩
  have hrow := List.all_eq_true.mp hblock (q / 6 % 100) (List.mem_range.mpr (by omega))
  have hloc : 100 * (q / 6 / 100) + q / 6 % 100 = q / 6 := by omega
  change row (100 * (q / 6 / 100) + q / 6 % 100) = true at hrow
  rw [hloc] at hrow
  unfold row at hrow
  have hqeq : 6 * (q / 6) + 5 = q := by omega
  rw [hqeq] at hrow
  obtain ⟨p, hpMem, h⟩ := List.any_eq_true.mp hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hright⟩ := h
  have hleft := List.all_eq_true.mp candidates_pass p hpMem
  have hp := passes_prime (by omega : p < 48000) hleft
  have hother := passes_prime (by omega : 2 * q - p < 48000) hright
  have := hp.two_le
  refine ⟨q - p, by omega, by omega, ?_, ?_⟩
  · rwa [show q - (q - p) = p by omega]
  · rwa [show q + (q - p) = 2 * q - p by omega]

end SymmetricPrimes

theorem OMA.solution : OMA.R_oeis_a127329_R1_H2_R1.H1 := by
  intro q _ _ hq hr
  exact SymmetricPrimes.symmetric hq hr
