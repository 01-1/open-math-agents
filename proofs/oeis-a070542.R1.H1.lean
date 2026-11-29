import OMAReductions.R_oeis_a070542_R1
import Mathlib

-- Credit: @colorcatalyst (shorter proof of @ivillar's step). With q = 2n - p, a finite check by the kernel.

theorem K {n : ℕ} (h : ∀ p < 2 * n + 1, ¬ (p.Prime ∧ (2 * n - p).Prime ∧ p ≠ 2 * n - p ∧
    p ∣ (2 * n).factorial / (n.factorial * n.factorial) ∧
    2 * n - p ∣ (2 * n).factorial / (n.factorial * n.factorial))) :
    1 ≤ n → ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.choose (2 * n) n ∧
      q ∣ Nat.choose (2 * n) n ∧ p + q = 2 * n := by
  rintro - ⟨p, q, hp, hq, hne, hpd, hqd, hs⟩
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * n - n = n by omega] at hpd hqd
  obtain rfl : q = 2 * n - p := by omega
  exact h p (by omega) ⟨hp, hq, hne, hpd, hqd⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a070542_R1.H1 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, K (by decide) (by norm_num)⟩
