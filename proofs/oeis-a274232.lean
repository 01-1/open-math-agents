import OMAStatements.S_oeis_a274232

open Finset OMA.S_oeis_a274232

def f (N : ℕ) : ℕ := ∑ c ∈ range (N / 3 + 1), ((N - c) / 2 + 1 - c)

theorem OMA.solution : type_of% @OMA.S_oeis_a274232.main := by
  have St : ∀ N, f (N + 6) = f N + 3 * (N / 3 + 1) + ((N + 6 - (N / 3 + 1)) / 2 + 1 - (N / 3 + 1))
      + ((N + 6 - (N / 3 + 2)) / 2 + 1 - (N / 3 + 2)) := fun N => by
    rw [f, f, show (N + 6) / 3 + 1 = N / 3 + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_congr (s₁ := range (N / 3 + 1)) rfl fun c hc =>
        show (N + 6 - c) / 2 + 1 - c = (N - c) / 2 + 1 - c + 3 by simp at hc; omega, sum_add_distrib]
    simp; ring
  have P : ∀ m, 12 * f (6 * m + 2) = (6 * m + 2) ^ 2 + 6 * (6 * m + 2) + 8 ∧
      12 * f (6 * m + 4) = (6 * m + 4) ^ 2 + 6 * (6 * m + 4) + 8 := fun m => by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 6 * (m + 1) + 2 = 6 * m + 2 + 6 by ring, show 6 * (m + 1) + 4 = 6 * m + 4 + 6 by ring,
        St, St, show (6 * m + 2) / 3 = 2 * m by omega, show (6 * m + 4) / 3 = 2 * m + 1 by omega,
        show (6 * m + 2 + 6 - (2 * m + 1)) / 2 + 1 - (2 * m + 1) = 3 by omega,
        show (6 * m + 2 + 6 - (2 * m + 2)) / 2 + 1 - (2 * m + 2) = 2 by omega,
        show (6 * m + 4 + 6 - (2 * m + 1 + 1)) / 2 + 1 - (2 * m + 1 + 1) = 3 by omega,
        show (6 * m + 4 + 6 - (2 * m + 1 + 2)) / 2 + 1 - (2 * m + 1 + 2) = 1 by omega]
      constructor <;> nlinarith [ih]
  have cl : ∀ n, 0 < n → 12 * a n = 8 + 3 * 2 ^ (n + 1) + 4 ^ n := fun n hn => by
    have h3 : ¬ 3 ∣ 2 ^ n := fun h => by have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
    have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
    obtain ⟨m, hm | hm⟩ : ∃ m, 2 ^ n = 6 * m + 2 ∨ 2 ^ n = 6 * m + 4 := ⟨2 ^ n / 6, by omega⟩ <;>
    rw [show a n = f (2 ^ n) by simp [a, f], show 4 ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num,
      pow_succ, hm] <;> nlinarith [P m]
  refine ⟨cl, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := cl (m + 1) (by omega); have := cl (m + 2) (by omega); have := cl (m + 3) (by omega)
  have := cl (m + 4) (by omega)
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, pow_succ] at *
  omega
