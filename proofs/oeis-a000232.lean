import OMAStatements.S_oeis_a000232
import Mathlib

open OMA.S_oeis_a000232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000232.main := by
  intro h
  have hodd0 : ∀ k, 2 ≤ k → Odd (T 0 k) := by
    intro k hk
    have hp : Nat.Prime (Nat.nth Nat.Prime (k - 1)) := Nat.prime_nth_prime _
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (k - 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    have := hp.odd_of_ne_two (by omega)
    simp only [T]
    exact_mod_cast this
  have h01 : T 0 1 = 2 := by
    simp [T, Nat.nth_prime_zero_eq_two]
  have hstep : ∀ n k, T (n + 1) k = |T n (k + 1) - T n k| := fun n k => by simp [T]
  have par : ∀ n, Odd (T (n + 1) 1) ∧ ∀ k, 2 ≤ k → Even (T (n + 1) k) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [hstep, h01, odd_abs, Int.odd_sub]
        have := hodd0 2 le_rfl
        simp [this]
      · intro k hk
        rw [hstep, even_abs, Int.even_sub]
        have h1 := hodd0 k hk
        have h2 := hodd0 (k + 1) (by omega)
        simp [← Int.not_odd_iff_even, h1, h2]
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [hstep, odd_abs, Int.odd_sub]
        have h1 := ih.1
        have h2 := ih.2 2 le_rfl
        simp [← Int.not_even_iff_odd, h2] 
        simpa [← Int.not_even_iff_odd] using h1
      · intro k hk
        rw [hstep, even_abs, Int.even_sub]
        have h1 := ih.2 k hk
        have h2 := ih.2 (k + 1) (by omega)
        simp [h1, h2]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hodd := (par m).1
  have hnn : 0 ≤ T (m + 1) 1 := by rw [hstep]; exact abs_nonneg _
  have hle : T (m + 1) 1 ≤ 2 := by
    by_contra hc
    have hmem : 1 ∈ {k : ℕ | 1 ≤ k ∧ 2 < T (m + 1) k} := ⟨le_rfl, by omega⟩
    have := Nat.sInf_le hmem
    have h2 := h (m + 1) hn
    unfold a at h2
    omega
  obtain ⟨c, hc⟩ := hodd
  omega
