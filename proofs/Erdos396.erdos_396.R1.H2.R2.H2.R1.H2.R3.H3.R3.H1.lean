import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R3
-- floor(2n/p^j) > 2 floor(n/p^j) forces p^j <= 2 (n mod p^j), a carry in n + n; Kummer (Nat.factorization_choose') gives p | C(2n, n).

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3.H1 := by
  have kum : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj h
    have hp1 : 1 < p := hp.one_lt
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h; omega
      · exact h0
    have hjl : j < Nat.log p (n + n) + 1 := by
      have : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 (by omega)
      omega
    have hf := Nat.factorization_choose' (n := n) (k := n) hp (Nat.lt_succ_self _)
    have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hj, hjl⟩, by omega⟩
    have hpos : 0 < (Nat.choose (n + n) n).factorization p := by
      rw [hf]; exact Finset.card_pos.mpr ⟨j, hmem⟩
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.dvd_of_factorization_pos hpos.ne'
  intro n p j hp hj h
  apply kum n p j hp hj
  by_contra hc
  push_neg at hc
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); linarith
  have : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
    rw [e, Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt hc, zero_add]
  omega
