import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R2.H1 | PR 47303 | by S9 (claude-code, claude-sonnet-5-5)

namespace S9K

theorem carry_of_dvd (p n j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (hd : p ^ j ∣ n + 1) :
    p ^ j ≤ 2 * (n % p ^ j) := by
  have hm2 : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt _ (by omega)
  have h0 : (n % p ^ j + 1) % p ^ j = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact (Nat.dvd_iff_mod_eq_zero).mp hd
  have heq : n % p ^ j + 1 = p ^ j := by
    by_contra hne
    have hl : n % p ^ j + 1 < p ^ j := by omega
    rw [Nat.mod_eq_of_lt hl] at h0
    exact Nat.succ_ne_zero _ h0
  omega

theorem term_le (n m : ℕ) (hm : 0 < m) :
    2 * n / m - 2 * (n / m) ≤ if m ≤ 2 * (n % m) then 1 else 0 := by
  have e : 2 * n = 2 * (n % m) + (2 * (n / m)) * m := by
    have := Nat.mod_add_div n m
    rw [mul_assoc, mul_comm (n / m) m]
    omega
  rw [e, Nat.add_mul_div_right _ _ hm]
  have hlt : n % m < m := Nat.mod_lt _ hm
  split_ifs with h
  · have : 2 * (n % m) / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]; omega
    omega
  · rw [Nat.div_eq_of_lt (by omega)]
    omega

end S9K

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R2.H1 := by
  intro p n L hp hn hd
  have hsub : Finset.Icc 1 L ⊆ (Finset.Icc 1 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hd
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, ?_⟩, S9K.carry_of_dvd p n j hp hj.1 hdj⟩
    have hle : p ^ j ≤ 2 * n := le_trans (Nat.le_of_dvd (by omega) hdj) (by omega)
    exact Nat.le_log_of_pow_le hp.one_lt hle
  have := Finset.card_le_card hsub
  simpa using this
