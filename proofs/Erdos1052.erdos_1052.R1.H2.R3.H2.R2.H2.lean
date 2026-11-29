import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2
-- Credit: @jaredwilder
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ),     (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤       (∏ p ∈ P, (1 + p ^ e p)).factorization 3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H2 := by
  intro P e
  classical
  have hd (p : ℕ) (h : p%3=2 ∧ Odd (e p)) : 3 ∣ 1+p^e p := by
    obtain ⟨hp,k,hk⟩ := h
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod p,hp,hk,pow_succ,Nat.mul_mod,pow_mul,Nat.pow_mod (a:=2^2)]
    norm_num
  rw [Nat.factorization_prod (fun p hp => by positivity), Finsupp.finsetSum_apply]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (hd p h)
  · exact Nat.zero_le _
