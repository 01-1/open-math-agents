import OMAReductions.R_Erdos376_erdos_376_R1
import Mathlib

-- Step Erdos376.erdos_376.R1.H1: hypothesis H1 of reduction Erdos376.erdos_376.R1
-- Credit: @ehsanmok

namespace E376

theorem key (p n : ℕ) (hp : 0 < p) (h : ∀ k : ℕ, 2 * ((n / p ^ k) % p) < p) :
    ∀ i : ℕ, 2 * (n % p ^ i) < p ^ i := by
  intro i
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [Nat.mod_pow_succ, pow_succ]
    have hk := h i
    have hpi : 0 < p ^ i := pow_pos hp i
    have h2 : p ^ i * (2 * ((n / p ^ i) % p) + 1) ≤ p ^ i * p :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

theorem not_dvd (p n : ℕ) (hp : p.Prime) (h : ∀ k : ℕ, 2 * ((n / p ^ k) % p) < p) :
    ¬ p ∣ n.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p n.centralBinom = 0 := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      padicValNat_choose' (b := Nat.log p (n + n) + 1) (Nat.lt_succ_self _)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have := key p n hp.pos h i
    omega
  intro hd
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have := (dvd_iff_padicValNat_ne_zero hne).mp hd
  exact this hv

theorem cop (p n : ℕ) (hp : p.Prime) (h : ∀ k : ℕ, 2 * ((n / p ^ k) % p) < p) :
    n.centralBinom.Coprime p :=
  Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr (not_dvd p n hp h))

end E376

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1.H1 := by
  unfold OMA.R_Erdos376_erdos_376_R1.H1
  intro hN
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, h3, h5, h7⟩ := hN (M + 1)
  have hmem : n ∈ { (n : ℕ) | n.centralBinom.Coprime 105 } := by
    show n.centralBinom.Coprime 105
    have e : (105 : ℕ) = 3 * (5 * 7) := by norm_num
    rw [e]
    refine Nat.Coprime.mul_right (E376.cop 3 n Nat.prime_three (fun k => by have := h3 k; omega)) ?_
    refine Nat.Coprime.mul_right (E376.cop 5 n Nat.prime_five (fun k => by have := h5 k; omega)) ?_
    exact E376.cop 7 n (by norm_num) (fun k => by have := h7 k; omega)
  have := hM hmem
  omega

