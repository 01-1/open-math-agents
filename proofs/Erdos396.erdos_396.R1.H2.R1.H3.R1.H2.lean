import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1
-- Credit: @futurum-dev

/-! Let p be a prime dividing L! and v its exponent in L!. Since p^(2v) divides n + 1 and every
i + 1 with i < L has p-adic valuation at most v < 2v, the factors n - i = (n + 1) - (i + 1) and i + 1
have the same valuation. Hence n (n-1) ... (n-L+1) = L! C(n, L) and L! have the same exponent of p,
so p does not divide C(n, L). -/

namespace OMA396Coprime

lemma val_eq {p n L i : ℕ} (hp : p.Prime) (hLn : L ≤ n) (hi : i < L)
    (h : p ^ (2 * padicValNat p L.factorial) ∣ n + 1) (hv : 1 ≤ padicValNat p L.factorial) :
    padicValNat p (n - i) = padicValNat p (i + 1) := by
  have := Fact.mk hp
  have hle : padicValNat p (i + 1) ≤ padicValNat p L.factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero L)).mp
      (pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega)))
  have e1 : (n + 1) - (i + 1) = n - i := by omega
  have e2 : (n + 1) - (n - i) = i + 1 := by omega
  apply le_antisymm
  · have hc : p ^ (min (padicValNat p (n - i)) (2 * padicValNat p L.factorial))
        ∣ (n + 1) - (n - i) :=
      Nat.dvd_sub ((pow_dvd_pow p (min_le_right _ _)).trans h)
        ((pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd)
    rw [e2] at hc
    have hc2 := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp hc
    rcases min_choice (padicValNat p (n - i)) (2 * padicValNat p L.factorial) with hm | hm
    · rw [hm] at hc2; exact hc2
    · rw [hm] at hc2; omega
  · have hd : p ^ padicValNat p (i + 1) ∣ (n + 1) - (i + 1) :=
      Nat.dvd_sub ((pow_dvd_pow p (by omega)).trans h) pow_padicValNat_dvd
    rw [e1] at hd
    exact (padicValNat_dvd_iff_le (by omega)).mp hd

end OMA396Coprime

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L hLn hdiv
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpL hpc
  have := Fact.mk hp
  have hv : 1 ≤ padicValNat p L.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero L) hpL
  have hpow : p ^ (2 * padicValNat p L.factorial) ∣ n + 1 := by
    have h1 : p ^ padicValNat p L.factorial ∣ L.factorial := pow_padicValNat_dvd
    have h2 := pow_dvd_pow_of_dvd h1 2
    rw [← pow_mul, mul_comm] at h2
    exact h2.trans hdiv
  have hchoose : n.choose L ≠ 0 := (Nat.choose_pos hLn).ne'
  have key1 : (n.descFactorial L).factorization p = ∑ i ∈ Finset.range L, padicValNat p (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
  have key2 : L.factorial.factorization p = ∑ i ∈ Finset.range L, padicValNat p (i + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.factorization_prod (fun i _ => by omega),
      Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
  have key3 : ∑ i ∈ Finset.range L, padicValNat p (n - i)
      = ∑ i ∈ Finset.range L, padicValNat p (i + 1) :=
    Finset.sum_congr rfl fun i hi =>
      OMA396Coprime.val_eq hp hLn (Finset.mem_range.mp hi) hpow hv
  have key4 : (n.descFactorial L).factorization p
      = L.factorial.factorization p + (n.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero L) hchoose]
    rfl
  have key5 : 0 < (n.choose L).factorization p := hp.factorization_pos_of_dvd hchoose hpc
  omega
