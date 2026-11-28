import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R2
-- Credit: @futurum-dev

/-! Let p be a prime dividing L!. For every m in [1, L] the power p^(v_p(m)+1) divides
M = L! * (product of the primes in (L/2, L]): if 2p <= L then m and another multiple of p are two
distinct factors of L!, and if L < 2p then m = p and p divides both L! and the product of primes.
Since M divides n + 1, the factors n - i = (n + 1) - (i + 1) and i + 1 have the same p-adic valuation
for i < L. Hence n (n-1) ... (n-L+1) = L! C(n, L) and L! have the same exponent of p, so p does not
divide C(n, L). -/

namespace OMA396Window2

lemma two_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L) (hy : 1 ≤ y) (hyL : y ≤ L)
    (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [Finset.prod_pair (by omega)]
    congr 1 <;> omega
  rw [← Finset.prod_range_add_one_eq_factorial, hprod]
  apply Finset.prod_dvd_prod_of_subset
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_range.mpr (by omega)

lemma pow_succ_dvd {p L m : ℕ} (hp : p.Prime) (hpL : p ≤ L) (hm : 1 ≤ m) (hmL : m ≤ L) :
    p ^ (padicValNat p m + 1) ∣
      L.factorial * ∏ q ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, q := by
  have := Fact.mk hp
  by_cases hpm : p ∣ m
  · by_cases h2 : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hmp : m = p
      · subst hmp
        rw [padicValNat_self]
        have h := two_dvd_factorial (x := m) (y := 2 * m) hm hmL (by omega) h2 (by omega)
        exact (Dvd.intro_left 2 (by ring)).trans h
      · have h := two_dvd_factorial (x := p) (y := m) hp.one_lt.le hpL hm hmL (Ne.symm hmp)
        rw [pow_succ, mul_comm]
        exact (mul_dvd_mul_left p pow_padicValNat_dvd).trans h
    · have hmp : m = p := by
        obtain ⟨c, hc⟩ := hpm
        rcases c with _ | _ | c
        · omega
        · omega
        · have h3 : p * 2 ≤ p * (c + 1 + 1) := Nat.mul_le_mul_left p (by omega)
          omega
      subst hmp
      rw [padicValNat_self]
      have h1 : m ∣ L.factorial := Nat.dvd_factorial (by omega) hmL
      have h2' : m ∣ ∏ q ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, q :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hmL⟩, hp⟩)
      have h3 := mul_dvd_mul h1 h2'
      rwa [← pow_two] at h3
  · rw [padicValNat.eq_zero_of_not_dvd hpm]
    simpa using (Nat.dvd_factorial hp.pos hpL).mul_right _

lemma val_eq {p n L i : ℕ} (hp : p.Prime) (hLn : L ≤ n) (hi : i < L)
    (h : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1) :
    padicValNat p (n - i) = padicValNat p (i + 1) := by
  have := Fact.mk hp
  have e1 : (n + 1) - (i + 1) = n - i := by omega
  have e2 : (n + 1) - (n - i) = i + 1 := by omega
  apply le_antisymm
  · have hc : p ^ (min (padicValNat p (n - i)) (padicValNat p (i + 1) + 1))
        ∣ (n + 1) - (n - i) :=
      Nat.dvd_sub ((pow_dvd_pow p (min_le_right _ _)).trans h)
        ((pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd)
    rw [e2] at hc
    have hc2 := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp hc
    rcases min_choice (padicValNat p (n - i)) (padicValNat p (i + 1) + 1) with hm | hm
    · rw [hm] at hc2; exact hc2
    · rw [hm] at hc2; omega
  · have hd : p ^ padicValNat p (i + 1) ∣ (n + 1) - (i + 1) :=
      Nat.dvd_sub ((pow_dvd_pow p (by omega)).trans h) pow_padicValNat_dvd
    rw [e1] at hd
    exact (padicValNat_dvd_iff_le (by omega)).mp hd

end OMA396Window2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H2 := by
  intro n L hLn hdiv
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpL hpc
  have := Fact.mk hp
  have hpleL : p ≤ L := (Nat.Prime.dvd_factorial hp).mp hpL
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
      OMA396Window2.val_eq hp hLn (Finset.mem_range.mp hi)
        ((OMA396Window2.pow_succ_dvd hp hpleL (by omega)
          (by have := Finset.mem_range.mp hi; omega)).trans hdiv)
  have key4 : (n.descFactorial L).factorization p
      = L.factorial.factorization p + (n.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero L) hchoose]
    rfl
  have key5 : 0 < (n.choose L).factorization p := hp.factorization_pos_of_dvd hchoose hpc
  omega
