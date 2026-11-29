import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1
-- Credit: @t1c1
-- Positivity and the product formula come from the unitary divisor sum. If n were odd, every factor
-- 1 + p^e would be even: two prime factors give 4 | 2n, one gives 1 + n = 2n, none gives 1 = 2n.

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  refine ⟨hpos, ?_, hprod⟩
  by_contra h2
  have hodd : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hp2 : ¬ 2 ∣ p := fun h => h2 (h.trans hpn)
    have ho : Odd (p ^ n.factorization p) := (Nat.odd_iff.mpr (by omega)).pow
    have := Nat.odd_iff.mp ho
    omega
  rcases Finset.eq_empty_or_nonempty n.primeFactors with he | ⟨p, hp⟩
  · rw [he, Finset.prod_empty] at hprod
    omega
  · rcases Finset.eq_empty_or_nonempty (n.primeFactors.erase p) with he | ⟨q, hq⟩
    · have hs : n.primeFactors = {p} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun x hx => by
          by_contra hne
          have hx' : x ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [he] at hx'
          simp at hx'⟩
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hle := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hp)
      have hn' := prod_primeFactors_pow_self hpos.ne'
      rw [hs, Finset.prod_singleton] at hprod hn'
      omega
    · have hq' := Finset.mem_erase.mp hq
      have h4 : 2 * 2 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
        rw [← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hq]
        exact Nat.mul_dvd_mul (hodd p hp) (Dvd.dvd.mul_right (hodd q hq'.2) _)
      rw [hprod] at h4
      omega
