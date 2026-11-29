import OMAReductions.R_Erdos1003_erdos_1003_R1

-- Credit: @Oceanswave
/-! Euler product formula `φ m * ∏_{p ∣ m} p = m * ∏_{p ∣ m} (p - 1)` eliminating `Nat.totient`
(`Erdos1003.erdos_1003.R1.H1`). -/

open scoped Nat

private lemma totient_mul_prod_primeFactors (m : ℕ) :
    φ m * ∏ p ∈ m.primeFactors, p = m * ∏ p ∈ m.primeFactors, (p - 1) := by
  have hrat : (φ m : ℚ) = (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors m
  have hprod_ne : (∏ p ∈ m.primeFactors, (p : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hmul_q :
      (φ m : ℚ) * ∏ p ∈ m.primeFactors, (p : ℚ) =
      (m : ℚ) * ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℚ) := by
    rw [hrat, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_sub hp1, Nat.cast_one]
    field_simp
  have hmul_q' :
      ((φ m * ∏ p ∈ m.primeFactors, p : ℕ) : ℚ) =
      ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℚ) := by
    push_cast
    exact hmul_q
  exact_mod_cast hmul_q'

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1.H1 := by
  intro h2
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hnN, hn1, heq⟩ := h2 (N + 1)
  have hP1 : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP2 : 0 < ∏ q ∈ (n + 1).primeFactors, q :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hmul :
      φ n * ((∏ p ∈ n.primeFactors, p) * (∏ q ∈ (n + 1).primeFactors, q)) =
      φ (n + 1) * ((∏ p ∈ n.primeFactors, p) * (∏ q ∈ (n + 1).primeFactors, q)) := by
    calc
      φ n * ((∏ p ∈ n.primeFactors, p) * (∏ q ∈ (n + 1).primeFactors, q))
          = (φ n * ∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q := by ring
      _ = (n * ∏ p ∈ n.primeFactors, (p - 1)) * ∏ q ∈ (n + 1).primeFactors, q := by
            rw [totient_mul_prod_primeFactors n]
      _ = ((n + 1) * ∏ q ∈ (n + 1).primeFactors, (q - 1)) * ∏ p ∈ n.primeFactors, p := heq
      _ = (φ (n + 1) * ∏ q ∈ (n + 1).primeFactors, q) * ∏ p ∈ n.primeFactors, p := by
            rw [← totient_mul_prod_primeFactors (n + 1)]
      _ = φ (n + 1) * ((∏ p ∈ n.primeFactors, p) * (∏ q ∈ (n + 1).primeFactors, q)) := by ring
  have hphi : φ n = φ (n + 1) := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hP1 hP2) hmul
  exact ⟨n, hphi, by omega⟩
