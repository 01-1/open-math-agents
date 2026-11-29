import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1

-- Credit: @Oceanswave
/-! Mod-30 Fermat-tower invariance and `Nat.minFac` trial-division bridge
(`Erdos1209.erdos_1209.parts.iii.c.R1.H1`). -/

private lemma two_pow_two_pow_mod_30 {k : ℕ} (hk : 2 ≤ k) : 2 ^ (2 ^ k) % 30 = 16 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hsq : 2 ^ (2 ^ (m + 1 + 2)) = (2 ^ (2 ^ (m + 2))) * (2 ^ (2 ^ (m + 2))) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ, mul_two, pow_add]
    rw [hsq, Nat.mul_mod, ih]
    norm_num

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H1 := by
  rintro ⟨n, hn2, hn3, hn5, hinf⟩
  refine ⟨n, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro K
  obtain ⟨k, hk, hnodiv⟩ := hinf (K + 1)
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hkK : K < k := lt_of_lt_of_le (Nat.lt_succ_self K) ((le_max_left _ _).trans hk)
  refine ⟨k, ?_, hkK⟩
  set N := n + 2 ^ (2 ^ k)
  have hmod30 : 2 ^ (2 ^ k) % 30 = 16 := two_pow_two_pow_mod_30 hk2
  have hN16 : 16 ≤ N := by
    have hpow : 16 ≤ 2 ^ (2 ^ k) := by
      have h1 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
      exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h1)
    omega
  by_contra hnotprime
  let p := N.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_sq : p ^ 2 ≤ N := by
    have h1 := Nat.minFac_sq_le_self (by omega : 0 < N) hnotprime
    simpa [sq] using h1
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hp_dvd
    have h2 : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    omega
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hp_dvd
    have h3 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    omega
  have hp5 : p ≠ 5 := by
    intro h
    rw [h] at hp_dvd
    have h5 : N % 5 = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
    omega
  have hp7 : 7 ≤ p := by
    have h2 := hp_prime.two_le
    have h4 : p ≠ 4 := fun h => by rw [h] at hp_prime; exact absurd hp_prime (by decide)
    have h6 : p ≠ 6 := fun h => by rw [h] at hp_prime; exact absurd hp_prime (by decide)
    omega
  exact hnodiv p hp_prime hp7 hp_sq hp_dvd
