import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1
-- Credit: @edzhuang
-- If (L!)^2 divides n + 1 then choose n L is coprime to L!.
-- Modulo any M dividing n + 1 the falling product n (n - 1) ... (n - L + 1) is (-1)^L L!
-- (each factor n - i is -(i + 1)). With M = (L!)^2 and n (n - 1) ... (n - L + 1) = L! * choose n L
-- this gives L! | choose n L - (-1)^L, and (-1)^L is a unit.

namespace OMA.P_Erdos396_R1_H2_R1_H3_R1_H2

lemma desc_mod (M : ℤ) (n : ℕ) (hM : M ∣ (n : ℤ) + 1) :
    ∀ L : ℕ, L ≤ n → M ∣ (n.descFactorial L : ℤ) - (-1) ^ L * (L.factorial : ℤ)
  | 0, _ => by simp
  | L + 1, h => by
    have ih := desc_mod M n hM L (by omega)
    obtain ⟨a, ha⟩ := hM
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * (n.descFactorial L : ℤ) - ((L : ℤ) + 1) * b, ?_⟩
    rw [Nat.descFactorial_succ, Nat.factorial_succ]
    push_cast [Nat.cast_sub (show L ≤ n by omega)]
    linear_combination (n.descFactorial L : ℤ) * ha - ((L : ℤ) + 1) * hb

end OMA.P_Erdos396_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := by
  intro n L hL hdiv
  have hm : (L.factorial : ℤ) ≠ 0 := by exact_mod_cast L.factorial_ne_zero
  have h1 : (L.factorial : ℤ) ^ 2 ∣ (n : ℤ) + 1 := by exact_mod_cast hdiv
  have h2 := OMA.P_Erdos396_R1_H2_R1_H3_R1_H2.desc_mod _ n h1 L hL
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  push_cast at h2
  have h3 : (L.factorial : ℤ) ∣ (n.choose L : ℤ) - (-1) ^ L := by
    apply (mul_dvd_mul_iff_left hm).mp
    have e1 : (L.factorial : ℤ) * (L.factorial : ℤ) = (L.factorial : ℤ) ^ 2 := by ring
    have e2 : (L.factorial : ℤ) * ((n.choose L : ℤ) - (-1) ^ L) =
        (L.factorial : ℤ) * (n.choose L : ℤ) - (-1) ^ L * (L.factorial : ℤ) := by ring
    rw [e1, e2]
    exact h2
  obtain ⟨q, hq⟩ := h3
  rw [← Nat.isCoprime_iff_coprime]
  have hsq : ((-1 : ℤ) ^ L) * ((-1) ^ L) = 1 := by
    rw [← mul_pow]
    simp
  exact ⟨(-1) ^ L, -((-1) ^ L * q), by linear_combination ((-1 : ℤ) ^ L) * hq + hsq⟩
