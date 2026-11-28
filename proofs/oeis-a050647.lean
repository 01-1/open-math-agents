import OMAStatements.S_oeis_a050647

-- Problem: oeis-a050647, Ellermann's conjecture a(n) = 10^(3^(n-2)-1) || a(n-1).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Write A = a(n-1) and L for the number of digits of A^3. If A ends in 1 and x^3 ends with A^3,
-- then x^3 = A^3 + 10^L * T; with x = A + d, d * (3A^2 + 3Ad + d^2) = 10^L * T, x ends in 1, so
-- 10 | d and 3A^2 + 3Ad + d^2 ends in 3, hence is coprime to 10^L and 10^L | d. As A + 10^L
-- works, a(n) = A + 10^L. By induction 10^E <= a(m+1) < 2 * 10^E with E(0) = 0,
-- E(m+1) = 3 E(m) + 1 = (3^(m+1) - 1)/2, so a(m+1) has E(m) + 1 digits, a(m+1)^3 has E(m+1)
-- digits, and 3^m - 1 + (E(m) + 1) = E(m+1) gives the concatenation formula.

namespace A050647Aux

open OMA.S_oeis_a050647

def E : ℕ → ℕ
  | 0 => 0
  | m + 1 => 3 * E m + 1

theorem E_spec (m : ℕ) : 3 ^ m = 2 * E m + 1 := by
  induction m with
  | zero => simp [E]
  | succ m ih => rw [pow_succ, ih]; simp only [E]; ring

theorem ends_mod {y z : ℕ} (h : Nat.digits 10 y <+: Nat.digits 10 z) :
    ∃ T, z = y + 10 ^ (Nat.digits 10 y).length * T := by
  obtain ⟨t, ht⟩ := h
  refine ⟨Nat.ofDigits 10 t, ?_⟩
  have := congrArg (Nat.ofDigits 10) ht
  rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits] at this
  exact this.symm

theorem ends_of (y K : ℕ) :
    Nat.digits 10 y <+: Nat.digits 10 (y + 10 ^ (Nat.digits 10 y).length * K) := by
  rw [← Nat.digits_append_digits (b := 10) (m := K) (n := y) (by norm_num)]
  exact List.prefix_append _ _

theorem key : ∀ r, r < 10 → r ^ 3 % 10 = 1 → r = 1 := by decide

theorem sInf_eq (A : ℕ) (h1 : A % 10 = 1) (L : ℕ)
    (hL : (Nat.digits 10 (A ^ 3)).length = L) (hL1 : 1 ≤ L) :
    sInf {x : ℕ | A < x ∧ EndsWith (x ^ 3) (A ^ 3)} = A + 10 ^ L := by
  have hX : A + 10 ^ L ∈ {x : ℕ | A < x ∧ EndsWith (x ^ 3) (A ^ 3)} := by
    refine ⟨Nat.lt_add_of_pos_right (by positivity), ?_⟩
    show Nat.digits 10 (A ^ 3) <+: Nat.digits 10 ((A + 10 ^ L) ^ 3)
    have e : (A + 10 ^ L) ^ 3 = A ^ 3 + 10 ^ (Nat.digits 10 (A ^ 3)).length *
        (3 * A ^ 2 + 3 * A * 10 ^ L + 10 ^ L * 10 ^ L) := by rw [hL]; ring
    rw [e]
    exact ends_of _ _
  apply le_antisymm (Nat.sInf_le hX)
  apply le_csInf ⟨_, hX⟩
  rintro x ⟨hx1, hx2⟩
  obtain ⟨T, hT⟩ := ends_mod hx2
  rw [hL] at hT
  have hA3 : A ^ 3 % 10 = 1 := by rw [Nat.pow_mod, h1]
  have h10 : 10 ∣ 10 ^ L * T := Dvd.dvd.mul_right (dvd_pow_self 10 (by omega)) T
  obtain ⟨W, hW⟩ := h10
  have hx3 : x ^ 3 % 10 = 1 := by rw [hT, hW, Nat.add_mul_mod_self_left, hA3]
  have hx10 : x % 10 = 1 := key _ (Nat.mod_lt _ (by norm_num)) (by rw [← Nat.pow_mod]; exact hx3)
  obtain ⟨d, rfl⟩ : ∃ d, x = A + d := ⟨x - A, by omega⟩
  have hd10 : d % 10 = 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, A = 10 * s + 1 := ⟨A / 10, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, d = 10 * t := ⟨d / 10, by omega⟩
  have hqY : 3 * A ^ 2 + 3 * A * d + d ^ 2 =
      3 + 10 * (30 * s ^ 2 + 6 * s + 30 * s * t + 3 * t + 10 * t ^ 2) := by
    rw [hs, ht]; ring
  have hcop : Nat.Coprime (10 ^ L) (3 * A ^ 2 + 3 * A * d + d ^ 2) := by
    apply Nat.Coprime.symm
    apply Nat.Coprime.pow_right
    rw [hqY]
    exact (Nat.coprime_add_mul_left_left 3 10 _).mpr (by norm_num)
  have hdq : d * (3 * A ^ 2 + 3 * A * d + d ^ 2) = 10 ^ L * T := by
    have : A ^ 3 + d * (3 * A ^ 2 + 3 * A * d + d ^ 2) = A ^ 3 + 10 ^ L * T := by
      rw [← hT]; ring
    exact Nat.add_left_cancel this
  have hdvd : 10 ^ L ∣ d := hcop.dvd_of_dvd_mul_right ⟨T, hdq⟩
  have hdpos : 0 < d := by omega
  have := Nat.le_of_dvd hdpos hdvd
  omega

theorem a_succ_succ (m : ℕ) :
    a (m + 2) = sInf {x : ℕ | a (m + 1) < x ∧ EndsWith (x ^ 3) (a (m + 1) ^ 3)} := by
  rw [a]

theorem len_of (A k : ℕ) (h2 : 10 ^ k ≤ A) (h3 : A < 10 ^ (k + 1)) :
    (Nat.digits 10 A).length = k + 1 := by
  have hA : A ≠ 0 := by
    have : 0 < 10 ^ k := by positivity
    omega
  rw [Nat.length_digits 10 A (by norm_num) hA, Nat.log_eq_of_pow_le_of_lt_pow h2 h3]

theorem step (m : ℕ) (h1 : a (m + 1) % 10 = 1) (h2 : 10 ^ E m ≤ a (m + 1))
    (h3 : a (m + 1) < 2 * 10 ^ E m) : a (m + 2) = a (m + 1) + 10 ^ E (m + 1) := by
  rw [a_succ_succ]
  apply sInf_eq _ h1
  · show (Nat.digits 10 (a (m + 1) ^ 3)).length = 3 * E m + 1
    apply len_of
    · rw [pow_mul']
      exact Nat.pow_le_pow_left h2 3
    · have hp : 0 < 10 ^ (3 * E m) := by positivity
      calc a (m + 1) ^ 3 < (2 * 10 ^ E m) ^ 3 := by gcongr
        _ = 8 * 10 ^ (3 * E m) := by rw [pow_mul']; ring
        _ < 10 ^ (3 * E m + 1) := by rw [pow_succ]; omega
  · show 1 ≤ 3 * E m + 1
    omega

theorem inv : ∀ m : ℕ, a (m + 1) % 10 = 1 ∧ 10 ^ E m ≤ a (m + 1) ∧ a (m + 1) < 2 * 10 ^ E m
  | 0 => by simp [a, E]
  | m + 1 => by
    obtain ⟨h1, h2, h3⟩ := inv m
    rw [show m + 1 + 1 = m + 2 from rfl, step m h1 h2 h3]
    have hE : E (m + 1) = 3 * E m + 1 := rfl
    have hle : 2 * 10 ^ E m ≤ 10 ^ E (m + 1) := by
      rw [hE]
      calc 2 * 10 ^ E m ≤ 10 ^ E m * 10 := by omega
        _ = 10 ^ (E m + 1) := (pow_succ _ _).symm
        _ ≤ 10 ^ (3 * E m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hE, pow_succ, Nat.add_mul_mod_self_right, h1]
    · omega
    · omega

theorem main' (n : ℕ) (hn : 1 < n) : a n = concat (10 ^ (3 ^ (n - 2) - 1)) (a (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
  obtain ⟨h1, h2, h3⟩ := inv m
  rw [step m h1 h2 h3]
  unfold concat
  have hlen : (Nat.digits 10 (a (m + 1))).length = E m + 1 := by
    apply len_of _ _ h2
    rw [pow_succ]
    omega
  have h3E := E_spec m
  have hexp : 3 ^ m - 1 + (E m + 1) = E (m + 1) := by
    rw [h3E]
    show 2 * E m + 1 - 1 + (E m + 1) = 3 * E m + 1
    omega
  rw [hlen, ← pow_add, hexp]
  ring

end A050647Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a050647.main :=
  fun n hn => A050647Aux.main' n hn
