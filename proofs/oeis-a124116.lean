import OMAStatements.S_oeis_a124116

namespace OMA.S_oeis_a124116

/-- For a prime dividing 10 use input 1, and for every other prime use input 0. -/
private theorem shifts_admissible (n p : ℕ) (hp : p.Prime) :
    ∃ x : ℤ, ∀ i : Fin n, ¬ (p : ℤ) ∣ x + ((10 ^ (i.val + 1) : ℕ) : ℤ) := by
  by_cases hp10 : p ∣ 10
  · refine ⟨1, fun i hdiv => ?_⟩
    have hpower : (p : ℤ) ∣ ((10 ^ (i.val + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow hp10 (Nat.succ_ne_zero i.val))
    have hone : (p : ℤ) ∣ (1 : ℤ) := by
      simpa only [add_sub_cancel_right] using dvd_sub hdiv hpower
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hone)
  · refine ⟨0, fun i hdiv => ?_⟩
    rw [zero_add] at hdiv
    exact hp10 (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hdiv))

end OMA.S_oeis_a124116

open OMA.S_oeis_a124116 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124116.main := by
  classical
  intro dickson n hn
  let b : Fin n → ℤ := fun i => ↑((10 : ℕ) ^ (i.val + 1))
  have admissible : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i, ¬ (p : ℤ) ∣ 1 * x + b i := by
    intro p hp
    simpa only [one_mul, b] using shifts_admissible n p hp
  obtain ⟨x, hx, hprime⟩ := dickson n (fun _ => 1) b (fun _ => le_rfl) admissible 0
  have existsCandidate : ∃ y : ℕ, 0 < y ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (y + 10 ^ k).Prime := by
    refine ⟨x, hx, ?_⟩
    intro k hk hkn
    let i : Fin n := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    obtain ⟨q, hq, heq⟩ := hprime i
    have heqNat : x + 10 ^ k = q := by
      apply Int.natCast_inj.mp
      simpa only [Nat.cast_add, one_mul, b, hi] using heq
    exact heqNat ▸ hq
  exact ⟨Nat.find existsCandidate, hn, Nat.find_spec existsCandidate,
    fun _ hy => Nat.find_min' existsCandidate hy⟩
