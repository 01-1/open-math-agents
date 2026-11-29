import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1

-- Credit: @Oceanswave
/-! Inductive strict-monotonicity (`Nat.totient_lt`, `Nat.totient_eq_iff_prime`) and orbit-landing
bridge (`Erdos409.erdos_409.parts.ii.R1.H1`). -/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1.H1 := by
  rintro ⟨a, ha0_prime, ha01, hstep⟩
  have hinv : ∀ k : ℕ, a k < a (k + 1) ∧ 2 ≤ a k := by
    intro k
    induction k with
    | zero => exact ⟨ha01, ha0_prime.two_le⟩
    | succ k ih =>
      refine ⟨?_, by omega⟩
      have hm_eq : φ (a (k + 2)) + 1 = a (k + 1) := hstep (k + 1)
      have hm_ge3 : 3 ≤ a (k + 2) := by
        by_contra hlt
        have : a (k + 2) = 0 ∨ a (k + 2) = 1 ∨ a (k + 2) = 2 := by omega
        rcases this with h | h | h <;> simp [h] at hm_eq <;> omega
      have hphi_lt : φ (a (k + 2)) < a (k + 2) := Nat.totient_lt (a (k + 2)) (by omega)
      have hle : a (k + 1) ≤ a (k + 2) := by omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hphi_pred : φ (a (k + 1)) = a (k + 1) - 1 := by
          rw [heq]; omega
        have hk1_prime : (a (k + 1)).Prime :=
          (Nat.totient_eq_iff_prime (by omega)).mp hphi_pred
        have hback : φ (a (k + 1)) + 1 = a k := hstep k
        rw [Nat.totient_prime hk1_prime] at hback
        omega
      · exact hlt
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k => (hinv k).1
  have horbit : ∀ k : ℕ, (φ · + 1)^[k] (a k) = a 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, hstep k]
      exact ih
  refine ⟨a 0, ha0_prime, ?_⟩
  refine (Set.infinite_range_of_injective ha_strict.injective).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k, horbit k⟩
