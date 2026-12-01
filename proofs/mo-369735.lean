import OMAStatements.S_mo_369735

theorem OMA.X_mo_369735.oddSum_eq (k : ℕ) : OMA.S_mo_369735.oddSum k = k ^ 2 := by
  induction k with
  | zero => simp [OMA.S_mo_369735.oddSum]
  | succ k ih =>
    unfold OMA.S_mo_369735.oddSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  refine ⟨fun n => ?_, fun n d => ?_⟩
  · unfold OMA.S_mo_369735.alg
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.sqrt_le_self n, fun _ => ?_, fun k hk _ => ?_⟩
    · rw [OMA.X_mo_369735.oddSum_eq]
      exact Nat.sqrt_le' n
    · rw [OMA.X_mo_369735.oddSum_eq, not_le]
      exact Nat.sqrt_lt'.mp hk
  · rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    congr 1
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _),
      show (100 : ℝ) ^ d = ((10 : ℝ) ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_sq (by positivity)]
