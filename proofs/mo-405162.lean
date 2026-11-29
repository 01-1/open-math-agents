import OMAStatements.S_mo_405162

namespace OMA.S_mo_405162_Proof

open Polynomial

private lemma real_sol : ∃ x y : ℝ, y ^ 3 + x * y + x ^ 4 + 4 = 0 := by
  refine ⟨0, -((4 : ℝ) ^ ((1 : ℝ) / 3)), ?_⟩
  have hpow : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hneg : (-((4 : ℝ) ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) = -(((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) := by
    ring
  rw [hneg, hpow]
  ring

private lemma padic_sol (p : ℕ) (hp : p.Prime) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∃ x y : ℚ_[p], y ^ 3 + x * y + x ^ 4 + 4 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let F : ℤ_[p][X] :=
    Polynomial.C (4 : ℤ_[p]) * X ^ 4 + Polynomial.C (p : ℤ_[p]) * X ^ 2 + X +
      Polynomial.C ((p : ℤ_[p]) ^ 4)
  have hF0 : F.eval (0 : ℤ_[p]) = (p : ℤ_[p]) ^ 4 := by
    simp [F]
  have hFd0 : F.derivative.eval (0 : ℤ_[p]) = 1 := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow]
    simp
  have hnorm_p : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    exact PadicInt.norm_p
  have hnorm_F0 : ‖F.eval (0 : ℤ_[p])‖ < ‖F.derivative.eval (0 : ℤ_[p])‖ ^ 2 := by
    rw [hF0, hFd0, norm_one, one_pow, norm_pow, hnorm_p]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    calc ((p : ℝ)⁻¹) ^ 4 ≤ ((p : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one hpinv_nonneg hpinv.le (by omega)
      _ = (p : ℝ)⁻¹ := pow_one _
      _ < 1 := hpinv
  obtain ⟨t, ht_root, _, _, _⟩ := hensels_lemma hnorm_F0
  have ht_eval : (4 : ℤ_[p]) * t ^ 4 + (p : ℤ_[p]) * t ^ 2 + t + (p : ℤ_[p]) ^ 4 = 0 := by
    simpa [F] using ht_root
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0] at ht_eval
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add] at ht_eval
    have hpne : (p : ℤ_[p]) ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [hnorm_p, norm_zero] at this
      have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      exact (inv_pos.mpr hppos).ne' this
    exact pow_ne_zero 4 hpne ht_eval
  let tq : ℚ_[p] := (t : ℚ_[p])
  have htq_ne : tq ≠ 0 := by
    intro h0
    exact ht_ne (PadicInt.coe_eq_zero.mp h0)
  have hroot_q : 4 * tq ^ 4 + (p : ℚ_[p]) * tq ^ 2 + tq + (p : ℚ_[p]) ^ 4 = 0 := by
    have h2 := congrArg (algebraMap ℤ_[p] ℚ_[p]) ht_eval
    push_cast at h2
    exact h2
  refine ⟨(p : ℚ_[p]) / tq, 1 / tq, ?_⟩
  field_simp [htq_ne]
  linear_combination hroot_q

theorem proof : (∃ x y : ℝ, y ^ 3 + x * y + x ^ 4 + 4 = 0) ∧
    ∀ p : ℕ, (hp : p.Prime) →
      haveI : Fact p.Prime := ⟨hp⟩
      ∃ x y : ℚ_[p], y ^ 3 + x * y + x ^ 4 + 4 = 0 :=
  ⟨real_sol, padic_sol⟩

end OMA.S_mo_405162_Proof

theorem OMA.solution : type_of% @OMA.S_mo_405162.main := OMA.S_mo_405162_Proof.proof
