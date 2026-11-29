import OMAStatements.S_mse_2269073
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2269073.main) := fun h => by
  have hgap : ∀ x : ℕ, 3415781 < x → x < 3624431 → x % 1605 = 341 → ¬ x.Prime := by
    intro x h1 h2 h3
    have hx : x = 1605 * (x / 1605) + 341 := by omega
    generalize x / 1605 = k at hx
    subst hx
    have hk1 : 2129 ≤ k := by omega
    have hk2 : k ≤ 2257 := by omega
    interval_cases k <;> norm_num
  have htot : Nat.totient 1605 = 848 := by
    rw [show 1605 = 3 * (5 * 107) by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  have key := h 1605 341 3415781 3624431 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgap
  rw [htot] at key
  have hlog : Real.log (3624431 : ℕ) < 31 / 2 := by
    have hpos : (0 : ℝ) < ((3624431 : ℕ) : ℝ) ^ 2 := by positivity
    have h2 : Real.log (((3624431 : ℕ) : ℝ) ^ 2) < 31 := by
      rw [Real.log_lt_iff_lt_exp hpos]
      have he : Real.exp 31 = Real.exp 1 ^ 31 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he]
      calc ((3624431 : ℕ) : ℝ) ^ 2 < (2.7182818283 : ℝ) ^ 31 := by norm_num
        _ < Real.exp 1 ^ 31 := by
          gcongr
          exact Real.exp_one_gt_d9
    rw [Real.log_pow] at h2
    push_cast at h2 ⊢
    linarith
  have hlog0 : 0 ≤ Real.log (3624431 : ℕ) := Real.log_nonneg (by norm_num)
  have hsq : Real.log (3624431 : ℕ) ^ 2 < (31 / 2) ^ 2 := by
    exact pow_lt_pow_left₀ hlog hlog0 (by norm_num)
  simp only [Nat.cast_ofNat] at key hsq
  linarith
