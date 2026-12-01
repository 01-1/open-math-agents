import OMAStatements.S_mo_20326
import Mathlib
open OMA.S_mo_20326

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20326.main) := by
  intro h
  let q : ℂ := 1/4
  have hq : ‖q‖ = (1/4 : ℝ) := by norm_num [q, norm_div]
  obtain ⟨X, hc, _, H, _⟩ := h q (by rw [hq]; norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp H.summable.tendsto_atTop_zero (1/8) (by norm_num)
  have hs := hN N le_rfl
  rw [dist_zero_right, (hc N).tsum_eq_zero_add] at hs
  have he (k : ℕ) : k+2 ≤ (N+2)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_right ((N+2)^(k+1)) (show 2 ≤ N+2 by omega)]
  let g := fun k : ℕ => (1/4 : ℝ)^2 * (1/4 : ℝ)^k
  have hg : HasSum g ((1/4 : ℝ)^2 * (1-1/4 : ℝ)⁻¹) := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hb (k : ℕ) : ‖col q N (k+1)‖ ≤ g k := by
    simp only [col, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hq, g]
    rw [← pow_add]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    simpa [Nat.add_comm 2 k] using he k
  have ht := Summable.of_norm_bounded hg.summable (f := fun k => ‖col q N (k+1)‖) (by intro k; simpa using hb k)
  have hu := (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hb hg.summable)
  rw [hg.tsum_eq] at hu
  have hz : ‖col q N 0‖ = 1/4 := by simp [col, norm_pow, hq]
  have hv := norm_sub_le (col q N 0 + ∑' k, col q N (k+1)) (∑' k, col q N (k+1))
  rw [add_sub_cancel_right, hz] at hv
  norm_num at hu
  linarith
