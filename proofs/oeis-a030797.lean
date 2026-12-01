import OMAStatements.S_oeis_a030797

open Filter Topology Set OMA.S_oeis_a030797

namespace OMA.X_oeis_a030797

theorem denom_pos (x : ℝ) : 0 < 1 + |Real.log x| := by
  linarith [abs_nonneg (Real.log x)]

theorem step_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt step x := by
  exact (continuousAt_const.add continuousAt_id).div
    (continuousAt_const.add (Real.continuousAt_log hx.ne').abs) (denom_pos x).ne'

theorem step_gt_below_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : x < step x := by
  unfold step
  apply (lt_div_iff₀ (denom_pos x)).mpr
  rw [abs_of_nonpos (Real.log_nonpos hx.le hx1)]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at h
  nlinarith

theorem root_exists : ∃ L : ℝ, 1 < L ∧ L * Real.log L = 1 := by
  let f : ℝ → ℝ := fun x => x * Real.log x
  have he : 1 < Real.exp 1 := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1)
  have hcont : ContinuousOn f (Icc 1 (Real.exp 1)) := by
    intro x hx
    exact (continuousAt_id.mul (Real.continuousAt_log (by linarith [hx.1] : x ≠ 0))).continuousWithinAt
  obtain ⟨L, hL, heq⟩ := intermediate_value_Icc he.le hcont
    (show (1 : ℝ) ∈ Icc (f 1) (f (Real.exp 1)) by simpa [f] using he.le)
  refine ⟨L, lt_of_le_of_ne hL.1 ?_, heq⟩
  rintro rfl
  simp [f] at heq

theorem step_ge_root {L x : ℝ} (hL : 1 < L) (hroot : L * Real.log L = 1)
    (hx : 1 ≤ x) : L ≤ step x := by
  have hLp : 0 < L := by linarith
  have hxp : 0 < x := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hxp hLp)) hLp.le
  have hcancel : L * (x / L) = x := by field_simp
  rw [Real.log_div hxp.ne' hLp.ne', mul_sub, mul_sub, mul_one, hroot, hcancel] at h
  unfold step
  apply (le_div_iff₀ (denom_pos x)).mpr
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  nlinarith

theorem step_le_self {L x : ℝ} (hL : 1 < L) (hroot : L * Real.log L = 1)
    (hx : L ≤ x) : step x ≤ x := by
  have hLp : 0 < L := by linarith
  have hx1 : 1 ≤ x := hL.le.trans hx
  have hxp : 0 < x := by linarith
  have hlog : Real.log L ≤ Real.log x := (Real.log_le_log_iff hLp hxp).mpr hx
  have h := mul_le_mul hx hlog (Real.log_nonneg hL.le) hxp.le
  unfold step
  apply (div_le_iff₀ (denom_pos x)).mpr
  rw [abs_of_nonneg (Real.log_nonneg hx1)]
  nlinarith

end OMA.X_oeis_a030797

open OMA.X_oeis_a030797

theorem OMA.solution : type_of% @OMA.S_oeis_a030797.main := by
  intro x hx _
  have hpos : ∀ n, 0 < sequence x n := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      exact div_pos (by linarith) (denom_pos (sequence x n))
  have hreach : ∃ n, 1 ≤ sequence x n := by
    by_contra! h
    have hmono : Monotone (sequence x) :=
      monotone_nat_of_le_succ fun n => (step_gt_below_one (hpos n) (h n).le).le
    have hbdd : BddAbove (range (sequence x)) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (h n).le⟩
    let y := ⨆ n, sequence x n
    have hy : Tendsto (sequence x) atTop (𝓝 y) := tendsto_atTop_ciSup hmono hbdd
    have hy1 : y ≤ 1 := ciSup_le fun n => (h n).le
    have hyp : 0 < y := (hpos 0).trans_le (le_ciSup hbdd 0)
    have hfixed : step y = y := tendsto_nhds_unique
      ((step_continuousAt hyp).tendsto.comp hy) ((tendsto_add_atTop_iff_nat 1).2 hy)
    exact ((step_gt_below_one hyp hy1).ne) hfixed.symm
  obtain ⟨N, hN⟩ := hreach
  obtain ⟨L, hL, hroot⟩ := root_exists
  let g (n : ℕ) := sequence x ((N + 1) + n)
  have hg (n : ℕ) : L ≤ g n := by
    induction n with
    | zero => exact step_ge_root hL hroot hN
    | succ n ih => exact step_ge_root hL hroot (hL.le.trans ih)
  have hganti : Antitone g := antitone_nat_of_succ_le fun n => step_le_self hL hroot (hg n)
  have hgbdd : BddBelow (range g) := ⟨L, by rintro _ ⟨n, rfl⟩; exact hg n⟩
  let y := ⨅ n, g n
  have hy : Tendsto g atTop (𝓝 y) := tendsto_atTop_ciInf hganti hgbdd
  have hyL : L ≤ y := le_ciInf hg
  have hy1 : 1 < y := hL.trans_le hyL
  have hyp : 0 < y := by linarith
  have hfixed : step y = y := tendsto_nhds_unique
    ((step_continuousAt hyp).tendsto.comp hy) ((tendsto_add_atTop_iff_nat 1).2 hy)
  have heq : y * Real.log y = 1 := by
    unfold step at hfixed
    rw [abs_of_nonneg (Real.log_nonneg hy1.le)] at hfixed
    have h := (div_eq_iff (by linarith [Real.log_nonneg hy1.le] : 1 + Real.log y ≠ 0)).mp hfixed
    linarith
  refine ⟨y, hy1, heq, (tendsto_add_atTop_iff_nat (N + 1)).1 ?_⟩
  simpa only [g, Nat.add_comm] using hy
