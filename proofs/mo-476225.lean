import OMAStatements.S_mo_476225
import Mathlib

open Filter Topology

private noncomputable def lac (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (2 ^ n : ℕ)

private theorem exp_le (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem disk_pow {z : ℂ} (hz : ‖z‖ < 1) {k : ℕ} (hk : 0 < k) : ‖z ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (Nat.ne_of_gt hk)

private theorem lac_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z ^ (2 ^ n : ℕ)) := by
  apply (summable_geometric_of_norm_lt_one (x := ‖z‖) (by simpa using hz)).of_norm_bounded
  intro n
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hz.le (by have := exp_le n; omega)

private theorem lac_eq {z : ℂ} (hz : ‖z‖ < 1) : lac (z ^ 2) = lac z - z := by
  have hh := (lac_summable hz).tsum_eq_zero_add
  change lac z = _ at hh
  have ht : (∑' n : ℕ, z ^ (2 ^ (n+1) : ℕ)) = lac (z ^ 2) := by
    unfold lac
    congr 1
    funext n
    rw [pow_succ', pow_mul]
  rw [ht] at hh
  have h0 : z ^ (2 ^ (0 : ℕ) : ℕ) = z := by simp
  rw [h0] at hh
  linear_combination -hh

private theorem iterate_constant (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, ‖z‖ < 1 → g (z ^ 2) = g z)
    {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) : g (z ^ (2 ^ n : ℕ)) = g z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_mul, hg _ (disk_pow hz (by positivity)), ih]

private theorem lac_cont : ContinuousAt lac 0 := by
  have hl0 : lac 0 = 0 := by simp [lac]
  have hbound : ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖lac z‖ ≤ 2 * ‖z‖ := by
    intro z hz
    have hz' : ‖z‖ < 1 := by linarith
    have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hmaj : ∀ n : ℕ, ‖z ^ (2 ^ n : ℕ)‖ ≤ ‖z‖ * (1 / 2 : ℝ) ^ n := by
      intro n
      rw [norm_pow]
      calc
        _ ≤ ‖z‖ ^ (n + 1) := pow_le_pow_of_le_one (norm_nonneg _) hz'.le (exp_le n)
        _ = ‖z‖ * ‖z‖ ^ n := by rw [pow_succ, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (norm_nonneg _)
    calc
      ‖lac z‖ ≤ ∑' n : ℕ, ‖z ^ (2 ^ n : ℕ)‖ := norm_tsum_le_tsum_norm (lac_summable hz').norm
      _ ≤ ∑' n : ℕ, ‖z‖ * (1 / 2 : ℝ) ^ n := Summable.tsum_le_tsum hmaj (lac_summable hz').norm (hgeo.mul_left _)
      _ = 2 * ‖z‖ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]; ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1/2) (ε/2), lt_min (by norm_num) (by linarith), ?_⟩
  intro z hz
  rw [dist_zero_right] at hz
  rw [hl0, dist_zero_right]
  have hb := hbound z (lt_of_lt_of_le hz (min_le_left _ _))
  have he : ‖z‖ < ε/2 := lt_of_lt_of_le hz (min_le_right _ _)
  linarith

private theorem pow_limit {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => z ^ (2 ^ n : ℕ)) atTop (𝓝 0) := by
  exact (lac_summable hz).tendsto_atTop_zero

theorem OMA.solution : type_of% @OMA.S_mo_476225.main := by
  constructor
  · intro f
    constructor
    · intro hf
      let g : ℂ → ℂ := fun z => f z - lac z
      have hg : ∀ z : ℂ, ‖z‖ < 1 → g (z ^ 2) = g z := by
        intro z hz
        dsimp [g]
        rw [hf z hz, lac_eq hz]
        ring
      refine ⟨g, ?_, ?_⟩
      · intro z w hz hw h
        obtain ⟨m,n,hmn⟩ := h
        rw [← iterate_constant g hg hz m, ← iterate_constant g hg hw n, hmn]
      · intro z hz
        change f z = f z - lac z + lac z
        ring
    · rintro ⟨g, hg, hf⟩ z hz
      have hz2 := disk_pow hz (k := 2) (by decide)
      have he : g (z ^ 2) = g z := hg _ _ hz2 hz ⟨0,1,by simp⟩
      change ∀ z : ℂ, ‖z‖ < 1 → f z = g z + lac z at hf
      rw [hf (z ^ 2) hz2, hf z hz, he, lac_eq hz]
      ring
  · intro f
    change (ContinuousAt f 0 ∧ (∀ z : ℂ, ‖z‖ < 1 → f (z ^ 2) = f z - z)) ↔
      (∀ z : ℂ, ‖z‖ < 1 → f z = f 0 + lac z)
    constructor
    · rintro ⟨hc,hf⟩ z hz
      let g : ℂ → ℂ := fun z => f z - lac z
      have hg : ∀ z : ℂ, ‖z‖ < 1 → g (z ^ 2) = g z := by
        intro z hz
        dsimp [g]
        rw [hf z hz, lac_eq hz]
        ring
      have hgc : ContinuousAt g 0 := hc.sub lac_cont
      have ht : Tendsto (fun n : ℕ => g (z ^ (2 ^ n : ℕ))) atTop (𝓝 (g 0)) :=
        hgc.tendsto.comp (pow_limit hz)
      have he : g z = g 0 := tendsto_nhds_unique
        (show Tendsto (fun n : ℕ => g (z ^ (2 ^ n : ℕ))) atTop (𝓝 (g z)) from by
          simpa only [iterate_constant g hg hz] using (tendsto_const_nhds (x := g z) (f := (atTop : Filter ℕ)))) ht
      have hl0 : lac 0 = 0 := by simp [lac]
      dsimp [g] at he
      rw [hl0, sub_zero] at he
      linear_combination he
    · intro hf
      constructor
      · have hcon : ContinuousAt (fun z : ℂ => f 0 + lac z) 0 := continuousAt_const.add lac_cont
        have hev : f =ᶠ[𝓝 (0 : ℂ)] (fun z => f 0 + lac z) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
          exact hf z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
        exact hcon.congr hev.symm
      · intro z hz
        rw [hf (z ^ 2) (disk_pow hz (by decide)), hf z hz, lac_eq hz]
        ring
