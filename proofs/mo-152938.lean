import OMAStatements.S_mo_152938
import Mathlib
open Set MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152938.main) := by
  intro h
  obtain ⟨C,hC⟩ := h 0 1 zero_lt_one 1 zero_lt_one
  let K := |C| + 1
  have hk : 0 < K := by dsimp [K]; positivity
  have hfin : volume (Ioo (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; finiteness
  have hlocal : ∀ x ∈ Ioo (0:ℝ) 1, ∃ δ > (0:ℝ), ∀ r, 0 < r → r < δ →
      (∫ _t in Ioo (0:ℝ) 1 ∩ Metric.ball x r, |K|) < 1 := by
    intro x _
    refine ⟨1/(2*K), by positivity, ?_⟩
    intro r hr hsmall
    rw [lt_div_iff₀ (by positivity : 0 < 2*K)] at hsmall
    rw [setIntegral_const, smul_eq_mul, abs_of_pos hk, Real.ball_eq_Ioo]
    have hm := measureReal_mono (inter_subset_right : Ioo (0:ℝ) 1 ∩ Ioo (x-r) (x+r) ⊆ Ioo (x-r) (x+r)) (μ := volume) (by rw [Real.volume_Ioo]; finiteness)
    rw [Real.volume_real_Ioo, max_eq_left (by linarith)] at hm
    calc
      _ ≤ ((x+r)-(x-r))*K := mul_le_mul_of_nonneg_right hm hk.le
      _ < 1 := by linarith only [hsmall]
  have hbad := hC (fun _ => K) contDiffOn_const (integrableOn_const hfin) hlocal
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, abs_of_pos hk] at hbad
  norm_num at hbad
  dsimp [K] at hbad
  linarith [le_abs_self C]
