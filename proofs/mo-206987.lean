import OMAStatements.S_mo_206987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score h1 h2 h3 K hK hs
  have hint : MeasureTheory.Integrable (fun ω => K * |θhat ω - θ|) μ := h1.abs.const_mul K
  have hle : (∫ ω, (θhat ω - θ) * score ω ∂μ) ≤ ∫ ω, K * |θhat ω - θ| ∂μ := by
    apply MeasureTheory.integral_mono_ae h2 hint
    filter_upwards [hs] with ω hω
    calc (θhat ω - θ) * score ω ≤ |(θhat ω - θ) * score ω| := le_abs_self _
      _ = |θhat ω - θ| * |score ω| := abs_mul _ _
      _ ≤ |θhat ω - θ| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ = K * |θhat ω - θ| := mul_comm _ _
  rw [MeasureTheory.integral_const_mul, h3] at hle
  rw [div_le_iff₀ hK]
  linarith
