import OMAStatements.S_mo_395085
import Mathlib

open Filter Set intervalIntegral OMA.S_mo_395085
open scoped Topology Matrix

theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  intro z hz hz1
  rintro ⟨M, Ω, hM, hΩ⟩
  let σ : Equiv.Perm (Fin (0 + 1)) := Equiv.refl _
  let L : ℝ := M 0 σ 0 1
  have hc : Continuous (fun m : Mat ℝ => m 0 1) :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have hL : Tendsto (fun e : ℝ => ∫ x in e..z, N x 0 1) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hh := (hc.tendsto (M 0 σ)).comp (hM 0 σ)
    simpa [Function.comp_def, L, cutoff, nested, σ, List.ofFn_succ] using hh
  have hp : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < z :=
    (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds
  have hlog : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      Real.log e ≤ Real.log z - (L + 2) :=
    (tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero) _
  have hupper : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in e..z, N x 0 1) < L + 1 :=
    hL.eventually (eventually_lt_nhds (by linarith : L < L + 1))
  obtain ⟨e, he, hez, hle, hu⟩ :=
    (hp.and (hsmall.and (hlog.and hupper))).exists
  have hnot : (0 : ℝ) ∉ uIcc e z := by
    rw [uIcc_of_le hez.le]
    intro h
    exact (not_le_of_gt he) h.1
  have heq : (∫ x in e..z, N x 0 1) = Real.log z - Real.log e := by
    simpa [N, one_div, Real.log_div hz.ne' he.ne'] using (integral_inv hnot)
  rw [heq] at hu
  linarith
