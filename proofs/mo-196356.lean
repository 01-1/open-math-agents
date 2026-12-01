import OMAStatements.S_mo_196356

namespace OMA.X_mo_196356

open MeasureTheory OMA.S_mo_196356

theorem young (ψ : ℝ → ℝ) (x y : ℝ) (h : conj ψ y ≠ ⊤) :
    x * y ≤ ψ x + (conj ψ y).toReal := by
  have hle : ((x * y - ψ x : ℝ) : EReal) ≤ conj ψ y :=
    le_iSup (fun x : ℝ => ((x * y - ψ x : ℝ) : EReal)) x
  have hbot : conj ψ y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  rw [← EReal.coe_toReal h hbot, EReal.coe_le_coe_iff] at hle
  linarith

theorem key {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : ℝ → ℝ) (X Y : Ω → ℝ)
    (c₁ c₂ : ℝ) (h₁ : Admissible μ (fun x => (ψ x : EReal)) X c₁)
    (h₂ : Admissible μ (conj ψ) Y c₂) : ∫ ω, X ω * Y ω ∂μ ≤ 2 * c₁ * c₂ := by
  obtain ⟨hc₁, _, hi₁, hl₁⟩ := h₁
  obtain ⟨hc₂, hfin₂, hi₂, hl₂⟩ := h₂
  simp only [EReal.toReal_coe] at hi₁ hl₁
  by_cases hXY : Integrable (fun ω => X ω * Y ω) μ
  · have hR : Integrable (fun ω => c₁ * c₂ * (ψ (X ω / c₁) + (conj ψ (Y ω / c₂)).toReal)) μ :=
      (hi₁.add hi₂).const_mul (c₁ * c₂)
    have hle : (fun ω => X ω * Y ω) ≤ᵐ[μ]
        (fun ω => c₁ * c₂ * (ψ (X ω / c₁) + (conj ψ (Y ω / c₂)).toReal)) := by
      filter_upwards [hfin₂] with ω hω
      have := young ψ (X ω / c₁) (Y ω / c₂) hω
      have e : X ω * Y ω = c₁ * c₂ * (X ω / c₁ * (Y ω / c₂)) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc ∫ ω, X ω * Y ω ∂μ ≤ ∫ ω, c₁ * c₂ * (ψ (X ω / c₁) + (conj ψ (Y ω / c₂)).toReal) ∂μ :=
          integral_mono_ae hXY hR hle
      _ = c₁ * c₂ * (∫ ω, ψ (X ω / c₁) ∂μ + ∫ ω, (conj ψ (Y ω / c₂)).toReal ∂μ) := by
          rw [integral_const_mul, integral_add hi₁ hi₂]
      _ ≤ c₁ * c₂ * (1 + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 2 * c₁ * c₂ := by ring
  · rw [integral_undef hXY]
    positivity

theorem inf_bound (A B : Set ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (hA0 : ∀ a ∈ A, 0 < a)
    (hB0 : ∀ b ∈ B, 0 < b) (I : ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, I ≤ 2 * a * b) :
    I ≤ 2 * sInf A * sInf B := by
  have hα : 0 ≤ sInf A := le_csInf hA fun a ha => (hA0 a ha).le
  have hβ : 0 ≤ sInf B := le_csInf hB fun b hb => (hB0 b hb).le
  rcases le_or_gt I 0 with hI | hI
  · have : 0 ≤ 2 * sInf A * sInf B := by positivity
    linarith
  have h1 : ∀ b ∈ B, I ≤ 2 * sInf A * b := by
    intro b hb
    have hb0 := hB0 b hb
    have : I / (2 * b) ≤ sInf A := le_csInf hA fun a ha => by
      rw [div_le_iff₀ (by positivity)]; nlinarith [h a ha b hb]
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  obtain ⟨b0, hb0⟩ := hB
  have hαpos : 0 < sInf A := by
    by_contra hc
    have : sInf A = 0 := le_antisymm (not_lt.mp hc) hα
    have := h1 b0 hb0
    simp_all
    linarith
  have : I / (2 * sInf A) ≤ sInf B := le_csInf ⟨b0, hb0⟩ fun b hb => by
    rw [div_le_iff₀ (by positivity)]; nlinarith [h1 b hb]
  rw [div_le_iff₀ (by positivity)] at this
  linarith

end OMA.X_mo_196356

open OMA.X_mo_196356 in
theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ _ _ _ X Y _ _ hA hB
  unfold OMA.S_mo_196356.orliczNorm
  apply inf_bound _ _ hA hB (fun a ha => ha.1) (fun b hb => hb.1)
  intro a ha b hb
  exact key μ ψ X Y a b ha hb
