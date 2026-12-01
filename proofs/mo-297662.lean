import OMAStatements.S_mo_297662
import Mathlib

open MeasureTheory Filter
open OMA.S_mo_297662

private lemma scalar (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ remainder a b ∧ remainder a b ≤ (a - b)^2 / b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [remainder, hb.le, sq, div_eq_mul_inv, hb.ne']
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div hb.ne' ha.ne'] at h₁
  rw [Real.log_div ha.ne' hb.ne'] at h₂
  have h₁ := mul_le_mul_of_nonneg_left h₁ ha.le
  have h₂ := mul_le_mul_of_nonneg_left h₂ ha.le
  have hx : a * (b / a - 1) = b - a := by field_simp
  have hy : a * (a / b - 1) - a + b = (a - b)^2 / b := by field_simp; ring
  rw [hx] at h₁
  unfold remainder
  constructor
  · linarith
  · rw [← hy]
    linarith

private lemma identity (f g : ℝ → ℝ) (hf : Density f) (hg : Density g)
    (hz : ∀ᵐ x ∂(volume : Measure ℝ), g x = 0 → f x = 0)
    (hF : Integrable (fun x ↦ f x * Real.log (f x)))
    (hG : Integrable (fun x ↦ g x * Real.log (g x)))
    (hL : Integrable (fun x ↦ (Real.log (g x) + 1) * (g x - f x))) :
    Integrable (fun x ↦ remainder (f x) (g x)) ∧
    (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ remainder (f x) (g x)) ∧
    entropy g + linear f g - entropy f = ∫ x, remainder (f x) (g x) := by
  have he : (fun x ↦ remainder (f x) (g x)) =
      fun x ↦ (f x * Real.log (f x) - g x * Real.log (g x)) +
        (Real.log (g x) + 1) * (g x - f x) := by
    funext x
    unfold remainder
    ring
  refine ⟨he ▸ ((hF.sub hG).add hL), ?_, ?_⟩
  · filter_upwards [hf.2.1, hg.2.1, hz] with x hx hy hz
    rcases hy.eq_or_lt with e | h
    · rw [← e, hz e.symm]; simp [remainder]
    · exact (scalar _ _ hx h).1
  · have hFG : Integrable (fun x ↦ f x * Real.log (f x) - g x * Real.log (g x)) := hF.sub hG
    rw [he, integral_add hFG hL, integral_sub hF hG]
    unfold entropy linear
    ring

private lemma box_density (s : ℝ) : Density (boxKDE s) := by
  have hm : MeasurableSet (Set.Icc (s - 1) (s + 1)) := measurableSet_Icc
  have hlen : volume (Set.Icc (s - 1) (s + 1)) = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; congr 1 <;> ring
  refine ⟨?_, Eventually.of_forall (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x), ?_⟩
  · rw [boxKDE, integrable_indicator_iff hm]
    exact integrableOn_const (by rw [hlen]; exact ENNReal.ofReal_ne_top)
  · rw [boxKDE, integral_indicator hm, setIntegral_const, Measure.real, hlen]
    norm_num [ENNReal.toReal_ofReal]

private lemma smooth_pos (p : ℝ → ℝ) (hp : Density p) (x : ℝ) : 0 < smooth p x := by
  let k : ℝ → ℝ := fun y ↦ Real.exp (-(x - y)^2 / 2) / Real.sqrt (2 * Real.pi)
  have hk (y : ℝ) : 0 < k y := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hc : Continuous k := by fun_prop
  have hB (y : ℝ) : ‖k y‖ ≤ 1 / Real.sqrt (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_of_pos (hk y)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - y)])
  have hi : Integrable (fun y ↦ p y * k y) := by
    simpa only [mul_comm] using hp.1.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall hB)
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), 0 ≤ p y * k y := by
    filter_upwards [hp.2.1] with y hy using mul_nonneg hy (hk y).le
  change 0 < ∫ y, p y * k y
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  have hp0 : p =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hz] with y hy
    exact (mul_eq_zero.mp hy).resolve_right (hk y).ne'
  have hh := integral_congr_ae hp0
  rw [hp.2.2] at hh
  simp at hh

theorem OMA.solution : type_of% @OMA.S_mo_297662.main := by
  refine ⟨identity, ?_, ?_⟩
  · intro f g m hf hg hm hl hSq hF hG hL
    have hz : ∀ᵐ x ∂(volume : Measure ℝ), g x = 0 → f x = 0 := by
      filter_upwards [hl] with x hx hg0
      by_contra h
      have hh := hx (by simpa [hg0] using h)
      linarith
    obtain ⟨hI, hN, hE⟩ := identity f g hf hg hz hF hG hL
    have hb : (fun x ↦ remainder (f x) (g x)) ≤ᵐ[volume]
        (fun x ↦ (f x - g x)^2 / m) := by
      filter_upwards [hl, hf.2.1] with x hx hfx
      by_cases e : f x = g x
      · simp [e, remainder]
      have hge := hx e
      exact (scalar _ _ hfx (hm.trans_le hge)).2.trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hm hge)
    have h := integral_mono_ae hI (hSq.integrable_sq.div_const m) hb
    rw [integral_div, ← hE] at h
    have hn := integral_nonneg_of_ae hN
    rw [← hE] at hn
    rw [abs_le]
    constructor <;> linarith
  · intro p R s hp _
    refine ⟨box_density s, smooth_pos p hp, ?_⟩
    intro h
    have hzero : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Ioo (s + 2) (s + 3) := by
      filter_upwards [h] with x hx hmem
      have hnot : x ∉ Set.Icc (s - 1) (s + 1) := by
        intro hx'
        exact (not_lt_of_ge hx'.2) (by linarith [hmem.1])
      have hz := hx (Set.indicator_of_notMem hnot _)
      exact (smooth_pos p hp x).ne' hz
    have hvol := ae_iff.mp hzero
    push Not at hvol
    change volume (Set.Ioo (s + 2) (s + 3)) = 0 at hvol
    rw [Real.volume_Ioo] at hvol
    have he : s + 3 - (s + 2) = 1 := by ring
    simp [he] at hvol
