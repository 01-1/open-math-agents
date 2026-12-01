import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2

/-!
# Step `Erdos385.erdos_385.variants.lb.R2.H1`: the integer core gives `e = o(1)`

Reduction `R2` of Erdős Problem 385 (`variants.lb`, credit @dogaozden) has

`H2`: `∀ j ≥ 1, ∀ᶠ n, n ≤ F n ∧ (j-1)^2 * n ≤ j^2 * (F n - n)^2`   (integer core),

and its bridge `H1`: the real error `e n = max (1 - (F n - n)/√n) 0` (patched below by 2 for
`n ≤ 1`) satisfies `e = o(1)` and `n + (1 - e n) * √n ≤ F n` for every `n`.

The pointwise inequality is by construction: `e n ≥ 1 - (F n - n)/√n` gives
`(1 - e n) * √n ≤ F n - n`. The little-o statement is the arithmetic content: `H2` at `j` gives
`(j-1)/j * √n ≤ F n - n`, hence `e n ≤ 1/j` eventually; a sequence squeezed between `0` and
`1/j` for every `j ≥ 1` tends to `0`.

-- Author: the owner of this repository (@MBimrose). No third-party material is reused here
-- except the imported reduction R2 (@dogaozden) and Mathlib.
-/

open Filter Asymptotics
open scoped Topology

namespace OMA.Erdos385R2H1

/-- The error term: `e n = max (1 - (F n - n)/√n) (if n ≤ 1 then 2 else 0)`. The second entry
only patches the small cases `n = 0, 1`, where it makes the pointwise inequality hold without
knowing `F 0`; it does not affect the eventual bound. -/
noncomputable def e (n : ℕ) : ℝ :=
  max (1 - (((Erdos385.F n : ℝ) - (n : ℝ)) / Real.sqrt n)) (if n ≤ 1 then 2 else 0)

lemma e_ge_b (n : ℕ) :
    1 - (((Erdos385.F n : ℝ) - (n : ℝ)) / Real.sqrt n) ≤ e n :=
  le_max_left _ _

lemma one_sub_e_le (n : ℕ) :
    1 - e n ≤ ((Erdos385.F n : ℝ) - (n : ℝ)) / Real.sqrt n := by
  have h := e_ge_b n
  linarith

lemma e_nonneg (n : ℕ) : 0 ≤ e n := by
  unfold e
  by_cases h : n ≤ 1
  · rw [if_pos h]
    exact le_trans (by norm_num) (le_max_right _ _)
  · rw [if_neg h]
    exact le_max_right _ _

/-- The pointwise inequality `n + (1 - e n) * √n ≤ F n`. -/
lemma pointwise (n : ℕ) : (n : ℝ) + (1 - e n) * Real.sqrt (n : ℝ) ≤ (Erdos385.F n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [Real.sqrt_zero, mul_zero, add_zero, Nat.cast_zero]
    exact Nat.cast_nonneg _
  · have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    have hmul : (1 - e n) * Real.sqrt (n : ℝ) ≤
        (((Erdos385.F n : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (one_sub_e_le n) (le_of_lt hsqrt)
    rw [div_mul_cancel₀ _ (ne_of_gt hsqrt)] at hmul
    linarith

/-- `H2` at `j` gives the eventual bound `e n ≤ 1/j`. -/
lemma eventual_le (h2 : ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N,
      n ≤ Erdos385.F n ∧ (j - 1) ^ 2 * n ≤ j ^ 2 * (Erdos385.F n - n) ^ 2)
    (j : ℕ) (hj : 1 ≤ j) : ∃ N : ℕ, ∀ n ≥ N, e n ≤ 1 / (j : ℝ) := by
  obtain ⟨N, hN⟩ := h2 j hj
  refine ⟨max N 2, fun n hn => ?_⟩
  have hN' : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hnF, hsq⟩ := hN n hN'
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  -- cast the integer square inequality
  have hm : (0 : ℝ) ≤ (Erdos385.F n : ℝ) - (n : ℝ) := by
    have : (n : ℝ) ≤ (Erdos385.F n : ℝ) := by exact_mod_cast hnF
    linarith
  have hcast : ((j : ℝ) - 1) ^ 2 * (n : ℝ) ≤
      (j : ℝ) ^ 2 * ((Erdos385.F n : ℝ) - (n : ℝ)) ^ 2 := by
    have key : ((j - 1 : ℕ) : ℝ) ^ 2 * ((n : ℕ) : ℝ) ≤
        ((j : ℕ) : ℝ) ^ 2 * (((Erdos385.F n - n : ℕ)) : ℝ) ^ 2 := by
      exact_mod_cast hsq
    have hjn : (((Erdos385.F n - n : ℕ)) : ℝ) = (Erdos385.F n : ℝ) - (n : ℝ) := by
      push_cast [Nat.cast_sub hnF]
      ring
    have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      push_cast [Nat.cast_sub hj]
      ring
    rw [hj1, hjn] at key
    exact key
  -- square-root extraction: `(j-1)/j * √n ≤ F n - n`
  have hjne : ((j : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (j : ℝ) * ((Erdos385.F n : ℝ) - (n : ℝ)) := by
    have hsquare : (((j : ℝ) - 1) * Real.sqrt (n : ℝ)) ^ 2 ≤
        ((j : ℝ) * ((Erdos385.F n : ℝ) - (n : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hnpos)]
      exact hcast
    have hnonneg : (0 : ℝ) ≤ (j : ℝ) * ((Erdos385.F n : ℝ) - (n : ℝ)) :=
      mul_nonneg (le_of_lt hjpos) hm
    have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hleft : (0 : ℝ) ≤ ((j : ℝ) - 1) * Real.sqrt (n : ℝ) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have habs := sq_le_sq.mp hsquare
    rwa [abs_of_nonneg hleft, abs_of_nonneg hnonneg] at habs
  have hdiv : ((j : ℝ) - 1) / (j : ℝ) ≤
      ((Erdos385.F n : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ) := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < (j:ℝ)) hsqrt]
    calc ((j : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (j : ℝ) * ((Erdos385.F n : ℝ) - (n : ℝ)) := hjne
      _ = ((Erdos385.F n : ℝ) - (n : ℝ)) * (j : ℝ) := by ring
  have hb : 1 - (((Erdos385.F n : ℝ) - (n : ℝ)) / Real.sqrt (n : ℝ)) ≤ 1 / (j : ℝ) := by
    have hcast2 : (1 : ℝ) - ((j : ℝ) - 1) / (j : ℝ) = 1 / (j : ℝ) := by
      field_simp
      ring
    linarith [hdiv, hcast2]
  unfold e
  rw [if_neg (by omega : ¬ n ≤ 1)]
  refine max_le hb ?_
  positivity

end OMA.Erdos385R2H1

theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R2.H1 := by
  intro h2
  refine ⟨OMA.Erdos385R2H1.e, ?_, OMA.Erdos385R2H1.pointwise⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨j, hj1, hjc⟩ : ∃ j : ℕ, 1 ≤ j ∧ 1 / (j : ℝ) < c := by
    refine ⟨⌈1 / c⌉₊ + 1, by omega, ?_⟩
    have h1 : (1 : ℝ) / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < (⌈1 / c⌉₊ : ℝ) + 1 := by positivity
    have hgoal : (1 : ℝ) / ((⌈1 / c⌉₊ : ℝ) + 1) < c := by
      rw [div_lt_iff₀ hpos]
      have hle : (1 : ℝ) ≤ c * ⌈1 / c⌉₊ := by
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
        have heq : c * (1 / c) = 1 := by field_simp
        rwa [heq] at h2
      nlinarith
    simpa using hgoal
  obtain ⟨N, hN⟩ := OMA.Erdos385R2H1.eventual_le h2 j hj1
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlo : (0 : ℝ) ≤ OMA.Erdos385R2H1.e n := OMA.Erdos385R2H1.e_nonneg n
  have hhi : OMA.Erdos385R2H1.e n ≤ 1 / (j : ℝ) := hN n hn
  rw [Real.norm_eq_abs, abs_of_nonneg hlo]
  simpa using le_trans hhi (le_of_lt hjc)
