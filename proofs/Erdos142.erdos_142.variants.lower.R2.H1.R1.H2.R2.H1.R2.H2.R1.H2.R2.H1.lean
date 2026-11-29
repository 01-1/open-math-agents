import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2
-- Credit: @futurum-dev

/-! Rotation colouring. By nested intervals (ratio at least 3) there is a real a such that every a * s i, i <= n,
lies in [j + 1/4, j + 3/4] for some integer j. Colour y by whether the fractional part of a * y is below 1/2.
If x, x + s i, x + 2 s i had the same colour, the integer parts k0, k1, k2 would satisfy
k1 - k0 - j, k2 - k1 - j in {0, 1} with sum 1, and the two cases force both b < j + 1/2 and b > j + 1/2
for b = a * s i. -/

namespace OMA142Rot

lemma no_mono (y0 b : ℝ) (j k0 k1 k2 : ℤ) (hb1 : (j : ℝ) + 1 / 4 ≤ b) (hb2 : b ≤ j + 3 / 4)
    (a0 : (k0 : ℝ) ≤ y0) (a0' : y0 < k0 + 1 / 2) (a1 : (k1 : ℝ) ≤ y0 + b)
    (a1' : y0 + b < k1 + 1 / 2) (a2 : (k2 : ℝ) ≤ y0 + 2 * b) (a2' : y0 + 2 * b < k2 + 1 / 2) :
    False := by
  have h1 : (-1 : ℤ) < k1 - k0 - j := by
    have : ((-1 : ℤ) : ℝ) < ((k1 - k0 - j : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have h2 : k1 - k0 - j < 2 := by
    have : ((k1 - k0 - j : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have h3 : (-1 : ℤ) < k2 - k1 - j := by
    have : ((-1 : ℤ) : ℝ) < ((k2 - k1 - j : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have h4 : k2 - k1 - j < 2 := by
    have : ((k2 - k1 - j : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have h5 : (0 : ℤ) < k2 - k0 - 2 * j := by
    have : ((0 : ℤ) : ℝ) < ((k2 - k0 - 2 * j : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have h6 : k2 - k0 - 2 * j < 2 := by
    have : ((k2 - k0 - 2 * j : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  have hc : (k1 - k0 - j = 0 ∧ k2 - k1 - j = 1) ∨ (k1 - k0 - j = 1 ∧ k2 - k1 - j = 0) := by omega
  rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have r1 : ((k1 - k0 - j : ℤ) : ℝ) = 0 := by rw [e1]; simp
    have r2 : ((k2 - k1 - j : ℤ) : ℝ) = 1 := by rw [e2]; simp
    push_cast at r1 r2
    linarith
  · have r1 : ((k1 - k0 - j : ℤ) : ℝ) = 1 := by rw [e1]; simp
    have r2 : ((k2 - k1 - j : ℤ) : ℝ) = 0 := by rw [e2]; simp
    push_cast at r1 r2
    linarith

lemma nest (s : ℕ → ℕ) (h0 : 0 < s 0) : ∀ n, (∀ i < n, 3 * s i ≤ s (i + 1)) →
    0 < s n ∧ ∃ a : ℝ, ∀ α : ℝ, a ≤ α → α ≤ a + 1 / (2 * (s n : ℝ)) →
      ∀ i ≤ n, ∃ j : ℤ, (j : ℝ) + 1 / 4 ≤ α * (s i : ℝ) ∧ α * (s i : ℝ) ≤ j + 3 / 4 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hs : (0 : ℝ) < (s 0 : ℝ) := by exact_mod_cast h0
    refine ⟨h0, 1 / (4 * (s 0 : ℝ)), ?_⟩
    intro α h1 h2 i hi
    obtain rfl : i = 0 := by omega
    have e : 1 / (4 * (s 0 : ℝ)) + 1 / (2 * (s 0 : ℝ)) = 3 / (4 * (s 0 : ℝ)) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)] at h1
    refine ⟨0, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  | succ n ih =>
    intro hg
    obtain ⟨hpos, a, ha⟩ := ih (fun i hi => hg i (by omega))
    have h3 := hg n (by omega)
    have hσ : (0 : ℝ) < (s n : ℝ) := by exact_mod_cast hpos
    have hS3 : 3 * (s n : ℝ) ≤ (s (n + 1) : ℝ) := by exact_mod_cast h3
    have hS : (0 : ℝ) < (s (n + 1) : ℝ) := by linarith
    obtain ⟨j, hjdef⟩ : ∃ j : ℤ, j = ⌈a * (s (n + 1) : ℝ) - 1 / 4⌉ := ⟨_, rfl⟩
    have hj1 : a * (s (n + 1) : ℝ) - 1 / 4 ≤ j := by rw [hjdef]; exact Int.le_ceil _
    have hj2 : (j : ℝ) < a * (s (n + 1) : ℝ) - 1 / 4 + 1 := by rw [hjdef]; exact Int.ceil_lt_add_one _
    refine ⟨by omega, ((j : ℝ) + 1 / 4) / (s (n + 1) : ℝ), ?_⟩
    intro α h1 h2 i hi
    have e : ((j : ℝ) + 1 / 4) / (s (n + 1) : ℝ) + 1 / (2 * (s (n + 1) : ℝ))
        = ((j : ℝ) + 3 / 4) / (s (n + 1) : ℝ) := by
      field_simp
      ring
    rw [e, le_div_iff₀ hS] at h2
    rw [div_le_iff₀ hS] at h1
    by_cases hin : i ≤ n
    · have hq : (3 : ℝ) / 2 ≤ 1 / (2 * (s n : ℝ)) * (s (n + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      apply ha α ?_ ?_ i hin
      · apply le_of_mul_le_mul_right _ hS
        linarith
      · apply le_of_mul_le_mul_right _ hS
        have : (a + 1 / (2 * (s n : ℝ))) * (s (n + 1) : ℝ)
            = a * (s (n + 1) : ℝ) + 1 / (2 * (s n : ℝ)) * (s (n + 1) : ℝ) := by ring
        rw [this]
        linarith
    · obtain rfl : i = n + 1 := by omega
      exact ⟨j, h1, h2⟩

end OMA142Rot

open OMA142Rot in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro s n h0 hg
  obtain ⟨hpos, a, ha⟩ := nest s h0 n hg
  have hα := ha a le_rfl (by
    have : (0 : ℝ) ≤ 1 / (2 * (s n : ℝ)) := by positivity
    linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Fin 2, ∀ y : ℕ, (c y = 0 ↔ Int.fract (a * (y : ℝ)) < 1 / 2) :=
    ⟨fun y => if Int.fract (a * (y : ℝ)) < 1 / 2 then 0 else 1, fun y => by
      show (if Int.fract (a * (y : ℝ)) < 1 / 2 then (0 : Fin 2) else 1) = 0 ↔ _
      by_cases h : Int.fract (a * (y : ℝ)) < 1 / 2
      · rw [if_pos h]
        exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [if_neg h]
        exact ⟨fun h1 => absurd h1 (by decide), fun h2 => absurd h2 h⟩⟩
  refine ⟨c, ?_⟩
  intro x i hi h01 h12
  obtain ⟨j, hj1, hj2⟩ := hα i hi
  have e1 : a * ((x + s i : ℕ) : ℝ) = a * x + a * s i := by push_cast; ring
  have e2 : a * ((x + 2 * s i : ℕ) : ℝ) = a * x + 2 * (a * s i) := by push_cast; ring
  have f0 := Int.self_sub_floor (a * (x : ℝ))
  have f1 := Int.self_sub_floor (a * x + a * s i)
  have f2 := Int.self_sub_floor (a * x + 2 * (a * s i))
  have g0 := Int.fract_lt_one (a * (x : ℝ))
  have g1 := Int.fract_lt_one (a * x + a * s i)
  have g2 := Int.fract_lt_one (a * x + 2 * (a * s i))
  have l0 := Int.floor_le (a * (x : ℝ))
  have l1 := Int.floor_le (a * x + a * s i)
  have l2 := Int.floor_le (a * x + 2 * (a * s i))
  have p0 := hc x
  have p1 := hc (x + s i)
  have p2 := hc (x + 2 * s i)
  rw [e1] at p1
  rw [e2] at p2
  by_cases q : c x = 0
  · have q1 : c (x + s i) = 0 := by rw [← h01]; exact q
    have q2 : c (x + 2 * s i) = 0 := by rw [← h12]; exact q1
    have b0 := p0.mp q
    have b1 := p1.mp q1
    have b2 := p2.mp q2
    exact no_mono (a * x) (a * s i) j ⌊a * (x : ℝ)⌋ ⌊a * x + a * s i⌋ ⌊a * x + 2 * (a * s i)⌋
      hj1 hj2 l0 (by linarith) l1 (by linarith) l2 (by linarith)
  · have q1 : ¬ c (x + s i) = 0 := by rw [← h01]; exact q
    have q2 : ¬ c (x + 2 * s i) = 0 := by rw [← h12]; exact q1
    have b0 := not_lt.mp (fun h => q (p0.mpr h))
    have b1 := not_lt.mp (fun h => q1 (p1.mpr h))
    have b2 := not_lt.mp (fun h => q2 (p2.mpr h))
    exact no_mono (a * x - 1 / 2) (a * s i) j ⌊a * (x : ℝ)⌋ ⌊a * x + a * s i⌋
      ⌊a * x + 2 * (a * s i)⌋ hj1 hj2 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
