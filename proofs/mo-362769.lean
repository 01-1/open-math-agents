import OMAStatements.S_mo_362769
import Mathlib

open OMA.S_mo_362769

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  rintro ⟨winner, hwin, hdom⟩
  let v : Fin 3 → ℝ := ![3, 6, 9]
  let b : Fin 3 → ℝ := ![1, 1, 5]
  have hv : ∀ j, 0 < v j := by
    intro j
    fin_cases j <;> norm_num [v]
  have hb : ∀ j, 0 < b j := by
    intro j
    fin_cases j <;> norm_num [b]
  have hindiff : indiffThreshold (v 0) = 2 := by
    norm_num [indiffThreshold, v]
  obtain ⟨b_low, hb_low0, hb_low_le, hle⟩ :=
    hdom 300 (by norm_num) v hv 0 b hb 4 (by linarith [hindiff])
  have hle2 : b_low ≤ 2 := by linarith [hindiff, hb_low_le]
  let b' := Function.update b 0 4
  let blow := Function.update b 0 b_low
  have hw' : winner b' = 2 := by
    have h0 := hwin b' 2
    have hcases : winner b' = 0 ∨ winner b' = 1 ∨ winner b' = 2 := by omega
    rcases hcases with h | h | h
    · rw [h] at h0; simp [b', b] at h0; linarith
    · rw [h] at h0; simp [b', b] at h0
    · exact h
  have hwlow : winner blow = 2 := by
    have h0 := hwin blow 2
    have hcases : winner blow = 0 ∨ winner blow = 1 ∨ winner blow = 2 := by omega
    rcases hcases with h | h | h
    · rw [h] at h0; simp [blow, b] at h0; linarith
    · rw [h] at h0; simp [blow, b] at h0
    · exact h
  have hsh' : secondHighest b' = 4 := by
    simp [secondHighest, b', b]
    norm_num
  have hshlow : secondHighest blow ≤ 2 := by
    simp only [secondHighest, blow, b, Function.update_apply]
    exact le_trans (min_le_left _ _) (max_le (by simpa using hle2) (by norm_num))
  rw [hw', hwlow, hsh'] at hle
  change utility 300 v 2 4 0 ≤ utility 300 v 2 (secondHighest blow) 0 at hle
  simp only [utility] at hle
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp only [h02, ↓reduceIte] at hle
  linarith
