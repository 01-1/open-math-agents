import OMAStatements.S_mo_280031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  set i0 : Fin n := ⟨0, h0⟩ with hi0
  set i1 : Fin n := ⟨1, h1⟩ with hi1
  have hne : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  have hle : ∀ j, |a j| ≤ ∑ k : Fin n, |a k| := fun j =>
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hnn : 0 ≤ ∑ k : Fin n, |a k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  by_cases hz : a i0 = 0 ∧ a i1 = 0
  · refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, ?_, ?_⟩
    · rw [Finset.sum_eq_single i0]
      · simp [hz.1]
      · intro b _ hb; simp [hb]
      · simp
    · intro i
      by_cases h : i = i0 <;> simp [h] <;> linarith
  · refine ⟨fun i => if i = i0 then a i1 else if i = i1 then -a i0 else 0, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have e0 := hcon i0
      have e1 := hcon i1
      simp [hne.symm] at e0 e1
      exact hz ⟨e1, e0⟩
    · rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) hne]
      · simp [hne.symm]; ring
      · intro c _ hc; simp [hc.1, hc.2]
    · intro i
      have := hle i0
      have := hle i1
      by_cases h : i = i0
      · simp [h]; linarith
      · by_cases h' : i = i1
        · simp [h, h', hne.symm, abs_neg]; linarith
        · simp [h, h']; linarith

