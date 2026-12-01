import OMAReductions.R_opg_the_large_sets_conjecture_R1

-- Step opg-the-large-sets-conjecture.R1.H1: hypothesis H1 of reduction opg-the-large-sets-conjecture.R1

/-! Van der Waerden (Mathlib Combinatorics.exists_mono_homothetic_copy) applied to the colouring t -> f((t+1) d0) gives a monochromatic progression (k s + b + 1) d0, s <= m; take a = (b+1) d0 and d = k d0, a multiple of d0, hence in L. -/

theorem OMA.solution : OMA.R_opg_the_large_sets_conjecture_R1.H1 := by
  intro L _ hmult _ r _ f m
  obtain ⟨d₀, hd₀, hk⟩ := hmult
  obtain ⟨k, hkpos, b, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
    (Finset.range (m + 1)) (fun t : ℕ => f ((t + 1) * d₀))
  refine ⟨(b + 1) * d₀, k * d₀, Nat.mul_pos (Nat.succ_pos b) hd₀, hk k hkpos, ?_⟩
  intro i hi
  have h1 := hc i (Finset.mem_range.mpr (by omega))
  have h0 := hc 0 (Finset.mem_range.mpr (by omega))
  simp only [smul_eq_mul] at h1 h0
  have e1 : (b + 1) * d₀ + i * (k * d₀) = (k * i + b + 1) * d₀ := by ring
  have e0 : (k * 0 + b + 1) * d₀ = (b + 1) * d₀ := by ring
  rw [e1, h1, ← h0, e0]
