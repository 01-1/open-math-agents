import FormalConjectures.ErdosProblems.«661»

namespace OMA.E661

noncomputable def u (t : ℕ) : ℝ := (1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)

noncomputable def w (t : ℕ) : ℝ := 2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)

lemma circle (t : ℕ) : u t ^ 2 + w t ^ 2 = 1 := by
  have h : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
  unfold u w
  field_simp
  ring

lemma u_injective : Function.Injective u := by
  intro s t h
  unfold u at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h2 : (s : ℝ) ^ 2 = (t : ℝ) ^ 2 := by linear_combination (-1 / 2) * h
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by exact_mod_cast h2)

noncomputable def pA (t : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[3 / 5 * u t, 3 / 5 * w t, 0, 0]

noncomputable def pB (t : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, 4 / 5 * u t, 4 / 5 * w t]

lemma dist1 (s t : ℕ) : dist (pA s) (pB t) = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [pA, pB, Real.dist_eq, sq_abs]
  have hs := circle s
  have ht := circle t
  simp
  linear_combination (9 / 25) * hs + (16 / 25) * ht

end OMA.E661

open OMA.E661 Finset in
theorem OMA.solution : type_of% @Erdos661.erdos_661.variants.lenz := by
  intro n
  refine ⟨(range n).image pA, (range n).image pB,
    by rw [card_image_of_injective _ fun s t h => u_injective (by simpa [pA] using congrArg (· 0) h), card_range],
    by rw [card_image_of_injective _ fun s t h => u_injective (by simpa [pB] using congrArg (· 2) h), card_range],
    disjoint_left.2 fun x hx hy => ?_, by simp [dist1]⟩
  obtain ⟨s, -, rfl⟩ := mem_image.1 hx
  obtain ⟨t, -, h⟩ := mem_image.1 hy
  simpa [h] using dist1 s t
