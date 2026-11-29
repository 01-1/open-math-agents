import FormalConjectures.ErdosProblems.«292»

/-! Double every denominator and add the missing half. The insertion and
sum argument also appears in the existing proof on main. -/
open Finset in
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.two_mul := by
  rintro n ⟨S, hS, hn, hs⟩ h
  have h1 : 1 ∉ S := fun c => by
    have := single_lt_sum (f := fun k : ℕ => (1 : ℚ) / k) h.ne' c hn
      (by positivity) (by intros; positivity)
    simp at hs
    simp [hs] at this
  refine ⟨insert 2 (S.image (2 * ·)), ?_, by simp [hn], ?_⟩
  · grind
  · rw [sum_insert (by simpa using h1), sum_image (by simp)]
    simp at hs ⊢
    norm_num [← sum_mul, hs]
