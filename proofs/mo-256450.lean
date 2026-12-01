import OMAStatements.S_mo_256450

open OMA.S_mo_256450

private def y0 : ℤ → ℝ := fun n => if Even n then 0 else 1
private def y1 : ℤ → ℝ := fun n => if Even n then 1 else 0

private lemma shift_y0 : shift y0 = y1 := by
  ext n
  simp only [shift, y0, y1, Int.even_add_one]
  split_ifs <;> rfl

private lemma shift_y1 : shift y1 = y0 := by
  ext n
  simp only [shift, y0, y1, Int.even_add_one]
  split_ifs <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_256450.main := by
  intro h
  let F : (ℤ → ℝ) → Set (ℤ → ℝ) := fun _ => {y0, y1}
  have hne : ∀ x, (F x).Nonempty := fun _ => ⟨y0, Set.mem_insert y0 {y1}⟩
  have hcl : ∀ x, IsClosed (F x) := fun _ =>
    (Set.toFinite ({y0, y1} : Set (ℤ → ℝ))).isClosed
  have hmeas : ∀ O : Set (ℤ → ℝ), IsOpen O → MeasurableSet {x | (F x ∩ O).Nonempty} := by
    intro O _
    by_cases hO : ({y0, y1} ∩ O).Nonempty
    · have : {x : ℤ → ℝ | (F x ∩ O).Nonempty} = Set.univ := by
        ext x; simp [F, hO]
      rw [this]; exact MeasurableSet.univ
    · have : {x : ℤ → ℝ | (F x ∩ O).Nonempty} = ∅ := by
        ext x; simp [F, hO]
      rw [this]; exact MeasurableSet.empty
  have heq : ∀ x, F (shift x) = shift '' (F x) := by
    intro x
    change ({y0, y1} : Set (ℤ → ℝ)) = shift '' ({y0, y1} : Set (ℤ → ℝ))
    rw [Set.image_pair, shift_y0, shift_y1, Set.pair_comm]
  obtain ⟨f, _, hmem, hcomm⟩ := h ℝ F hne hcl hmeas heq
  let x0 : ℤ → ℝ := fun _ => 0
  have hx0 : shift x0 = x0 := rfl
  have hfix : f x0 = shift (f x0) := by
    have := congrFun hcomm x0
    simpa [Function.comp, hx0] using this
  have h01 : f x0 0 = f x0 1 := by
    have := congrFun hfix 0
    simpa [shift] using this
  rcases hmem x0 with h0 | h1
  · rw [h0] at h01
    have hE0 : Even (0 : ℤ) := ⟨0, rfl⟩
    have hE1 : ¬ Even (1 : ℤ) := by decide
    simp [y0, hE0, hE1] at h01
  · rw [h1] at h01
    have hE0 : Even (0 : ℤ) := ⟨0, rfl⟩
    have hE1 : ¬ Even (1 : ℤ) := by decide
    simp [y1, hE0, hE1] at h01
