import OMAStatements.S_mo_41123

namespace OMA.X_mo_41123

private theorem other {α : Type} [DecidableEq α] {e : Finset α} (h : e.card = 2)
    {a : α} (ha : a ∈ e) : ∃ b, a ≠ b ∧ e = {a, b} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨v, huv, rfl⟩
  · exact ⟨u, huv.symm, Finset.pair_comm _ _⟩

end OMA.X_mo_41123

open OMA.X_mo_41123 in
theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  classical
  intro α ι _ E hι Ecard intersections
  obtain ⟨i₀⟩ := hι
  obtain ⟨a, b, hab, h₀⟩ := Finset.card_eq_two.mp (Ecard i₀)
  have hit {i j : ι} {x y : α} (hj : E j = {x, y}) : x ∈ E i ∨ y ∈ E i := by
    obtain ⟨u, hu⟩ := intersections i j
    rw [Finset.mem_inter, hj, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ⟨hm, rfl | rfl⟩
    · exact Or.inl hm
    · exact Or.inr hm
  by_cases hv : ∃ v : α, ∀ i, v ∈ E i
  · exact Or.inl hv
  right
  push Not at hv
  obtain ⟨i₁, ha₁⟩ := hv a
  obtain ⟨c, hbc, h₁⟩ := other (Ecard i₁) ((hit h₀).resolve_left ha₁)
  have hac : a ≠ c := fun h => ha₁ (by simp [h₁, h])
  obtain ⟨i₂, hb₂⟩ := hv b
  have ha₂ : a ∈ E i₂ := (hit h₀).resolve_right hb₂
  have hc₂ : c ∈ E i₂ := (hit h₁).resolve_left hb₂
  have h₂ : E i₂ = {a, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ha₂
      · exact hc₂
    · simp [Ecard, hac]
  refine ⟨a, b, c, ?_⟩
  intro i x hx
  by_contra hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨y, _, hy⟩ := other (Ecard i) hx
  have h0 : a ∈ E i ∨ b ∈ E i := hit h₀
  have h1 : b ∈ E i ∨ c ∈ E i := hit h₁
  have h2 : a ∈ E i ∨ c ∈ E i := hit h₂
  simp only [hy, Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  grind
