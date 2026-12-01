import OMAStatements.S_mo_282789

theorem OMA.solution : type_of% @OMA.S_mo_282789.main := by
  intro n k r E hE hV
  classical
  have h : n * r = E.card * k := calc
    n * r = ∑ v : Fin n, (E.filter (fun e => v ∈ e)).card := by simp [hV]
    _ = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ E, e.card := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      simp
    _ = E.card * k := by
      rw [Finset.sum_congr rfl (fun e he => hE e he), Finset.sum_const, nsmul_eq_mul]
      rfl
  exact ⟨h, ⟨E.card, h.trans (Nat.mul_comm _ _)⟩⟩
