import OMAStatements.S_mo_134577

open OMA.S_mo_134577

theorem OMA.X_mo_134577.cnt {α : Type} (s : Finset α) (f : α → ℕ) (k : ℕ) :
    (s.filter fun a => f a = k).card = (s.val.map f).count k := by
  rw [Multiset.count_map]
  simp only [Finset.card, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun a _ => eq_comm

theorem OMA.X_mo_134577.key : ∀ n ≤ 8,
    (partitions n).val.map evenParts = (partitions n).val.map largestRepeated ∧
    (partitions n).val.map evenParts = (partitions n).val.map halfMult := by
  intro n hn
  set_option maxRecDepth 100000 in
  interval_cases n <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem OMA.solution : type_of% @OMA.S_mo_134577.main := by
  intro n hn k
  obtain ⟨h1, h2⟩ := OMA.X_mo_134577.key n hn
  simp only [OMA.X_mo_134577.cnt]
  exact ⟨by rw [h1], by rw [h2]⟩
