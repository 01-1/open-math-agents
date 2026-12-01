import OMAStatements.S_mo_93164
import Mathlib
open OMA.S_mo_93164
private theorem best (f : List Cell → ℤ) (bs : List (List Cell)) (a : List Cell) : pick f a bs ∈ a :: bs ∧ ∀ u ∈ a :: bs, f u ≤ f (pick f a bs) := by
  induction bs generalizing a with
  | nil => simp [pick]
  | cons b bs ih =>
    by_cases h : f a < f b
    · simp only [pick, if_pos h]
      obtain ⟨hm, hu⟩ := ih b
      constructor
      · simp only [List.mem_cons] at *; tauto
      · intro u hu'; rcases List.mem_cons.mp hu' with rfl | hh
        · exact h.le.trans (hu b (by simp))
        · exact hu u hh
    · simp only [pick, if_neg h]
      obtain ⟨hm, hu⟩ := ih a
      constructor
      · simp only [List.mem_cons] at *; tauto
      · intro u hu'; simp only [List.mem_cons] at hu'
        rcases hu' with rfl | rfl | hh
        · exact hu _ (by simp)
        · exact (le_of_not_gt h).trans (hu _ (by simp))
        · exact hu _ (by simp [hh])
private theorem enum_mem {α : Type} [LinearOrder α] (s : Finset α) (x : α) : x ∈ enum s ↔ x ∈ s := Finset.mem_sort _
private theorem boxmem (s : Finset Cell) (x : Cell) : x ∈ boxes s ↔ x ∈ s := @enum_mem _ ord s x
private theorem aux (J : Finset ℕ) (k : ℕ) (s : Finset Cell) (hk : s.card = k) : Tableau s (solve J k s) ∧ ∀ U, Tableau s U → score J k U ≤ score J k (solve J k s) := by
  induction k generalizing s with
  | zero =>
    have := Finset.card_eq_zero.mp hk
    subst s
    refine ⟨Tableau.nil, ?_⟩
    intro U h; cases h with
    | nil => rfl
    | step hc _ => exact False.elim (Finset.notMem_empty _ hc.1)
  | succ k ih =>
    let cs := (boxes (s.filter (corner s))).map fun x => x :: solve J k (s.erase x)
    have mem (v) : v ∈ cs ↔ ∃ x, corner s x ∧ x :: solve J k (s.erase x) = v := by
      simp only [cs, List.mem_map, boxmem, Finset.mem_filter]; constructor
      · rintro ⟨x,⟨_,hc⟩,he⟩; exact ⟨x,hc,he⟩
      · rintro ⟨x,hc,he⟩; exact ⟨x,⟨hc.1,hc⟩,he⟩
    obtain ⟨x,hx⟩ := Finset.exists_maximal (s := s) (Finset.card_pos.mp (by omega))
    have hc : corner s x := ⟨hx.1, fun y hy hxy hxy' => le_antisymm (hx.2 hy (show x ≤ y from Prod.le_def.mpr ⟨hxy,hxy'⟩)) (Prod.le_def.mpr ⟨hxy,hxy'⟩)⟩
    have ne := (mem _).2 ⟨x,hc,rfl⟩
    have smaller (y : Cell) (hy : corner s y) : (s.erase y).card = k := by rw [Finset.card_erase_of_mem hy.1,hk]; omega
    cases he : cs with
    | nil => simp [he] at ne
    | cons a bs =>
      have eq : solve J (k+1) s = pick (score J (k+1)) a bs := by unfold solve; rw [show (boxes (s.filter (corner s))).map (fun x => x :: solve J k (s.erase x)) = a :: bs from he]
      obtain ⟨hm,hu⟩ := best (score J (k+1)) bs a
      rw [← he] at hm hu
      obtain ⟨y,hy,ey⟩ := (mem _).1 hm
      rw [eq]
      constructor
      · rw [← ey]; exact Tableau.step hy (ih _ (smaller y hy)).1
      · intro U h; cases h with
        | nil => simp at hk
        | @step _ z t hz ht =>
          refine le_trans ?_ (hu _ ((mem _).2 ⟨z,hz,rfl⟩))
          simpa only [score, Nat.add_one_sub_one] using add_le_add_right ((ih _ (smaller z hz)).2 t ht) (if k+1 ∈ J then (z.2 : ℤ) - z.1 else 0)
theorem OMA.solution : type_of% @OMA.S_mo_93164.main := by intro D J; exact aux J _ _ rfl
