import OMAStatements.S_mo_231671

namespace OMA.P_mo_231671

open OMA.S_mo_231671

theorem solution :
    ∀ (n : ℕ) (points : Fin n ↪ Point) (k : ℕ),
      (∃! tour, locallyOptimal points k tour) →
      ∀ tour, locallyOptimal points k tour →
        ∀ other ∈ tours n, tourLength points tour ≤ tourLength points other := by
  intro n points k huniq tour htour other hother
  obtain ⟨m, hm_mem, hm_min⟩ := (tours n).exists_min_image (tourLength points) ⟨tour, htour.1⟩
  have hm_loc : locallyOptimal points k m := ⟨hm_mem, fun y hy _ => hm_min y hy⟩
  obtain ⟨u, _, hu⟩ := huniq
  have htm : tour = m := (hu tour htour).trans (hu m hm_loc).symm
  rw [htm]
  exact hm_min other hother

end OMA.P_mo_231671

theorem OMA.solution : type_of% @OMA.S_mo_231671.main := OMA.P_mo_231671.solution
