import OMAStatements.S_mo_362698
import Mathlib
open OMA.S_mo_362698

theorem OMA.solution : type_of% @OMA.S_mo_362698.main := by
  classical
  intro r μ
  constructor
  · rintro ⟨w, _, hw⟩
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hw)
    have hs : SS f := (Finset.mem_filter.mp hf).2.1
    have bound : ∀ i (h : (i,0) ∈ μ), i ≤ (f ⟨(i,0),h⟩).val := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro h
        have h' := μ.up_left_mem (Nat.le_succ i) (le_refl 0) h
        have hh := hs.2 ⟨(i,0),h'⟩ ⟨(i+1,0),h⟩ rfl (Nat.lt_succ_self i)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h') hh)
    by_contra! bad
    have h := YoungDiagram.mem_iff_lt_colLen.mpr bad
    exact (Nat.not_le_of_lt (f ⟨(r,0),h⟩).isLt) (bound r h)
  · intro h
    let f : Cell μ → Fin r := fun a => ⟨a.val.1, lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem (le_refl a.val.1) (Nat.zero_le a.val.2) a.property)) h⟩
    refine ⟨content f, ?_, ?_⟩
    · have H := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Cell μ))) (t := Finset.univ) (f := f) (by simp [Set.MapsTo])
      simpa [content] using H.symm
    · apply Nat.ne_of_gt
      apply Finset.card_pos.mpr
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, rfl⟩⟩⟩
      exact ⟨fun a b e _ => show a.val.1 ≤ b.val.1 from e.le, fun _ _ _ e => e⟩
