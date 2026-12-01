import OMAStatements.S_mo_339826
import Mathlib

open OMA.S_mo_339826

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  classical
  intro V inst G _ hl
  obtain ⟨a,b,hab,hcomp⟩ := hl
  let e := Fintype.equivFin V
  let R : V → V → Prop := fun u v => G.Adj u v ∧ b u = a v ∧ (b v ≠ a u ∨ e u < e v)
  refine ⟨R, ⟨fun _ _ h => h.1, ?_, ?_⟩, ?_⟩
  · intro u v huv
    have hc := hcomp huv
    have hn : e u ≠ e v := fun h => huv.ne (e.injective h)
    by_cases h : b u = a v
    · by_cases k : b v = a u
      · rcases lt_or_gt_of_ne hn with he | he
        · exact Or.inl ⟨huv,h,Or.inr he⟩
        · exact Or.inr ⟨huv.symm,k,Or.inr he⟩
      · exact Or.inl ⟨huv,h,Or.inl k⟩
    · exact Or.inr ⟨huv.symm,hc.resolve_left h,Or.inl h⟩
  · intro u v huv hvu
    exact (lt_asymm (huv.2.2.resolve_left (not_not_intro hvu.2.1))) (hvu.2.2.resolve_left (not_not_intro huv.2.1))
  · rintro ⟨p,x,_,_,_,hc,hs⟩
    have he : ∀ i, i ≤ p → b (x (2*i)) = b (x 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have H := hs i (by omega)
        have h := H.2.2.1.trans H.1.2.1.symm
        exact h.trans (ih (by omega))
    have h := he p le_rfl
    rcases hcomp hc with k|k
    · exact hab _ (k.symm.trans h)
    · exact hab _ (k.symm.trans h.symm)
